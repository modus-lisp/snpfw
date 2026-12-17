import Snpfw.Fwl.Asm

/-!
# Where the handlers can go: an abstract run

`rom/handlers.S` has few loops and no pointers but constants and the stack's, whose top is a constant at
every entry (IST).  So a *finite* set of abstract states covers every run of it, whatever the host
answers and whatever else it injects: an address, RSP, and what is known of a few registers and stack
cells.  `astep` gives an abstract state's successors; a set closed under it is checked by the kernel
(`Proofs/Handlers.lean`), and `Proofs/AsmAbs.lean` proves what that means for the machine.
-/

namespace Snpfw.Fwl.Asm
open Snpfw.Gen

/-- What is known of a 64-bit value. -/
inductive V where
  | top
  | c (v : UInt64)
  /-- an address in the ROM whose byte begins no port instruction (`portByte`) -/
  | np
  /-- a byte that begins none -/
  | nb
  /-- an address in the ROM -/
  | hi
  /-- `snp_active`'s way to 1 under SEV-SNP: PML4[0], with a C-bit; its upper half; SEV_STATUS's lower
  half, with bit 2; a value with bit 0 -/
  | pml4 | cbit | status | odd
  deriving DecidableEq, Repr

/-- The bytes `vc_handler` looks for. -/
def portByte (b : UInt64) : Bool := b == 0x66 || b == 0xEC || b == 0xED || b == 0xEE || b == 0xEF

structure AS where
  rip : UInt64
  sp : UInt64
  /-- RAX, RCX, RSI; of the others nothing is known -/
  ax : V := .top
  cx : V := .top
  si : V := .top
  zf : Option Bool := none
  cells : List (UInt64 × V) := []
  /-- The handler runs for the program: an IRET to somewhere unknown is its return. -/
  ret : Bool := false
  deriving DecidableEq, Repr

/-- The cells the handlers' stacks may use: above the TSS, to the top of IST2. -/
def okCell (a : UInt64) : Bool := 0x70100 ≤ a && a < 0x71000 && a % 8 == 0

/-- The aligned addresses of the GHCB. -/
def okGhcb (a : UInt64) : Bool := 0x15000 ≤ a && a < 0x16000 && a % 8 == 0

def AS.get (a : AS) (r : Nat) : V := if r = 0 then a.ax else if r = 1 then a.cx else if r = 6 then a.si
  else if r = 4 then .c a.sp else .top

/-- Set a register (not RSP: see `astep`). -/
def AS.set (a : AS) (r : Nat) (v : V) : AS := if r = 0 then { a with ax := v } else if r = 1 then { a with cx := v }
  else if r = 6 then { a with si := v } else a

def look (l : List (UInt64 × V)) (a : UInt64) : V := match l with
  | [] => .top
  | (b, v) :: l => if a = b then v else look l a

def put (l : List (UInt64 × V)) (a : UInt64) (v : V) : List (UInt64 × V) :=
  let l' := l.filter fun p => p.1 ≠ a
  if v = .top then l' else (a, v) :: l'

/-- A stack operand's address. -/
def AS.ea (a : AS) : Ea → Option UInt64
  | .base 4 d => some (a.sp + d)
  | .abs x => some x
  | _ => none

/-- A 64-bit load. -/
def ard (a : AS) (x : UInt64) : Option V :=
  if okCell x then some (look a.cells x) else if okGhcb x then some .top else if x = 0x1000 then some .pml4 else none

/-- A 64-bit store. -/
def awr (a : AS) (x : UInt64) (v : V) : Option AS :=
  if okCell x then some { a with cells := put a.cells x v } else if okGhcb x then some a else none

def apush (a : AS) (v : V) : Option AS := awr { a with sp := a.sp - 8 } (a.sp - 8) v

/-- The byte at a known address of `rom/handlers.S`. -/
def codeByte (x : UInt64) : Option UInt64 :=
  if codeBase ≤ x then (codeNat[x.toNat - Handlers.base]?).map UInt64.ofNat else none

def V.byteAt : V → V
  | .c x => match codeByte x with | some b => .c b | none => .top
  | .np => .nb
  | _ => .top

/-- `cmp`'s ZF: the value against a constant (its low byte, if `b`). -/
def V.eq? (v : V) (k : UInt64) : Option Bool := match v with
  | .c x => some (x == k)
  | .np | .hi => if k < 0xFFFF0000 then some false else none
  | .nb => if portByte k then some false else none
  | _ => none

def acc (z : Option Bool) : Cc → Option Bool
  | .e => z
  | .ne => z.map (!·)
  | _ => none

def AS.go (a : AS) (k : Nat) : AS := { a with rip := a.rip + UInt64.ofNat k }

/-- The successors of `a` by the instruction `i` of `k` bytes; `none`: not covered. -/
def aexec (a : AS) (k : Nat) (i : I) : Option (List AS) :=
  let one := fun (o : Option AS) => o.map fun a => [a.go k]
  -- a register that is not RSP
  let kill := fun (d : Nat) => if d = 4 then none else some [({ a with zf := none }.set d .top).go k]
  match i with
  | .push r => one (apush a (a.get r))
  | .pushI _ => one (apush a .top)
  | .pop r => if r = 4 then none else (ard a a.sp).map fun v => [({ a with sp := a.sp + 8 }.set r v).go k]
  | .movRR w d s => if d = 4 then none else some [(a.set d (if w then a.get s else .top)).go k]
  | .movRI d v => if d = 4 then none else some [(a.set d (if d = 1 then .c v else .top)).go k]
  | .load d e => if d = 4 then none else (a.ea e).bind fun x => (ard a x).map fun v => [(a.set d v).go k]
  | .load8 d (.base 6 0) => if d = 4 then none else some [(a.set d a.si.byteAt).go k]
  | .load8 d _ => if d = 4 then none else some [(a.set d .top).go k]
  | .store e s => one ((a.ea e).bind fun x => awr a x (a.get s))
  | .storeI e v => one ((a.ea e).bind fun x => awr a x (.c v))
  | .movzx _ d _ => if d = 4 then none else some [(a.set d .top).go k]
  | .aluRI .and false 0 v =>
    if a.ax = .cbit ∧ v = 0xFFFFF then some [({ a with zf := some false }.set 0 .top).go k]
    else if a.ax = .odd ∧ v = 1 then some [({ a with zf := none }.set 0 (.c 1)).go k] else kill 0
  | .aluRR .test false 0 0 => some [{ a with zf := (if a.ax = V.c 1 then some false else none) }.go k]
  | .aluRI .add true 4 v => some [{ a with sp := a.sp + v, zf := none }.go k]
  | .aluRR op _ d _ => if op.writes then kill d else some [{ a with zf := none }.go k]
  | .aluRI op _ d _ => if op.writes then kill d else some [{ a with zf := none }.go k]
  | .cmpMI e v => (a.ea e).bind fun x => (ard a x).map fun y => [{ a with zf := y.eq? v }.go k]
  | .addMR e s => (a.ea e).bind fun x => (ard a x).bind fun y =>
      one ((awr a x (match y, a.get s with | .c p, .c q => .c (p + q) | _, _ => .top)).map fun a => { a with zf := none })
  | .cmpAl v => some [{ a with zf := (match a.ax with | .c x => some (x &&& 0xFF == v) | .nb => V.nb.eq? v | _ => none) }.go k]
  | .sh .shr true 0 32 => some [({ a with zf := none }.set 0 (if a.ax = V.pml4 then V.cbit else .top)).go k]
  | .sh .shr false 0 2 => some [({ a with zf := none }.set 0 (if a.ax = V.status then V.odd else .top)).go k]
  | .sh _ w d n => if n = 0 ∨ (if w then 64 else 32) ≤ n then none else kill d
  | .bt set d _ => if set then (if d = 4 then none else some [(a.set d .top).go k]) else some [a.go k]
  | .cmc => some [a.go k]
  | .inc d => kill d
  | .dec d => kill d
  | .lea d _ => if d = 4 then none else some [(a.set d .top).go k]
  | .jcc c t => match acc a.zf c with
      | some true => some [{ a with rip := t }]
      | some false => some [a.go k]
      | none => some [{ a with rip := t }, a.go k]
  | .jmp t => some [{ a with rip := t }]
  | .call t => (apush a (.c (a.rip + UInt64.ofNat k))).map fun a => [{ a with rip := t }]
  | .ret => (ard a a.sp).bind fun v => match v with
      | .c x => some [{ a with rip := x, sp := a.sp + 8 }]
      | _ => none
  | .iretq =>
    if okCell a.sp ∧ okCell (a.sp + 32) then
      match look a.cells a.sp, look a.cells (a.sp + 24) with
      | .c ip, .c sp => some [{ a with rip := ip, sp := sp, zf := none }]
      | _, _ => if a.ret then some [] else none
    else none
  | .rdmsr => if a.cx = .c 0xC0010131 then some [(a.set 0 .status).go k] else if a.cx = .c 0xC0010130 then some [(a.set 0 .top).go k] else none
  | .wrmsr => some [a.go k]
  | .vmgexit => some [a.go k]
  | .pvalidate | .repStos | .lgdt _ | .lidt _ | .ltr _ | .invlpg _ => none
  | .movCr2 d => if d = 4 then none else some [(a.set d .top).go k]
  -- not run under SEV-SNP
  | .outAl => none
  | .cli => some [a.go k]
  | .hlt => some [a.go k]

/-- Forget what is below the stack in use, and at a call or return the registers:
it makes fewer states, and forgetting is always right. -/
def AS.trim (a : AS) (regs : Bool) : AS :=
  let a := if regs then { a with cx := .top, si := .top, zf := none } else a
  -- these two are ends: nothing of where they came from matters
  if a.rip = codeBase + UInt64.ofNat Handlers.vc_fatal ∨ a.rip = codeBase + UInt64.ofNat Handlers.snp_terminate then
    { rip := a.rip, sp := a.sp } else
  { a with cells := a.cells.filter fun p => a.sp ≤ p.1 }

def isCall : I → Bool
  | .call _ | .ret | .iretq | .jmp _ => true
  | _ => false

/-- `a`'s successors, if its instruction is covered, does not begin as a port instruction does (a #VC
injected at it is then fatal), and gives none the right to return to the program that `a` has not. -/
def astep (a : AS) : Option (List AS) :=
  (codeByte a.rip).bind fun c => (fetch a.rip).bind fun (i, k) => (aexec a k i).bind fun l =>
    let l' := l.map (·.trim (isCall i))
    if !portByte c && l'.all (fun b => !b.ret || a.ret) then some l' else none

/-! ## Entries: an event, from a state of which only the address is used -/

/-- After an event with vector `v` (not 29), with or without an error code. -/
def aexc (v : Nat) (err : Bool) : AS := { rip := (gate v).1, sp := if err then 0x707D0 else 0x707D8 }

/-- After a #VC with an error code at an instruction that is no port access. -/
def avcNp : AS := { rip := (gate 29).1, sp := 0x70FD0, cells := [(0x70FD8, .np)] }

/-- After a #VC without an error code, from anywhere in the ROM: the address is where the code would be. -/
def avcHi : AS := { rip := (gate 29).1, sp := 0x70FD8, cells := [(0x70FD8, .hi)] }

/-- After a #VC in the program, with an error code. -/
def avcProg : AS := { rip := (gate 29).1, sp := 0x70FD0, ret := true }

/-- `vc_fatal`, as `vc_handler` comes to it. -/
def aFatal : AS := { rip := codeBase + UInt64.ofNat Handlers.vc_fatal, sp := 0x70FA8 }

def entries : List AS :=
  ((List.range 32).filter (· ≠ 29)).flatMap (fun v => [aexc v true, aexc v false]) ++
    [avcNp, avcHi, avcProg, aFatal]

/-! ## Covering -/

def V.le : V → V → Bool
  | _, .top => true
  | .c a, .nb => a < 256 && !portByte a
  | .np, .hi => true
  | a, b => a == b

/-- Every machine state `a` covers, `b` does. -/
def AS.le (a b : AS) : Bool :=
  a.rip == b.rip && a.sp == b.sp && a.ax.le b.ax && a.cx.le b.cx && a.si.le b.si &&
  (match b.zf with | none => true | z => a.zf == z) && (!b.ret || a.ret) &&
  b.cells.all fun p => (look a.cells p.1).le p.2

/-! ## A set closed under `astep` -/

/-- States by address: a binary tree over the bits of `rip`'s offset in the code. -/
inductive Tree where
  | leaf
  | node (l : Tree) (v : List AS) (r : Tree)

def Tree.at : Nat → Nat → Tree → List AS
  | _, _, .leaf => []
  | 0, _, .node _ v _ => v
  | f + 1, k, .node l v r => if k = 0 then v else if k % 2 = 1 then l.at f (k / 2) else r.at f (k / 2)

def Tree.ins (a : AS) : Nat → Nat → Tree → Tree
  | 0, _, .leaf => .node .leaf [a] .leaf
  | 0, _, .node l v r => .node l (a :: v) r
  | f + 1, k, t =>
    let (l, v, r) := match t with | .leaf => (.leaf, [], .leaf) | .node l v r => (l, v, r)
    if k = 0 then .node l (a :: v) r else if k % 2 = 1 then .node (l.ins a f (k / 2)) v r
    else .node l v (r.ins a f (k / 2))

def AS.key (a : AS) : Nat := a.rip.toNat - Handlers.base

def Tree.has (t : Tree) (a : AS) : Bool := (t.at 12 a.key).any fun b => a.le b

/-- Follow every state of `todo`, but those that are covered already: `true` if that ends, and every
state had successors or an end.  What it has seen is then closed (`closed_of_run`). -/
def follow : Nat → List AS → Tree → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | f + 1, a :: todo, t =>
    if t.has a then follow f todo t else
    match astep a with
    | some l => follow f (l ++ todo) (t.ins a 12 a.key)
    | none => false

end Snpfw.Fwl.Asm
