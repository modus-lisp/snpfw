import Snpfw.Fwl.AsmAbs

/-!
# What the handlers compute: a symbolic run

`srun` runs `rom/handlers.S` on terms over what it starts from (registers, RIP, the host's answers), exactly:
each leaf is an end of the run with the conditions under which it comes there.  `Proofs/AsmSym.lean`
proves that the machine does one of them.
-/

namespace Snpfw.Fwl.Asm

inductive Bop where
  | add | sub | and | or | xor | shl | shr
  deriving DecidableEq, Repr

def Bop.f : Bop → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

/-- A value: a constant, a variable (`vReg` ... `vAny`), an address on the stack, or an operation. -/
inductive T where
  | c (v : UInt64)
  | v (i : Nat)
  | sp (off : UInt64)
  | bin (o : Bop) (a b : T)
  deriving DecidableEq, Repr

def vReg (r : Nat) : T := .v r
def vRip : T := .v 16
def vStatus : T := .v 17
/-- PML4[0] -/
def vPml4 : T := .v 18
/-- RFLAGS in the frame -/
def vFlags : T := .v 19
/-- The `k`-th of `Env.any`'s values from the start of the run. -/
def vAny (k : Nat) : T := .v (32 + k)

/-- A condition. -/
inductive B where
  | k (b : Bool)
  | eq (a : T) (v : UInt64)
  | lt (a b : T)
  | bit (a : T) (n : UInt64)
  | not (b : B)
  | or (a b : B)
  deriving DecidableEq, Repr

/-- An operation, with constants folded. -/
def op2 (o : Bop) (a b : T) : T :=
  if o = .xor ∧ a = b then .c 0 else if o = .and ∧ a = b then a else
  match a, b with
  | .c x, .c y => .c (o.f x y)
  | .sp x, .c y => if o = .add then .sp (x + y) else .bin o a b
  | .bin .and x (.c y), .c z => if o = .and then .bin .and x (.c (y &&& z)) else .bin o a b
  | _, .c y => if o = .add ∧ y = 0 then a else .bin o a b
  | _, _ => .bin o a b

def lowT (w64 : Bool) (t : T) : T := if w64 then t else op2 .and t (.c 0xFFFFFFFF)

def mkEq (a : T) (v : UInt64) : B := match a with
  | .c x => .k (x == v)
  | _ => .eq a v
def mkLt (a b : T) : B := match a, b with
  | .c x, .c y => .k (decide (x < y))
  | _, _ => .lt a b
def mkBit (a : T) (n : UInt64) : B := match a with
  | .c x => .k ((x >>> n) &&& 1 == 1)
  | _ => .bit a n
def mkNot : B → B
  | .k b => .k !b
  | b => .not b

/-- What the host sees of it. -/
inductive TEx where
  | ghcb (a : UInt64) (v : T)
  | wrmsr (msr v : T)
  | vmgexit
  | pvalidate (page size valid : T)
  | fill (a n : UInt64) (v : T)
  | lgdt (a : T)
  | lidt (a : T)
  | ltr (sel : T)
  | invlpg (a : T)
  deriving DecidableEq, Repr

structure S where
  rip : T
  reg : List T
  zf : B := .k false
  cf : B := .k false
  /-- the stack, newest first -/
  cells : List (UInt64 × T) := []
  log : List TEx := []
  n : Nat := 0
  /-- what was decided on the way, newest first -/
  conds : List (B × Bool) := []
  deriving DecidableEq, Repr

/-- What a run is told: which stack offsets it may use, and the bytes of the ROM at some addresses. -/
structure Ctx where
  okOff : UInt64 → Bool
  rom : List (T × T) := []
  /-- addresses to stop at -/
  stops : List UInt64 := []
  /-- offsets are addresses: a constant address with `okOff` is a cell too -/
  base0 : Bool := false

def S.get (s : S) (r : Nat) : T := s.reg.getD r (.c 0)
def S.set (s : S) (r : Nat) (t : T) : S := { s with reg := s.reg.set r t }
def S.go (s : S) (ip : UInt64) (k : Nat) : S := { s with rip := .c (ip + UInt64.ofNat k) }
def S.jump (s : S) (t : T) : S := { s with rip := t }
def S.say (s : S) (e : TEx) : S := { s with log := s.log ++ [e] }
def S.ea (s : S) : Ea → T
  | .base r d => op2 .add (s.get r) (.c d)
  | .abs a => .c a
  | .rip _ => .c 0

def find {α β : Type} [DecidableEq α] (l : List (α × β)) (a : α) : Option β := match l with
  | [] => none
  | (b, v) :: l => if a = b then some v else find l a

def srd (C : Ctx) (s : S) (a : T) : Option (T × S) := match a with
  | .sp o => if C.okOff o then (find s.cells o).map fun t => (t, s) else none
  | .c x => if okGhcb x then some (vAny s.n, { s with n := s.n + 1 }) else if x = 0x1000 then some (vPml4, s)
      else if C.base0 && C.okOff x then (find s.cells x).map fun t => (t, s) else none
  | _ => none

def swr (C : Ctx) (s : S) (a v : T) : Option S := match a with
  | .sp o => if C.okOff o then some { s with cells := (o, v) :: s.cells } else none
  | .c x => if okGhcb x then some { s with log := s.log ++ [.ghcb x v] }
      else if C.base0 && C.okOff x then some { s with cells := (x, v) :: s.cells } else none
  | _ => none

/-- `n` cells from `a`. -/
def sfill (C : Ctx) (v : T) : Nat → UInt64 → S → Option S
  | 0, _, s => some s
  | n + 1, a, s => if C.okOff a then sfill C v n (a + 8) { s with cells := (a, v) :: s.cells } else none

def spush (C : Ctx) (s : S) (v : T) : Option S := match s.get 4 with
  | .sp o => swr C (s.set 4 (.sp (o - 8))) (.sp (o - 8)) v
  | _ => none

def Op.srun (w64 : Bool) (op : Op) (a b : T) : T × B :=
  match op with
  | .add => (lowT w64 (op2 .add a b), mkLt (lowT w64 (op2 .add a b)) a)
  | .or => (op2 .or a b, .k false)
  | .and => (op2 .and a b, .k false)
  | .sub => (lowT w64 (op2 .sub a b), mkLt a b)
  | .xor => (op2 .xor a b, .k false)
  | .cmp => (lowT w64 (op2 .sub a b), mkLt a b)
  | .test => (op2 .and a b, .k false)

def salu (s : S) (op : Op) (w64 : Bool) (d : Nat) (b : T) : S :=
  let r := op.srun w64 (lowT w64 (s.get d)) b
  let s' := { s with zf := mkEq r.1 0, cf := r.2 }
  if op.writes then s'.set d r.1 else s'

def Cc.sholds (z c : B) (cc : Cc) : B :=
  match cc with
  | .b => c
  | .ae => mkNot c
  | .e => z
  | .ne => mkNot z
  | .be => .or c z

/-- An instruction at `ip` that is no conditional jump; `none`: not covered. -/
def sexec (C : Ctx) (s : S) (ip : UInt64) (k : Nat) : I → Option S
  | .push r => (spush C s (s.get r)).map (·.go ip k)
  | .pop r => match s.get 4 with
    | .sp o => (srd C s (.sp o)).map fun (v, s') => ((s'.set 4 (.sp (o + 8))).set r v).go ip k
    | _ => none
  | .movRR w d r => some ((s.set d (lowT w (s.get r))).go ip k)
  | .movRI d v => some ((s.set d (.c v)).go ip k)
  | .load d a => (srd C s (s.ea a)).map fun (v, s') => (s'.set d v).go ip k
  | .load8 d a => (find C.rom (s.ea a)).map fun t => (s.set d t).go ip k
  | .store a r => (swr C s (s.ea a) (s.get r)).map (·.go ip k)
  | .storeI a v => (swr C s (s.ea a) (.c v)).map (·.go ip k)
  | .movzx b d r => some ((s.set d (op2 .and (s.get r) (.c b))).go ip k)
  | .aluRR op w d r => some ((salu s op w d (lowT w (s.get r))).go ip k)
  | .aluRI op w d v => some ((salu s op w d (.c v)).go ip k)
  | .cmpMI a v => (srd C s (s.ea a)).map fun (x, s') => S.go { s' with zf := mkEq x v, cf := mkLt x (.c v) } ip k
  | .addMR a r => (srd C s (s.ea a)).bind fun (x, s') =>
      (swr C s' (s.ea a) (op2 .add x (s.get r))).map fun s'' =>
        S.go { s'' with zf := mkEq (op2 .add x (s.get r)) 0, cf := mkLt (op2 .add x (s.get r)) x } ip k
  | .cmpAl v => some (({ s with zf := mkEq (op2 .and (s.get 0) (.c 0xFF)) v, cf := mkLt (op2 .and (s.get 0) (.c 0xFF)) (.c v) }).go ip k)
  | .sh op w d c =>
    let x := lowT w (s.get d)
    let c' := UInt64.ofNat c
    let bits : UInt64 := if w then 64 else 32
    if c = 0 ∨ bits ≤ c' then none else
    match op with
    | .shl =>
      let v := lowT w (op2 .shl x (.c c'))
      some (({ s with zf := mkEq v 0, cf := mkBit x (bits - c') }.set d v).go ip k)
    | .shr =>
      let v := op2 .shr x (.c c')
      some (({ s with zf := mkEq v 0, cf := mkBit x (c' - 1) }.set d v).go ip k)
    | .rol => none
  | .bt set d c =>
    let c' := UInt64.ofNat (c % 64)
    let s' := { s with cf := mkBit (s.get d) c' }
    some ((if set then s'.set d (op2 .or (s.get d) (.c (1 <<< c'))) else s').go ip k)
  | .cmc => some ({ s with cf := mkNot s.cf }.go ip k)
  | .jmp t => some { s with rip := .c t }
  | .call t => (spush C s (.c (ip + UInt64.ofNat k))).map fun s' => { s' with rip := .c t }
  | .ret => match s.get 4 with
    | .sp o => (srd C s (.sp o)).map fun (v, s') => S.jump (s'.set 4 (.sp (o + 8))) v
    | _ => none
  | .iretq => match s.get 4 with
    | .sp o =>
      (srd C s (.sp o)).bind fun (ip, s1) => (srd C s1 (.sp (o + 8))).bind fun (_, s2) =>
      (srd C s2 (.sp (o + 16))).bind fun (f, s3) => (srd C s3 (.sp (o + 24))).bind fun (sp, s4) =>
      (srd C s4 (.sp (o + 32))).map fun (_, s5) =>
        S.jump { s5.set 4 sp with zf := mkBit f 6, cf := mkBit f 0 } ip
    | _ => none
  | .rdmsr => match lowT false (s.get 1) with
    | .c m =>
      if m = 0xC0010131 then
        some (((s.set 0 (op2 .and vStatus (.c 0xFFFFFFFF))).set 2 (op2 .shr vStatus (.c 32))).go ip k)
      else if m = 0xC0010130 then
        some ((({ s with n := s.n + 1 }.set 0 (op2 .and (vAny s.n) (.c 0xFFFFFFFF))).set 2 (op2 .shr (vAny s.n) (.c 32))).go ip k)
      else none
    | _ => none
  | .wrmsr => some ((s.say (.wrmsr (lowT false (s.get 1))
      (op2 .or (op2 .shl (lowT false (s.get 2)) (.c 32)) (lowT false (s.get 0))))).go ip k)
  | .vmgexit => some ((s.say .vmgexit).go ip k)
  | .pvalidate =>
    let f := vAny (s.n + 1)
    let ex := TEx.pvalidate (s.get 0) (lowT false (s.get 1)) (lowT false (s.get 2))
    let s' := { s with n := s.n + 2, zf := mkBit f 1, cf := mkBit f 0, log := s.log ++ [ex] }
    some ((s'.set 0 (op2 .and (vAny s.n) (.c 0xFFFFFFFF))).go ip k)
  | .repStos => match s.get 7, s.get 1 with
    | .c d, .c c =>
      let s' := (s.set 7 (.c (d + 8 * c))).set 1 (.c 0)
      if d % 8 ≠ 0 ∨ 0x10000 < c.toNat then none
      else if 0x15000 ≤ d.toNat ∧ d.toNat + 8 * c.toNat ≤ 0x16000 then some ((s'.say (.fill d c (s.get 0))).go ip k)
      else if C.base0 ∧ 0x16000 ≤ d.toNat ∧ d.toNat + 8 * c.toNat ≤ 0xFFFF0000 then
        (sfill C (s.get 0) c.toNat d s').map (·.go ip k)
      else none
    | _, _ => none
  | .lgdt a => some ((s.say (.lgdt (s.ea a))).go ip k)
  | .lidt a => some ((s.say (.lidt (s.ea a))).go ip k)
  | .ltr r => some ((s.say (.ltr (op2 .and (s.get r) (.c 0xFFFF)))).go ip k)
  | .invlpg a => some ((s.say (.invlpg (s.ea a))).go ip k)
  | _ => none

/-- Registers the instructions name. -/
def I.regsOk : I → Bool
  | .push r | .pop r | .movRI r _ | .load r _ | .load8 r _ | .store _ r | .aluRI _ _ r _ | .addMR _ r | .sh _ _ r _ | .bt _ r _ | .ltr r => r < 16
  | .movRR _ d s | .movzx _ d s | .aluRR _ _ d s => d < 16 && s < 16
  | _ => true

def Ea.regOk : Ea → Bool
  | .base r _ => r < 16
  | _ => true

def I.eaOk : I → Bool
  | .load _ a | .load8 _ a | .store a _ | .storeI a _ | .cmpMI a _ | .addMR a _ | .lgdt a | .lidt a | .invlpg a => a.regOk
  | _ => true

/-- The ends of a run: an address that is not known, or one of `stops`. -/
def srun (C : Ctx) : Nat → S → Option (List S)
  | 0, _ => none
  | f + 1, s => match s.rip with
    | .c ip =>
      if C.stops.contains ip then some [s] else
      (fetch ip).bind fun (i, k) => match i with
        | .jcc c t => match c.sholds s.zf s.cf with
          | .k true => srun C f { s with rip := .c t }
          | .k false => srun C f (s.go ip k)
          | b => (srun C f { s with rip := .c t, conds := (b, true) :: s.conds }).bind fun l =>
              (srun C f { s.go ip k with conds := (b, false) :: s.conds }).map fun l' => l ++ l'
        | i => if i.regsOk && i.eaOk then (sexec C s ip k i).bind (srun C f) else none
    | _ => some [s]

/-- The run of `srun`, every state on the way checked by `P`; an end is one of `stops`. -/
def srunAll (C : Ctx) (P : S → Bool) : Nat → S → Bool
  | 0, _ => false
  | f + 1, s => P s && match s.rip with
    | .c ip =>
      C.stops.contains ip ||
      match fetch ip with
      | none => false
      | some (i, k) => match i with
        | .jcc c t => match c.sholds s.zf s.cf with
          | .k true => srunAll C P f { s with rip := .c t }
          | .k false => srunAll C P f (s.go ip k)
          | b => srunAll C P f { s with rip := .c t, conds := (b, true) :: s.conds } &&
              srunAll C P f { s.go ip k with conds := (b, false) :: s.conds }
        | i => i.regsOk && i.eaOk && match sexec C s ip k i with
          | some s' => srunAll C P f s'
          | none => false
    | _ => false

/-- Where the instructions from offset `o` up to `e` begin. -/
def starts : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, o, e => if e ≤ o then [] else match fetch (codeBase + UInt64.ofNat o) with
    | some (_, k) => o :: starts f (o + k) e
    | none => []

/-! ## `vc_handler`, for a port instruction -/

def vcFatal : UInt64 := codeBase + UInt64.ofNat Snpfw.Gen.Handlers.vc_fatal

/-- The ROM's bytes `l` at the address the #VC came from. -/
def vcCtx (l : List (T × T)) : Ctx := { okOff := okCell, rom := l, stops := [vcFatal] }

def regs0 : List T := (List.range 16).map T.v

/-- ZF and CF at the start, as bit 0 of two variables. -/
def zf0 : B := .bit (.v 20) 0
def cf0 : B := .bit (.v 21) 0

/-- What delivery leaves, on IST2. -/
def vcStart (err : T) : S :=
  { rip := .c (gate 29).1, reg := regs0.set 4 (.sp 0x70FD0), n := 3, zf := zf0, cf := cf0,
    cells := [(0x70FD0, err), (0x70FD8, vRip), (0x70FE0, vAny 2), (0x70FE8, vFlags), (0x70FF0, vReg 4), (0x70FF8, vAny 0)] }

/-- The port instructions: whether IN, the width, the length (as `portAt`). -/
def portOf (b0 b1 : UInt64) : Option (Bool × Nat × Nat) :=
  if b0 = 0x66 then (if b1 = 0xED then some (true, 2, 2) else if b1 = 0xEF then some (false, 2, 2) else none)
  else if b0 = 0xEC then some (true, 1, 1)
  else if b0 = 0xEE then some (false, 1, 1)
  else if b0 = 0xED then some (true, 4, 1)
  else if b0 = 0xEF then some (false, 4, 1)
  else none

def maskOf (w : Nat) : UInt64 := if w = 1 then 0xFF else if w = 2 then 0xFFFF else 0xFFFFFFFF

/-- SW_EXITINFO1 but for the port: IN, the width's bit, 64-bit addresses. -/
def infoK (i : Bool) (w : Nat) : UInt64 := (if i then (1 : UInt64) else 0) ||| (UInt64.ofNat w <<< (4 : UInt64)) ||| 0x200

/-- The request the handler sends, as terms. -/
def vcLog (i : Bool) (w : Nat) : List TEx :=
  [.ghcb 0x15390 (.c 0x7B),
   .ghcb 0x15398 (.bin .or (.c (infoK i w)) (.bin .and (.bin .shl (.bin .and (vReg 2) (.c 0xFFFF)) (.c 16)) (.c 0xFFFFFFFF))),
   .ghcb 0x153A0 (.c 0),
   .ghcb 0x151F8 (if i then .c 0 else .bin .and (vReg 0) (.c (maskOf w))),
   .ghcb 0x153F0 (.c 0x8000000000000000), .ghcb 0x153F8 (.c 0x1C000000000000), .ghcb 0x15FF8 (.c 0x20000),
   .wrmsr (.c 0xC0010130) (.c 0x15000), .vmgexit]

/-- RAX after it. -/
def vcRax (i : Bool) (w : Nat) : T :=
  if !i then vReg 0
  else if w = 4 then .bin .and (vAny 5) (.c 0xFFFFFFFF)
  else .bin .or (.bin .and (vAny 5) (.c (maskOf w))) (.bin .and (vReg 0) (.c (if w = 1 then 0xFFFFFFFFFFFFFF00 else 0xFFFFFFFFFFFF0000)))

/-- The host reported an error; it gave no RAX. -/
def vcErr : B := .not (.eq (.bin .and (vAny 3) (.c 0xFFFFFFFF)) 0)
def vcNone : B := .not (.bit (vAny 4) 63)

def vcBack (i : Bool) (w len : Nat) (s : S) : Bool :=
  s.rip = .bin .add vRip (.c (UInt64.ofNat len)) && s.reg = regs0.set 0 (vcRax i w) && s.zf = .bit vFlags 6 &&
  s.cf = .bit vFlags 0 && s.log = vcLog i w && s.conds.contains (vcErr, false) && (!i || s.conds.contains (vcNone, false))

def vcDead (i : Bool) (w : Nat) (s : S) : Bool :=
  s.rip = .c vcFatal && s.get 4 = .sp 0x70FA8 && s.log = vcLog i w &&
  (s.conds.contains (vcErr, true) || (i && s.conds.contains (vcNone, true)))

/-- The run has only these ends. -/
def vcCheck (l : List (T × T)) (i : Bool) (w len : Nat) : Bool :=
  match srun (vcCtx l) 200 (vcStart (.c 0x7B)) with
  | some r => r.all fun s => vcBack i w len s || vcDead i w s
  | none => false

/-! Every other #VC: the two bytes and the error code are variables. -/

def vB0 : T := .v 24
def vB1 : T := .v 22
def vErr : T := .v 23

/-- `t = k` was found on the way. -/
def S.found (s : S) (t : T) (k : UInt64) : Bool := s.conds.contains (.eq t k, true) || s.conds.contains (.not (.eq t k), false)

def vcStop (s : S) : Bool := s.rip = .c vcFatal && s.get 4 = .sp 0x70FA8

def b0T : T := .bin .and vB0 (.c 0xFF)
def b1T : T := .bin .and vB1 (.c 0xFF)

/-- It stops, unless it has seen the error code 0x7B and a port instruction. -/
def vcElse (s : S) : Bool :=
  vcStop s || (s.found vErr 0x7B && ((s.found b0T 0x66 && (s.found b1T 0xED || s.found b1T 0xEF)) ||
    ((s.found b0T 0xEC || s.found b0T 0xEE || s.found b0T 0xED || s.found b0T 0xEF))))

def vcCheckElse : Bool :=
  match srun (vcCtx [(vRip, vB0), (.bin .add vRip (.c 1), vB1)]) 200 (vcStart vErr) with
  | some r => r.all vcElse
  | none => false

/-! ## `fw_prim_vmgexit_msr` and `fw_prim_pvalidate`, called with the return address on the stack -/

/-- The stack they use: from the return address down. -/
def primOff (o : UInt64) : Bool := o % 8 == 0 && o + 64 ≤ 64

def primCtx : Ctx := { okOff := primOff }
def vRet : T := .v 25

def primStart (p : Nat) : S := { rip := .c (codeBase + UInt64.ofNat p), reg := regs0.set 4 (.sp 0), zf := zf0, cf := cf0, cells := [(0, vRet)] }

/-- The run passed `b = v`. -/
def S.knew (s : S) (b : B) (v : Bool) : Bool := s.conds.contains (b, v)
/-- A path no machine takes: a condition both ways. -/
def S.never (s : S) : Bool := s.conds.any fun p => s.conds.contains (p.1, !p.2)

/-- No C-bit in PML4[0]; SEV_STATUS without SNP. -/
def noC : B := .eq (.bin .and (.bin .shr vPml4 (.c 32)) (.c 0xFFFFF)) 0
def noSnpB : B := .eq (.bin .and (.bin .shr (.bin .and vStatus (.c 0xFFFFFFFF)) (.c 2)) (.c 1)) 0

/-- Back at the caller, the registers the ABI keeps kept. -/
def primRet (s : S) : Bool :=
  s.rip = vRet && s.get 4 = .sp 8 && [3, 5, 12, 13, 14, 15].all fun r => s.get r = .v r

def lowOf (t : T) : T := .bin .and t (.c 0xFFFFFFFF)

/-- The GHCB MSR protocol with the request `r`. -/
def msrLog (r : T) : List TEx :=
  [.wrmsr (.c 0xC0010130) (.bin .or (.bin .shl (lowOf (.bin .shr r (.c 32))) (.c 32)) (lowOf r)), .vmgexit]

def msrAns : T := .bin .or (lowOf (vAny 0)) (.bin .shl (.bin .shr (vAny 0) (.c 32)) (.c 32))

def S.snp (s : S) : Bool := s.knew noC false && s.knew noSnpB false
def S.noSnp (s : S) : Bool := s.knew noC true || s.knew noSnpB true

def msrEnd (s : S) : Bool := s.never || (primRet s &&
  ((s.snp && s.log = msrLog (vReg 7) && s.get 0 = msrAns) || (s.noSnp && s.log = [] && s.get 0 = .c 0x15)))

def badPage : B := .not (.eq (.bin .and (vReg 7) (.c 0xFFF)) 0)
def badSize : B := .not (.eq (vReg 6) 0)
def pvChanged : B := .not (.bit (vAny 1) 0)
def pvErr : B := .not (.eq (lowOf (vAny 0)) 0)

def pvEnd (s : S) : Bool := s.never || (primRet s &&
  ((s.snp && s.log = [.pvalidate (vReg 7) (lowOf (vReg 6)) (lowOf (vReg 2))] &&
     ((s.get 0 = lowOf (vAny 0) && (s.knew pvChanged true || s.knew pvErr true)) ||
      (s.get 0 = .c 0x100 && s.knew pvChanged false && s.knew pvErr false))) ||
   (s.noSnp && s.log = [] &&
     ((s.get 0 = .c 1 && (s.knew badPage true || s.knew badSize true)) ||
      (s.get 0 = .c 0 && s.knew badPage false && s.knew badSize false)))))

def primCheckTo (stops : List UInt64) (p : Nat) (f : S → Bool) : Bool :=
  match srun { primCtx with stops := stops } 100 (primStart p) with
  | some r => r.all f
  | none => false

def primCheck (p : Nat) (f : S → Bool) : Bool := primCheckTo [] p f

end Snpfw.Fwl.Asm
