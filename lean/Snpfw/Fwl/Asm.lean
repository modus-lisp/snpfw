import Snpfw.Gen.Handlers

/-!
# A 64-bit machine for `rom/handlers.S`

The exception handlers, the GHCB protocols and the two primitives without a routine of their own are
assembly, `rom/handlers.S`, and so is the 64-bit set-up; the ROM has their bytes from `Gen/Handlers.lean`.  This is the machine those
bytes run on: a decoder for the instruction forms they use, from the AMD64 manual's opcode tables
(`decodeA`; `test/handlers.sh` compares it with objdump), and what each does (`execA`).

Memory is 64-bit cells at aligned addresses (`A.cell`), private memory but for three places:

* the GHCB page, 0x15000-0x15fff, is shared: a load from it is whatever the host likes at that
  moment, and every store to it, which the host sees, is logged;
* single bytes are only loaded, from the ROM (`Env.rom`); from anywhere else, any value;
* an access that is not aligned, or a 64-bit one to the ROM, has no rule: the machine is stuck, and the
  theorems say it never is.

What is not computed here comes from `Env.any`, a stream of arbitrary values: the host's answers, and CS,
SS, CR2 and the other bits of RFLAGS.

ASSUMED: the decoder and `execA` are the manual's; OUT and IN are a #VC with error code 0x7B (IOIO), as
SEV-SNP makes them, delivered with the RIP of the instruction; `deliver` is how the CPU delivers an
exception (IST stack, the gate in `idt64`); PVALIDATE's answer is `Env.any`'s (`Machine.lean` says what it
can be); and that the code and `Env.rom` are the ROM's bytes as the launch put them (that no store reaches
them is proved: `Proofs/RomKept.lean`).  LTR also sets the busy bit of the descriptor
it loads (in the set-up's own page, `rom/handlers.S`'s IST_PAGE), which is not in `A.cell`.
-/

namespace Snpfw.Fwl.Asm
open Snpfw.Gen

/-! ## Instructions -/

/-- A memory operand: `[r + d]`, `[a]`, or `[rip + d]` (`d` from the next instruction). -/
inductive Ea where
  | base (r : Nat) (d : UInt64)
  | abs (a : UInt64)
  | rip (d : UInt64)
  deriving DecidableEq, Repr

inductive Op where
  | add | or | and | sub | xor | cmp | test
  deriving DecidableEq, Repr

inductive Sh where
  | shl | shr | rol
  deriving DecidableEq, Repr

inductive Cc where
  | b | ae | e | ne | be
  deriving DecidableEq, Repr

inductive I where
  | push (r : Nat)
  | pushI (v : UInt64)
  | pop (r : Nat)
  /-- `w64`: a 64-bit operation; otherwise 32-bit, which clears the upper half -/
  | movRR (w64 : Bool) (d s : Nat)
  | movRI (d : Nat) (v : UInt64)
  | load (d : Nat) (a : Ea)
  | load8 (d : Nat) (a : Ea)
  | store (a : Ea) (s : Nat)
  | storeI (a : Ea) (v : UInt64)
  /-- `movzx r32, r8/r16`: the low bits `m` -/
  | movzx (m : UInt64) (d s : Nat)
  | aluRR (op : Op) (w64 : Bool) (d s : Nat)
  | aluRI (op : Op) (w64 : Bool) (d : Nat) (v : UInt64)
  /-- `cmp qword [a], imm` -/
  | cmpMI (a : Ea) (v : UInt64)
  /-- `add qword [a], r` -/
  | addMR (a : Ea) (s : Nat)
  /-- `cmp al, imm8` -/
  | cmpAl (v : UInt64)
  | sh (op : Sh) (w64 : Bool) (d : Nat) (n : Nat)
  /-- `bt`/`bts r64, n` -/
  | bt (set : Bool) (d : Nat) (n : Nat)
  | cmc
  /-- `inc r64`; `dec r32`: the carry stays -/
  | inc (d : Nat)
  | dec (d : Nat)
  | lea (d : Nat) (a : Ea)
  | jcc (c : Cc) (t : UInt64)
  | jmp (t : UInt64)
  | call (t : UInt64)
  | ret
  | iretq
  | rdmsr
  | wrmsr
  | vmgexit
  | pvalidate
  | movCr2 (d : Nat)
  /-- `rep stosq` -/
  | repStos
  | lgdt (a : Ea)
  | lidt (a : Ea)
  | ltr (r : Nat)
  | invlpg (a : Ea)
  | outAl
  | cli
  | hlt
  deriving DecidableEq, Repr

/-! ## Decoding -/

def sx8 (b : Nat) : UInt64 := if b < 128 then UInt64.ofNat b else UInt64.ofNat (2 ^ 64 - 256 + b)
def le32 : List Nat → Option Nat
  | a :: b :: c :: d :: _ => some (a + 256 * b + 65536 * c + 16777216 * d)
  | _ => none
def sx32 (v : Nat) : UInt64 := if v < 2 ^ 31 then UInt64.ofNat v else UInt64.ofNat (2 ^ 64 - 2 ^ 32 + v)

/-- The operand a ModRM byte (and what follows) names: a register or memory, and the bytes used. -/
inductive Rm where
  | reg (r : Nat)
  | mem (a : Ea)

def decodeRm (rexB rexX : Nat) : List Nat → Option (Rm × Nat)
  | m :: l =>
    let md := m / 64
    let rm := m % 8
    if md = 3 then some (.reg (rm + 8 * rexB), 1)
    else if rm = 4 then
      match l with
      | s :: l =>
        -- no index register
        if s / 8 % 8 = 4 ∧ rexX = 0 then
          if md = 0 then
            (if s % 8 = 5 then (le32 l).map fun d => (.mem (.abs (sx32 d)), 6)
             else some (.mem (.base (s % 8 + 8 * rexB) 0), 2))
          else if md = 1 then
            match l with
            | d :: _ => some (.mem (.base (s % 8 + 8 * rexB) (sx8 d)), 3)
            | _ => none
          else none
        else none
      | _ => none
    else if md = 0 then
      (if rm = 5 then (le32 l).map fun d => (.mem (.rip (sx32 d)), 5)
       else some (.mem (.base (rm + 8 * rexB) 0), 1))
    else if md = 1 then
      match l with
      | d :: _ => some (.mem (.base (rm + 8 * rexB) (sx8 d)), 2)
      | _ => none
    else none
  | _ => none

/-- The ModRM byte's other field. -/
def regOf (rexR : Nat) : List Nat → Nat
  | m :: _ => m / 8 % 8 + 8 * rexR
  | _ => 0

def op83 : Nat → Option Op
  | 0 => some .add | 1 => some .or | 4 => some .and | 5 => some .sub | 6 => some .xor | 7 => some .cmp
  | _ => none

def ccOf : Nat → Option Cc
  | 2 => some .b | 3 => some .ae | 4 => some .e | 5 => some .ne | 6 => some .be
  | _ => none

/-- An immediate of an operation: sign-extended, its upper half dropped for a 32-bit one. -/
def immW (w64 : Bool) (v : UInt64) : UInt64 := if w64 then v else v &&& 0xFFFFFFFF

/-- The instruction after its prefixes; `pc` is the address of the opcode byte, `n` the bytes of
prefixes before it (the length returned counts them). -/
def decodeOp (pc : UInt64) (n w r x b : Nat) : List Nat → Option (I × Nat)
  | o :: l =>
    let w64 := w = 1
    -- an address `k` bytes after the opcode plus a displacement
    let rel := fun (k : Nat) (d : UInt64) => pc + UInt64.ofNat k + d
    if 0x50 ≤ o ∧ o < 0x58 then some (.push (o - 0x50 + 8 * b), n + 1)
    else if 0x58 ≤ o ∧ o < 0x60 then some (.pop (o - 0x58 + 8 * b), n + 1)
    else if o = 0x6A then l.head?.map fun v => (.pushI (sx8 v), n + 2)
    else if o = 0x09 ∨ o = 0x31 ∨ o = 0x85 ∨ o = 0x89 ∨ o = 0x01 then
      (decodeRm b x l).bind fun (rm, k) =>
        let s := regOf r l
        match rm with
        | .reg d =>
          some (if o = 0x09 then .aluRR .or w64 d s else if o = 0x31 then .aluRR .xor w64 d s
                else if o = 0x85 then .aluRR .test w64 d s else if o = 0x89 then .movRR w64 d s
                else .aluRR .add w64 d s, n + 1 + k)
        | .mem a => if w64 then (if o = 0x89 then some (.store a s, n + 1 + k)
                      else if o = 0x01 then some (.addMR a s, n + 1 + k) else none) else none
    else if o = 0x8B then
      (decodeRm b x l).bind fun (rm, k) => match rm with
        | .mem a => if w64 then some (.load (regOf r l) a, n + 1 + k) else none
        | .reg _ => none
    else if o = 0x8D then
      (decodeRm b x l).bind fun (rm, k) => match rm with
        | .mem (.rip d) => if w64 then some (.lea (regOf r l) (.abs (rel (1 + k) d)), n + 1 + k) else none
        | _ => none
    else if o = 0x25 then (le32 l).map fun v => (.aluRI .and w64 0 (immW w64 (sx32 v)), n + 5)
    else if o = 0x3C then l.head?.map fun v => (.cmpAl (UInt64.ofNat v), n + 2)
    else if o = 0x83 then
      (decodeRm b x l).bind fun (rm, k) => (l.drop k).head?.bind fun v => match rm with
        | .reg d => (op83 (regOf 0 l)).map fun op => (.aluRI op w64 d (immW w64 (sx8 v)), n + 2 + k)
        | .mem a => if w64 ∧ regOf 0 l = 7 then some (.cmpMI a (sx8 v), n + 2 + k) else none
    else if o = 0x81 then
      (decodeRm b x l).bind fun (rm, k) => (le32 (l.drop k)).bind fun v => match rm with
        | .reg d => (op83 (regOf 0 l)).map fun op => (.aluRI op w64 d (immW w64 (sx32 v)), n + 5 + k)
        | .mem _ => none
    else if o = 0xF7 then
      (decodeRm b x l).bind fun (rm, k) => (le32 (l.drop k)).bind fun v => match rm with
        | .reg d => if regOf 0 l = 0 then some (.aluRI .test w64 d (immW w64 (sx32 v)), n + 5 + k) else none
        | .mem _ => none
    else if o = 0xC7 then
      (decodeRm b x l).bind fun (rm, k) => (le32 (l.drop k)).bind fun v =>
        if w64 ∧ regOf 0 l = 0 then match rm with
          | .reg d => some (.movRI d (sx32 v), n + 5 + k)
          | .mem a => some (.storeI a (sx32 v), n + 5 + k)
        else none
    else if 0xB8 ≤ o ∧ o < 0xC0 then
      (if w64 then (le32 l).bind fun v => (le32 (l.drop 4)).map fun v' =>
         (.movRI (o - 0xB8 + 8 * b) (UInt64.ofNat (v + 4294967296 * v')), n + 9)
       else (le32 l).map fun v => (.movRI (o - 0xB8 + 8 * b) (UInt64.ofNat v), n + 5))
    else if o = 0xC1 ∨ o = 0xD1 then
      (decodeRm b x l).bind fun (rm, k) =>
        (if o = 0xC1 then (l.drop k).head? else some 1).bind fun v => match rm with
          | .reg d =>
            let len := if o = 0xC1 then n + 2 + k else n + 1 + k
            (if regOf 0 l = 0 then some .rol else if regOf 0 l = 4 then some .shl
             else if regOf 0 l = 5 then some .shr else none).map fun op => (.sh op w64 d v, len)
          | .mem _ => none
    else if o = 0xFF then
      (decodeRm b x l).bind fun (rm, k) => match rm with
        | .reg d => if regOf 0 l = 0 ∧ w64 then some (.inc d, n + 1 + k)
            else if regOf 0 l = 1 ∧ ¬ w64 then some (.dec d, n + 1 + k) else none
        | .mem _ => none
    else if o = 0xF5 then some (.cmc, n + 1)
    else if 0x70 ≤ o ∧ o < 0x80 then
      l.head?.bind fun v => (ccOf (o - 0x70)).map fun c => (.jcc c (rel 2 (sx8 v)), n + 2)
    else if o = 0xEB then l.head?.map fun v => (.jmp (rel 2 (sx8 v)), n + 2)
    else if o = 0xE9 then (le32 l).map fun v => (.jmp (rel 5 (sx32 v)), n + 5)
    else if o = 0xE8 then (le32 l).map fun v => (.call (rel 5 (sx32 v)), n + 5)
    else if o = 0xC3 then some (.ret, n + 1)
    else if o = 0xCF then (if w64 then some (.iretq, n + 1) else none)
    else if o = 0xEE then some (.outAl, n + 1)
    else if o = 0xFA then some (.cli, n + 1)
    else if o = 0xF4 then some (.hlt, n + 1)
    else if o = 0x0F then
      match l with
      | p :: l =>
        if p = 0x30 then some (.wrmsr, n + 2)
        else if p = 0x32 then some (.rdmsr, n + 2)
        else if p = 0x00 then
          (decodeRm b x l).bind fun (rm, k) => match rm with
            | .reg d => if regOf 0 l = 3 then some (.ltr d, n + 2 + k) else none
            | .mem _ => none
        else if p = 0x01 then
          (decodeRm b x l).bind fun (rm, k) => match rm with
            | .reg _ => none
            | .mem a =>
              let a := match a with | .rip d => .abs (rel (2 + k) d) | a => a
              (if regOf 0 l = 2 then some (.lgdt a) else if regOf 0 l = 3 then some (.lidt a)
               else if regOf 0 l = 7 then some (.invlpg a) else none).map fun i => (i, n + 2 + k)
        else if p = 0x20 then
          (if regOf r l = 2 then match decodeRm b x l with
            | some (.reg d, k) => some (.movCr2 d, n + 2 + k)
            | _ => none
           else none)
        else if 0x80 ≤ p ∧ p < 0x90 then
          (le32 l).bind fun v => (ccOf (p - 0x80)).map fun c => (.jcc c (rel 6 (sx32 v)), n + 6)
        else if p = 0xB6 ∨ p = 0xB7 then
          (decodeRm b x l).bind fun (rm, k) => match rm with
            -- without REX, registers 4-7 would be AH-BH
            | .reg s => if s < 4 then
                some (.movzx (if p = 0xB6 then 0xFF else 0xFFFF) (regOf r l) s, n + 2 + k) else none
            | .mem a => if p = 0xB6 then some (.load8 (regOf r l) a, n + 2 + k) else none
        else if p = 0xBA then
          (decodeRm b x l).bind fun (rm, k) => (l.drop k).head?.bind fun v => match rm with
            | .reg d => if ¬ w64 then none else if regOf 0 l = 4 then some (.bt false d v, n + 3 + k)
                else if regOf 0 l = 5 then some (.bt true d v, n + 3 + k) else none
            | .mem _ => none
        else none
      | _ => none
    else none
  | _ => none

/-- The instruction at address `pc`. -/
def decodeA (pc : UInt64) : List Nat → Option (I × Nat)
  | 0xF2 :: 0x0F :: 0x01 :: 0xFF :: _ => some (.pvalidate, 4)
  | 0xF3 :: 0x0F :: 0x01 :: 0xD9 :: _ => some (.vmgexit, 4)
  | 0xF3 :: 0x48 :: 0xAB :: _ => some (.repStos, 3)
  | o :: l =>
    if 0x40 ≤ o ∧ o < 0x50 then
      decodeOp (pc + 1) 1 (o / 8 % 2) (o / 4 % 2) (o / 2 % 2) (o % 2) l
    else decodeOp pc 0 0 0 0 0 (o :: l)
  | [] => none

/-! ## The machine -/

/-- What a run does besides its registers and private memory, in order: what the host sees, and the CPU's tables. -/
inductive Ex where
  /-- a store to the GHCB page -/
  | ghcb (a v : UInt64)
  | wrmsr (msr v : UInt64)
  | vmgexit
  | pvalidate (page size valid : UInt64)
  /-- `n` quadwords of the GHCB page, from `a`, set to `v` -/
  | fill (a n v : UInt64)
  /-- GDTR, IDTR loaded from the ten bytes at `a`; TR with the selector; the TLB entry of `a` dropped -/
  | lgdt (a : UInt64)
  | lidt (a : UInt64)
  | ltr (sel : UInt64)
  | invlpg (a : UInt64)
  deriving DecidableEq, Repr

structure A where
  rip : UInt64
  reg : Nat → UInt64
  zf : Bool
  cf : Bool
  cell : UInt64 → UInt64
  log : List Ex
  /-- how many of `Env.any`'s values are used -/
  n : Nat

structure Env where
  any : Nat → UInt64
  rom : UInt64 → UInt8
  /-- the MSR SEV_STATUS -/
  status : UInt64

def codeBase : UInt64 := UInt64.ofNat Handlers.base
def codeNat : List Nat := Handlers.code.map UInt8.toNat

def A.next (m : A) (k : Nat) : A := { m with rip := m.rip + UInt64.ofNat k }
def A.set (m : A) (r : Nat) (v : UInt64) : A := { m with reg := fun q => if q = r then v else m.reg q }

def A.say (m : A) (e : Ex) : A := { m with log := m.log ++ [e] }

def Ea.addr (m : A) : Ea → UInt64
  | .base r d => m.reg r + d
  | .abs a => a
  | .rip _ => 0    -- `decodeOp` resolves it

def inGhcb (a : UInt64) : Prop := 0x15000 ≤ a ∧ a < 0x16000
def inRom (a : UInt64) : Prop := 0xFFFF0000 ≤ a ∧ a ≤ 0xFFFFFFFF
instance (a : UInt64) : Decidable (inGhcb a) := by unfold inGhcb; infer_instance
instance (a : UInt64) : Decidable (inRom a) := by unfold inRom; infer_instance

/-- Load 64 bits. -/
def rd (E : Env) (m : A) (a : UInt64) : Option (UInt64 × A) :=
  if a % 8 ≠ 0 ∨ inRom a then none
  else if inGhcb a then some (E.any m.n, { m with n := m.n + 1 })
  else some (m.cell a, m)

/-- Store 64 bits. -/
def wr (m : A) (a v : UInt64) : Option A :=
  if a % 8 ≠ 0 ∨ inRom a then none
  else if inGhcb a then some { m with log := m.log ++ [.ghcb a v] }
  else some { m with cell := fun x => if x = a then v else m.cell x }

def push (m : A) (v : UInt64) : Option A := wr (m.set 4 (m.reg 4 - 8)) (m.reg 4 - 8) v

def lowW (w64 : Bool) (v : UInt64) : UInt64 := if w64 then v else v &&& 0xFFFFFFFF

/-- Result and carry, of operands of the operation's width. -/
def Op.run (w64 : Bool) : Op → UInt64 → UInt64 → UInt64 × Bool
  | .add, a, b => (lowW w64 (a + b), decide (lowW w64 (a + b) < a))
  | .or, a, b => (a ||| b, false)
  | .and, a, b => (a &&& b, false)
  | .sub, a, b => (lowW w64 (a - b), decide (a < b))
  | .xor, a, b => (a ^^^ b, false)
  | .cmp, a, b => (lowW w64 (a - b), decide (a < b))
  | .test, a, b => (a &&& b, false)

def Op.writes : Op → Bool
  | .cmp | .test => false
  | _ => true

def alu (m : A) (op : Op) (w64 : Bool) (d : Nat) (b : UInt64) : A :=
  let r := op.run w64 (lowW w64 (m.reg d)) b
  let m' := { m with zf := r.1 == 0, cf := r.2 }
  if op.writes then m'.set d r.1 else m'

def Cc.holds (z c : Bool) : Cc → Bool
  | .b => c
  | .ae => !c
  | .e => z
  | .ne => !z
  | .be => c || z

/-- The IDT's gate for a vector: the handler and the IST stack it names, from `idt64`'s bytes. -/
def gate (v : Nat) : UInt64 × Nat :=
  let b := fun k => codeNat.getD (Handlers.idt64 + 16 * v + k) 0
  (UInt64.ofNat (b 0 + 256 * b 1 + 65536 * b 6 + 16777216 * b 7), b 4 % 8)

/-- The tops of the IST stacks, as `rom/handlers.S` writes them in the TSS. -/
def istTop (i : Nat) : UInt64 := if i = 2 then 0x71000 else 0x70800

/-- RFLAGS: the two flags modelled, the rest any. -/
def flagsWord (m : A) (x : UInt64) : UInt64 :=
  (x &&& 0xFFFFFFFFFFFFFFBE) ||| (if m.cf then 1 else 0) ||| (if m.zf then 64 else 0)

/-- Deliver vector `v` (below 32) with RIP as it is: the frame on the gate's IST stack. -/
def deliver (E : Env) (m : A) (v : Nat) (err : Option UInt64) : Option A :=
  let g := gate v
  let m0 := { m with n := m.n + 3 }
  (push (m0.set 4 (istTop g.2)) (E.any m.n)).bind fun m1 =>       -- SS
  (push m1 (m.reg 4)).bind fun m2 =>
  (push m2 (flagsWord m (E.any (m.n + 1)))).bind fun m3 =>
  (push m3 (E.any (m.n + 2))).bind fun m4 =>                       -- CS
  (push m4 m.rip).bind fun m5 =>
  (match err with | some e => push m5 e | none => some m5).map fun (m6 : A) => { m6 with rip := g.1 }

/-- What an instruction of `k` bytes does; `none`: stuck. -/
def execA (E : Env) (m : A) (k : Nat) : I → Option A
  | .push r => (push m (m.reg r)).map (·.next k)
  | .pushI v => (push m v).map (·.next k)
  | .pop r => (rd E m (m.reg 4)).map fun (v, m') => ((m'.set 4 (m.reg 4 + 8)).set r v).next k
  | .movRR w d s => some ((m.set d (lowW w (m.reg s))).next k)
  | .movRI d v => some ((m.set d v).next k)
  | .load d a => (rd E m (a.addr m)).map fun (v, m') => (m'.set d v).next k
  | .load8 d a =>
    if inRom (a.addr m) then some ((m.set d (E.rom (a.addr m)).toUInt64).next k)
    else some (({ m with n := m.n + 1 }.set d (E.any m.n &&& 0xFF)).next k)
  | .store a s => (wr m (a.addr m) (m.reg s)).map (·.next k)
  | .storeI a v => (wr m (a.addr m) v).map (·.next k)
  | .movzx b d s => some ((m.set d (m.reg s &&& b)).next k)
  | .aluRR op w d s => some ((alu m op w d (lowW w (m.reg s))).next k)
  | .aluRI op w d v => some ((alu m op w d v).next k)
  | .cmpMI a v => (rd E m (a.addr m)).map fun (x, m') => A.next { m' with zf := x == v, cf := decide (x < v) } k
  | .addMR a s => (rd E m (a.addr m)).bind fun (x, m') =>
      (wr m' (a.addr m) (x + m.reg s)).map fun m'' =>
        A.next { m'' with zf := x + m.reg s == 0, cf := decide (x + m.reg s < x) } k
  | .cmpAl v => some (({ m with zf := m.reg 0 &&& 0xFF == v, cf := decide (m.reg 0 &&& 0xFF < v) }).next k)
  | .sh op w d c =>
    let x := lowW w (m.reg d)
    let c' := UInt64.ofNat c
    let bits : UInt64 := if w then 64 else 32
    -- `rom/handlers.S` shifts by 1 to 63 (31) only
    if c = 0 ∨ bits ≤ c' then none else
    match op with
    | .shl =>
      let v := lowW w (x <<< c')
      some (({ m with zf := v == 0, cf := (x >>> (bits - c')) &&& 1 == 1 }.set d v).next k)
    | .shr =>
      let v := x >>> c'
      some (({ m with zf := v == 0, cf := (x >>> (c' - 1)) &&& 1 == 1 }.set d v).next k)
    | .rol =>
      let v := lowW w (x <<< c') ||| (x >>> (bits - c'))
      some (({ m with cf := v &&& 1 == 1 }.set d v).next k)
  | .bt set d c =>
    let c' := UInt64.ofNat (c % 64)
    let m' := { m with cf := (m.reg d >>> c') &&& 1 == 1 }
    some ((if set then m'.set d (m.reg d ||| (1 <<< c')) else m').next k)
  | .cmc => some ({ m with cf := !m.cf }.next k)
  | .inc d => some (({ m with zf := m.reg d + 1 == 0 }.set d (m.reg d + 1)).next k)
  | .dec d =>
    let v := lowW false (lowW false (m.reg d) - 1)
    some (({ m with zf := v == 0 }.set d v).next k)
  | .lea d a => some ((m.set d (a.addr m)).next k)
  | .jcc c t => some (if c.holds m.zf m.cf then { m with rip := t } else m.next k)
  | .jmp t => some { m with rip := t }
  | .call t => (push m (m.rip + UInt64.ofNat k)).map fun m' => { m' with rip := t }
  | .ret => (rd E m (m.reg 4)).map fun (v, m') => { m'.set 4 (m.reg 4 + 8) with rip := v }
  /- from the same privilege level: RIP, CS, RFLAGS, RSP, SS -/
  | .iretq =>
    let s := m.reg 4
    (rd E m s).bind fun (ip, m1) => (rd E m1 (s + 8)).bind fun (_, m2) => (rd E m2 (s + 16)).bind fun (f, m3) =>
    (rd E m3 (s + 24)).bind fun (sp, m4) => (rd E m4 (s + 32)).map fun (_, m5) =>
      { m5.set 4 sp with rip := ip, zf := (f >>> 6) &&& 1 == 1, cf := f &&& 1 == 1 }
  | .rdmsr =>
    let c := lowW false (m.reg 1)
    if c = 0xC0010131 then some (((m.set 0 (E.status &&& 0xFFFFFFFF)).set 2 (E.status >>> 32)).next k)
    else if c = 0xC0010130 then
      some ((({ m with n := m.n + 1 }.set 0 (E.any m.n &&& 0xFFFFFFFF)).set 2 (E.any m.n >>> 32)).next k)
    else none
  | .wrmsr => some ((m.say (.wrmsr (lowW false (m.reg 1)) ((lowW false (m.reg 2) <<< 32) ||| lowW false (m.reg 0)))).next k)
  | .vmgexit => some ((m.say .vmgexit).next k)
  /- `rax` the page, `ecx` the size, `edx` the bit: EAX the answer, CF set if nothing changed -/
  | .pvalidate =>
    let f := E.any (m.n + 1)
    let ex := Ex.pvalidate (m.reg 0) (lowW false (m.reg 1)) (lowW false (m.reg 2))
    let m' := { m with n := m.n + 2, zf := (f &&& 2) == 2, cf := (f &&& 1) == 1, log := m.log ++ [ex] }
    some ((m'.set 0 (E.any m.n &&& 0xFFFFFFFF)).next k)
  | .movCr2 d => some (({ m with n := m.n + 1 }.set d (E.any m.n)).next k)
  /- RCX quadwords from RDI, upwards (DF is clear); all of them in the GHCB page, or none -/
  | .repStos =>
    let d := m.reg 7
    let c := m.reg 1
    let m' := (m.set 7 (d + 8 * c)).set 1 0
    if d % 8 ≠ 0 ∨ 0x10000 < c.toNat then none
    else if 0x15000 ≤ d.toNat ∧ d.toNat + 8 * c.toNat ≤ 0x16000 then some ((m'.say (.fill d c (m.reg 0))).next k)
    else if d.toNat + 8 * c.toNat ≤ 0x15000 ∨ (0x16000 ≤ d.toNat ∧ d.toNat + 8 * c.toNat ≤ 0xFFFF0000) then
      some (A.next { m' with cell := fun x => if x % 8 = 0 ∧ d ≤ x ∧ x.toNat < d.toNat + 8 * c.toNat then m.reg 0 else m.cell x } k)
    else none
  | .lgdt a => some ((m.say (.lgdt (a.addr m))).next k)
  | .lidt a => some ((m.say (.lidt (a.addr m))).next k)
  | .ltr r => some ((m.say (.ltr (m.reg r &&& 0xFFFF))).next k)
  | .invlpg a => some ((m.say (.invlpg (a.addr m))).next k)
  | .outAl => deliver E m 29 (some 0x7B)
  | .cli => some (m.next k)
  -- until an event; then, if that returned, on
  | .hlt => some (m.next k)

/-- The instruction at an address of `rom/handlers.S`. -/
def fetch (ip : UInt64) : Option (I × Nat) :=
  if codeBase ≤ ip ∧ ip.toNat < Handlers.base + Handlers.idt64 then
    decodeA ip (codeNat.drop (ip.toNat - Handlers.base)) else none

/-- One instruction. -/
def stepA (E : Env) (m : A) : Option A := (fetch m.rip).bind fun (i, k) => execA E m k i

end Snpfw.Fwl.Asm
