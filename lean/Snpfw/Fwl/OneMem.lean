import Snpfw.Fwl.Machine

/-!
# The compiled program's machine, with one memory

`Fwl/Machine.lean`'s machine keeps the stack apart from the memory (`MX.stk`).  The CPU does not:
this is the same machine with one memory, the firmware's (`St.mem`).  A stack word is eight bytes
of it, little-endian (`rdW`, `wrW`); a push, a `call`, a store to `[rbp + disp]` write those bytes,
and a pop, a `ret`, a load from `[rbp + disp]` read them.  The stack's pages are private (`Priv`: a
read of a shared byte would see the host's), which `Proofs/OneMemory.lean` proves of every run.  A
primitive of `rom/handlers.S` (`callSym`) may leave its frame, the bytes of the stack below RSP,
anything; and a port instruction, which under SEV-SNP is a #VC that the handler serves, may leave
anything in the bytes the handler writes (`HandlerByte`).

It is the machine `Fwl/Whole.lean` runs the program on.  `Proofs/OneMemory.lean` proves that it
does what `Fwl/Machine.lean`'s does, for the ROM: the firmware's loads and stores never touch the
stack's pages (`TouchOK`), and the stack's words are the separate memory's.
-/

namespace Snpfw.Fwl

set_option linter.deprecated false
set_option autoImplicit false

/-- The machine's state: RIP a byte address, the registers by number, the firmware's state with
its memory, which holds the stack. -/
structure RX where
  rip : Nat
  reg : Nat → UInt64
  zf : Bool
  cf : Bool
  st : St

/-- The quadword at `a`: eight bytes, little-endian. -/
def rdW (mem : UInt64 → UInt8) (a : UInt64) : UInt64 :=
  UInt64.ofNat ((mem a).toNat + 2 ^ 8 * (mem (a + 1)).toNat + 2 ^ 16 * (mem (a + 2)).toNat +
    2 ^ 24 * (mem (a + 3)).toNat + 2 ^ 32 * (mem (a + 4)).toNat + 2 ^ 40 * (mem (a + 5)).toNat +
    2 ^ 48 * (mem (a + 6)).toNat + 2 ^ 56 * (mem (a + 7)).toNat)

/-- The memory with `v` at `a`, little-endian (as `Prim.store64`). -/
def wrW (mem : UInt64 → UInt8) (a v : UInt64) : UInt64 → UInt8 :=
  fun x => if (x - a).toNat < 8 then (v >>> (8 * (x - a))).toUInt8 else mem x

/-- The quadword at `a` is private memory. -/
def Priv (s : St) (a : UInt64) : Prop := ∀ i : Nat, i < 8 → s.shared (a + UInt64.ofNat i) = false

/-- The bytes the #VC handler of `rom/handlers.S` writes, which a port instruction under SEV-SNP runs: its stack
(0x70100-0x70fff, in the stack's first page) and the GHCB page (0x15000-0x15fff).  (`event_ok`, `Proofs/EventStep.lean`:
the handler leaves every other cell as it was.) -/
def HandlerByte (x : UInt64) : Prop :=
  (0x70100 ≤ x.toNat ∧ x.toNat < 0x71000) ∨ (0x15000 ≤ x.toNat ∧ x.toNat < 0x16000)

/-- What one machine instruction does: as `MExec`, but for the stack, which is in the memory, and for the port
instructions, after which the #VC handler's bytes may be anything. -/
inductive RExec (img : List Piece) (b next : Nat) : MInstr → RX → RX → Prop where
  | movabs {c r imm} : RExec img b next (.movabs r imm) c { c with rip := next, reg := updN c.reg r imm }
  | movRR {c d s} : RExec img b next (.movRR d s) c { c with rip := next, reg := updN c.reg d (c.reg s) }
  | movLoad {c r disp} : InStk (c.reg 5 + disp) → Priv c.st (c.reg 5 + disp) → RExec img b next (.movLoad r disp) c
      { c with rip := next, reg := updN c.reg r (rdW c.st.mem (c.reg 5 + disp)) }
  | movStore {c disp r} : InStk (c.reg 5 + disp) → RExec img b next (.movStore disp r) c
      { c with rip := next, st := { c.st with mem := wrW c.st.mem (c.reg 5 + disp) (c.reg r) } }
  | push {c r} : InStk (c.reg 4 - 8) → RExec img b next (.push r) c
      { c with rip := next, reg := updN c.reg 4 (c.reg 4 - 8),
               st := { c.st with mem := wrW c.st.mem (c.reg 4 - 8) (c.reg r) } }
  | pop {c r} : InStk (c.reg 4) → Priv c.st (c.reg 4) → RExec img b next (.pop r) c
      { c with rip := next, reg := updN (updN c.reg 4 (c.reg 4 + 8)) r (rdW c.st.mem (c.reg 4)) }
  | alu {c op zf cf} : RExec img b next (.alu op) c
      { c with rip := next, reg := updN c.reg 0 (aluVal op (c.reg 0) (c.reg 1)), zf := zf, cf := cf }
  | subRsp {c n zf cf} : RExec img b next (.subRsp n) c
      { c with rip := next, reg := updN c.reg 4 (c.reg 4 - n), zf := zf, cf := cf }
  | addRsp {c n zf cf} : RExec img b next (.addRsp n) c
      { c with rip := next, reg := updN c.reg 4 (c.reg 4 + n), zf := zf, cf := cf }
  | call {c t} : InStk (c.reg 4 - 8) → RExec img b next (.call t) c
      { c with rip := ripOf t, reg := updN c.reg 4 (c.reg 4 - 8),
               st := { c.st with mem := wrW c.st.mem (c.reg 4 - 8) (UInt64.ofNat next) } }
  /-- A primitive without a routine in the image (`vmgexit_msr`, `pvalidate`): as `IStep.callPrim`;
  the routine's frame, the stack's bytes below RSP, may be left anything. -/
  | callSym {c s} {p : PrimOp} {v s' reg' mem' zf cf} : p.sym = s → p.routine = none → Room 1 (c.reg 4) →
      p.run (argRegs.map fun r => c.reg r.num) c.st = .ok v s' →
      (∀ r : Reg, r.calleeSaved = true → reg' r.num = c.reg r.num) →
      (p.hasValue = true → reg' 0 = v) →
      (∀ x, ¬ (0x70000 ≤ x.toNat ∧ x.toNat < (c.reg 4).toNat) → mem' x = s'.mem x) →
      RExec img b next (.callSym s) c { rip := next, reg := reg', zf := zf, cf := cf, st := { s' with mem := mem' } }
  | cmpRC {c} : RExec img b next .cmpRC c
      { c with rip := next, zf := c.reg 0 == c.reg 1, cf := decide (c.reg 0 < c.reg 1) }
  /-- `set<cc> al`: the low byte of RAX. -/
  | setcc {c cc} : RExec img b next (.setcc cc) c
      { c with rip := next,
               reg := updN c.reg 0 ((c.reg 0 &&& 0xFFFFFFFFFFFFFF00) ||| (if cc.flags c.zf c.cf then 1 else 0)) }
  /-- `movzx eax, al` (a 32-bit write clears the upper half). -/
  | movzx {c} : RExec img b next .movzx c { c with rip := next, reg := updN c.reg 0 (c.reg 0 &&& 0xFF) }
  | xorEax1 {c zf cf} : RExec img b next .xorEax1 c
      { c with rip := next, reg := updN c.reg 0 ((c.reg 0 &&& 0xFFFFFFFF) ^^^ 1), zf := zf, cf := cf }
  | testEax {c} : RExec img b next .testEax c
      { c with rip := next, zf := (c.reg 0 &&& 0xFFFFFFFF) == 0, cf := false }
  | jcc {c cc t} : RExec img b next (.jcc cc t) c
      { c with rip := if cc.holds c.zf c.cf then ripOf t else next }
  | jmp {c t} : RExec img b next (.jmp t) c { c with rip := ripOf t }
  | cmpMem {c disp} : InStk (c.reg 5 + disp) → Priv c.st (c.reg 5 + disp) → RExec img b next (.cmpMem disp) c
      { c with rip := next, zf := c.reg 0 == rdW c.st.mem (c.reg 5 + disp),
               cf := decide (c.reg 0 < rdW c.st.mem (c.reg 5 + disp)) }
  | addMem1 {c disp zf cf} : InStk (c.reg 5 + disp) → Priv c.st (c.reg 5 + disp) → RExec img b next (.addMem1 disp) c
      { c with rip := next,
               st := { c.st with mem := wrW c.st.mem (c.reg 5 + disp) (rdW c.st.mem (c.reg 5 + disp) + 1) },
               zf := zf, cf := cf }
  | ret {c} : InStk (c.reg 4) → Priv c.st (c.reg 4) → RExec img b next .ret c
      { c with rip := (rdW c.st.mem (c.reg 4)).toNat, reg := updN c.reg 4 (c.reg 4 + 8) }
  | cmpImm {c n} : RExec img b next (.cmpImm n) c
      { c with rip := next, zf := c.reg 0 == n, cf := decide (c.reg 0 < n) }
  | leaRip {c t} : RExec img b next (.leaRip t) c { c with rip := next, reg := updN c.reg 1 (UInt64.ofInt t) }
  | movR32 {c d s} : RExec img b next (.movR32 d s) c
      { c with rip := next, reg := updN c.reg d (c.reg s &&& 0xFFFFFFFF) }
  | xorEaxEax {c} : RExec img b next .xorEaxEax c
      { c with rip := next, reg := updN c.reg 0 0, zf := true, cf := false }
  | cmpImm8 {c r imm} : RExec img b next (.cmpImm8 r imm) c
      { c with rip := next, zf := c.reg r == imm, cf := decide (c.reg r < imm) }
  /-- `out dx, al/ax/eax`: as `Machine.lean`'s `ioOut` (the assumption is there). -/
  | outP {c w mem'} : (∀ x, ¬ HandlerByte x → mem' x = c.st.mem x) → RExec img b next (.outP w) c
      { c with rip := next, st := { c.st with mem := mem', trace := c.st.trace ++
          [.ioOut (UInt64.ofNat w) (c.reg 2 &&& 0xFFFF) (c.reg 0 &&& portMask w)] } }
  /-- `in al/ax/eax, dx`: the host's answer in AL, AX (the rest of RAX kept) or EAX (the upper
  half cleared); as `Machine.lean`'s `ioIn`. -/
  | inP {c w mem'} : (∀ x, ¬ HandlerByte x → mem' x = c.st.mem x) → RExec img b next (.inP w) c
      { c with rip := next, reg := updN c.reg 0 (inVal w (c.reg 0) (c.st.host c.st.nexit)),
               st := { c.st with mem := mem', nexit := c.st.nexit + 1,
                                 trace := c.st.trace ++ [.ioIn (UInt64.ofNat w) (c.reg 2 &&& 0xFFFF)] } }
  /-- The loads and stores at `[rdi]`: as `Machine.lean`'s `load8` ... `store64`. -/
  | loadZx8 {c v s'} : Prim.load8 (c.reg 7) c.st = .ok v s' → RExec img b next .loadZx8 c
      { c with rip := next, reg := updN c.reg 0 v, st := s' }
  | loadRdi {c v s'} : Prim.load64 (c.reg 7) c.st = .ok v s' → RExec img b next .loadRdi c
      { c with rip := next, reg := updN c.reg 0 v, st := s' }
  | store8Rdi {c s'} : Prim.store8 (c.reg 7) (c.reg 6) c.st = .ok () s' → RExec img b next .store8Rdi c
      { c with rip := next, st := s' }
  | storeRdi {c s'} : Prim.store64 (c.reg 7) (c.reg 6) c.st = .ok () s' → RExec img b next .storeRdi c
      { c with rip := next, st := s' }
  | movR32Imm {c r imm} : RExec img b next (.movR32Imm r imm) c
      { c with rip := next, reg := updN c.reg r imm }
  /-- `mov al, imm8`: the low byte of RAX. -/
  | movAlImm {c imm} : RExec img b next (.movAlImm imm) c
      { c with rip := next, reg := updN c.reg 0 ((c.reg 0 &&& 0xFFFFFFFFFFFFFF00) ||| UInt64.ofNat (imm % 256)) }
  | shrImm {c r n zf cf} : RExec img b next (.shrImm r n) c
      { c with rip := next, reg := updN c.reg r (c.reg r >>> UInt64.ofNat (n % 64)), zf := zf, cf := cf }
  /-- `and eax, imm8` (a 32-bit operation: the upper half cleared). -/
  | andEaxImm8 {c imm zf cf} : RExec img b next (.andEaxImm8 imm) c
      { c with rip := next, reg := updN c.reg 0 ((c.reg 0 &&& imm) &&& 0xFFFFFFFF), zf := zf, cf := cf }
  | cmpAlImm {c imm} : RExec img b next (.cmpAlImm imm) c
      { c with rip := next, zf := (c.reg 0 &&& 0xFF) == UInt64.ofNat imm,
               cf := decide ((c.reg 0 &&& 0xFF) < UInt64.ofNat imm) }
  | jb {c t} : RExec img b next (.jb t) c { c with rip := if c.cf then ripOf t else next }
  /-- `add al, imm8`: the low byte of RAX, the rest kept. -/
  | addAlImm {c imm zf cf} : RExec img b next (.addAlImm imm) c
      { c with rip := next,
               reg := updN c.reg 0 ((c.reg 0 &&& 0xFFFFFFFFFFFFFF00) ||| ((c.reg 0 + UInt64.ofNat imm) &&& 0xFF)),
               zf := zf, cf := cf }
  /-- `cli`: interrupts are not modelled. -/
  | cli {c} : RExec img b next .cli c { c with rip := next }
  -- `hlt`: no rule; the machine stops there.
  /-- `jmp r64`. -/
  | jmpR {c r} : RExec img b next (.jmpR r) c { c with rip := (c.reg r).toNat }
  /-- `mov rax, [rcx + rax*8]`, from the image. -/
  | loadIdx {c w} : b ≤ (c.reg 1 + c.reg 0 * 8).toNat →
      rd64 (img.drop ((c.reg 1 + c.reg 0 * 8).toNat - b)) = some w →
      RExec img b next .loadIdx c { c with rip := next, reg := updN c.reg 0 (UInt64.ofNat w) }

/-- One step: decode the bytes at RIP and do it. -/
def RStep (img : List Piece) (b : Nat) (c c' : RX) : Prop :=
  ∃ mi len, b ≤ c.rip ∧ decode c.rip (img.drop (c.rip - b)) = some (mi, len) ∧
    RExec img b (c.rip + len) mi c c'

end Snpfw.Fwl
