import Snpfw.Fwl.EncodeOk

/-!
# The machine: the ROM's bytes, run at byte addresses

`X64.lean`'s model steps through compiler instructions by index.  Here is the machine that
runs bytes: RIP is a byte address, each step decodes the bytes at RIP (`Fwl/Decode.lean`, the
manual's opcode tables) and does what the manual says the decoded instruction does
(`MExec`), a `call` pushes the byte address after it and `ret` jumps to the address it pops,
and `mov rax, [rcx + rax*8]` reads the image's bytes.  The image is at byte `b`.

`simulate`: if every run of the model reaches `P` (with return addresses the instructions'
byte addresses, `byteMap`), every run of the machine, from a state that agrees, reaches a state
that agrees with one satisfying `P`.  So the theorems about the model hold of the bytes.

Here, as in the model, the stack is a memory of its own (`MX.stk`); for the ROM, `Proofs/OneMemory.lean`
proves that this machine does what the CPU's, with one memory (`Fwl/OneMem.lean`), does.  Assumed: the
image's bytes are at `b` and stay there (for the ROM, proved: `Proofs/RomKept.lean`), and a primitive without a routine in the image (`vmgexit_msr`, `pvalidate`:
`rom/handlers.S`, called by `validate_pages`) behaves as `MExec.callSym` says, which is
`Machine.lean`'s `Prim.vmgexitMsr` and `Prim.pvalidate` (proved of their bytes, on another machine:
`Proofs/PrimCalls.lean`; `Fwl/Whole.lean`'s CPU runs those bytes).  The other primitives, the hand-over
and the stop are the image's own routines (`Fwl/Prims.lean`, `Fwl/Stop.lean`,
`Proofs/RomMachine.lean`); the stop ends at a `hlt`, from which there is no step.
-/

namespace Snpfw.Fwl

set_option linter.deprecated false

/-- The machine's state: RIP a byte address, the registers by number (RAX 0 ... R15 15). -/
structure MX where
  rip : Nat
  reg : Nat → UInt64
  zf : Bool
  cf : Bool
  stk : UInt64 → UInt64
  st : St

def updN (f : Nat → UInt64) (r : Nat) (v : UInt64) : Nat → UInt64 := fun q => if q = r then v else f q

/-- The ALU instructions, as the manual says (the shift count is CL masked to 6 bits). -/
def aluVal : BinOp → UInt64 → UInt64 → UInt64
  | .add, a, c => a + c
  | .sub, a, c => a - c
  | .mul, a, c => a * c
  | .and, a, c => a &&& c
  | .or, a, c => a ||| c
  | .xor, a, c => a ^^^ c
  | .shl, a, c => a <<< (c % 64)
  | .shr, a, c => a >>> (c % 64)

def Jcc.holds : Jcc → Bool → Bool → Bool
  | .z, zf, _ => zf
  | .nz, zf, _ => !zf
  | .ae, _, cf => !cf

/-- The bits `out` of `w` bytes sends. -/
def portMask : Nat → UInt64
  | 1 => 0xFF
  | 2 => 0xFFFF
  | _ => 0xFFFFFFFF

/-- RAX after `in al/ax/eax, dx` with the answer `h`. -/
def inVal : Nat → UInt64 → UInt64 → UInt64
  | 1, old, h => (old &&& 0xFFFFFFFFFFFFFF00) ||| (h &&& 0xFF)
  | 2, old, h => (old &&& 0xFFFFFFFFFFFF0000) ||| (h &&& 0xFFFF)
  | _, _, h => h &&& 0xFFFFFFFF

/-- A branch target, as RIP: the address mod 2^64. -/
def ripOf (t : Int) : Nat := (t % 2 ^ 64).toNat

/-- What one machine instruction does; `next` is the address after it, `img` the image at
byte `b`.  Flags the manual leaves undefined, or the code never reads, may be anything. -/
inductive MExec (img : List Piece) (b next : Nat) : MInstr → MX → MX → Prop where
  | movabs {m r imm} : MExec img b next (.movabs r imm) m { m with rip := next, reg := updN m.reg r imm }
  | movRR {m d s} : MExec img b next (.movRR d s) m { m with rip := next, reg := updN m.reg d (m.reg s) }
  | movLoad {m r disp} : InStk (m.reg 5 + disp) → MExec img b next (.movLoad r disp) m
      { m with rip := next, reg := updN m.reg r (m.stk (m.reg 5 + disp)) }
  | movStore {m disp r} : InStk (m.reg 5 + disp) → MExec img b next (.movStore disp r) m
      { m with rip := next, stk := updS m.stk (m.reg 5 + disp) (m.reg r) }
  | push {m r} : InStk (m.reg 4 - 8) → MExec img b next (.push r) m
      { m with rip := next, reg := updN m.reg 4 (m.reg 4 - 8), stk := updS m.stk (m.reg 4 - 8) (m.reg r) }
  | pop {m r} : InStk (m.reg 4) → MExec img b next (.pop r) m
      { m with rip := next, reg := updN (updN m.reg 4 (m.reg 4 + 8)) r (m.stk (m.reg 4)) }
  | alu {m op zf cf} : MExec img b next (.alu op) m
      { m with rip := next, reg := updN m.reg 0 (aluVal op (m.reg 0) (m.reg 1)), zf := zf, cf := cf }
  | subRsp {m n zf cf} : MExec img b next (.subRsp n) m
      { m with rip := next, reg := updN m.reg 4 (m.reg 4 - n), zf := zf, cf := cf }
  | addRsp {m n zf cf} : MExec img b next (.addRsp n) m
      { m with rip := next, reg := updN m.reg 4 (m.reg 4 + n), zf := zf, cf := cf }
  | call {m t} : InStk (m.reg 4 - 8) → MExec img b next (.call t) m
      { m with rip := ripOf t, reg := updN m.reg 4 (m.reg 4 - 8),
               stk := updS m.stk (m.reg 4 - 8) (UInt64.ofNat next) }
  /-- A primitive without a routine in the image (`vmgexit_msr`, `pvalidate`): as
  `IStep.callPrim`. -/
  | callSym {m s} {p : PrimOp} {v s' reg' stk' zf cf} : p.sym = s → p.routine = none → Room 1 (m.reg 4) →
      p.run (argRegs.map fun r => m.reg r.num) m.st = .ok v s' →
      (∀ r : Reg, r.calleeSaved = true → reg' r.num = m.reg r.num) →
      (p.hasValue = true → reg' 0 = v) →
      (∀ a, (m.reg 4).toNat ≤ a.toNat → stk' a = m.stk a) →
      MExec img b next (.callSym s) m { rip := next, reg := reg', zf := zf, cf := cf, stk := stk', st := s' }
  | cmpRC {m} : MExec img b next .cmpRC m
      { m with rip := next, zf := m.reg 0 == m.reg 1, cf := decide (m.reg 0 < m.reg 1) }
  /-- `set<cc> al`: the low byte of RAX. -/
  | setcc {m cc} : MExec img b next (.setcc cc) m
      { m with rip := next,
               reg := updN m.reg 0 ((m.reg 0 &&& 0xFFFFFFFFFFFFFF00) ||| (if cc.flags m.zf m.cf then 1 else 0)) }
  /-- `movzx eax, al` (a 32-bit write clears the upper half). -/
  | movzx {m} : MExec img b next .movzx m { m with rip := next, reg := updN m.reg 0 (m.reg 0 &&& 0xFF) }
  | xorEax1 {m zf cf} : MExec img b next .xorEax1 m
      { m with rip := next, reg := updN m.reg 0 ((m.reg 0 &&& 0xFFFFFFFF) ^^^ 1), zf := zf, cf := cf }
  | testEax {m} : MExec img b next .testEax m
      { m with rip := next, zf := (m.reg 0 &&& 0xFFFFFFFF) == 0, cf := false }
  | jcc {m cc t} : MExec img b next (.jcc cc t) m
      { m with rip := if cc.holds m.zf m.cf then ripOf t else next }
  | jmp {m t} : MExec img b next (.jmp t) m { m with rip := ripOf t }
  | cmpMem {m disp} : InStk (m.reg 5 + disp) → MExec img b next (.cmpMem disp) m
      { m with rip := next, zf := m.reg 0 == m.stk (m.reg 5 + disp),
               cf := decide (m.reg 0 < m.stk (m.reg 5 + disp)) }
  | addMem1 {m disp zf cf} : InStk (m.reg 5 + disp) → MExec img b next (.addMem1 disp) m
      { m with rip := next, stk := updS m.stk (m.reg 5 + disp) (m.stk (m.reg 5 + disp) + 1),
               zf := zf, cf := cf }
  | ret {m} : InStk (m.reg 4) → MExec img b next .ret m
      { m with rip := (m.stk (m.reg 4)).toNat, reg := updN m.reg 4 (m.reg 4 + 8) }
  | cmpImm {m n} : MExec img b next (.cmpImm n) m
      { m with rip := next, zf := m.reg 0 == n, cf := decide (m.reg 0 < n) }
  | leaRip {m t} : MExec img b next (.leaRip t) m { m with rip := next, reg := updN m.reg 1 (UInt64.ofInt t) }
  | movR32 {m d s} : MExec img b next (.movR32 d s) m
      { m with rip := next, reg := updN m.reg d (m.reg s &&& 0xFFFFFFFF) }
  | xorEaxEax {m} : MExec img b next .xorEaxEax m
      { m with rip := next, reg := updN m.reg 0 0, zf := true, cf := false }
  | cmpImm8 {m r imm} : MExec img b next (.cmpImm8 r imm) m
      { m with rip := next, zf := m.reg r == imm, cf := decide (m.reg r < imm) }
  /-- `out dx, al/ax/eax`: as `Machine.lean`'s `ioOut` (the assumption is there). -/
  | outP {m w} : MExec img b next (.outP w) m
      { m with rip := next, st := { m.st with trace := m.st.trace ++
          [.ioOut (UInt64.ofNat w) (m.reg 2 &&& 0xFFFF) (m.reg 0 &&& portMask w)] } }
  /-- `in al/ax/eax, dx`: the host's answer in AL, AX (the rest of RAX kept) or EAX (the upper
  half cleared); as `Machine.lean`'s `ioIn`. -/
  | inP {m w} : MExec img b next (.inP w) m
      { m with rip := next, reg := updN m.reg 0 (inVal w (m.reg 0) (m.st.host m.st.nexit)),
               st := { m.st with nexit := m.st.nexit + 1,
                                 trace := m.st.trace ++ [.ioIn (UInt64.ofNat w) (m.reg 2 &&& 0xFFFF)] } }
  /-- The loads and stores at `[rdi]`: as `Machine.lean`'s `load8` ... `store64`. -/
  | loadZx8 {m v s'} : Prim.load8 (m.reg 7) m.st = .ok v s' → MExec img b next .loadZx8 m
      { m with rip := next, reg := updN m.reg 0 v, st := s' }
  | loadRdi {m v s'} : Prim.load64 (m.reg 7) m.st = .ok v s' → MExec img b next .loadRdi m
      { m with rip := next, reg := updN m.reg 0 v, st := s' }
  | store8Rdi {m s'} : Prim.store8 (m.reg 7) (m.reg 6) m.st = .ok () s' → MExec img b next .store8Rdi m
      { m with rip := next, st := s' }
  | storeRdi {m s'} : Prim.store64 (m.reg 7) (m.reg 6) m.st = .ok () s' → MExec img b next .storeRdi m
      { m with rip := next, st := s' }
  | movR32Imm {m r imm} : MExec img b next (.movR32Imm r imm) m
      { m with rip := next, reg := updN m.reg r imm }
  /-- `mov al, imm8`: the low byte of RAX. -/
  | movAlImm {m imm} : MExec img b next (.movAlImm imm) m
      { m with rip := next, reg := updN m.reg 0 ((m.reg 0 &&& 0xFFFFFFFFFFFFFF00) ||| UInt64.ofNat (imm % 256)) }
  | shrImm {m r n zf cf} : MExec img b next (.shrImm r n) m
      { m with rip := next, reg := updN m.reg r (m.reg r >>> UInt64.ofNat (n % 64)), zf := zf, cf := cf }
  /-- `and eax, imm8` (a 32-bit operation: the upper half cleared). -/
  | andEaxImm8 {m imm zf cf} : MExec img b next (.andEaxImm8 imm) m
      { m with rip := next, reg := updN m.reg 0 ((m.reg 0 &&& imm) &&& 0xFFFFFFFF), zf := zf, cf := cf }
  | cmpAlImm {m imm} : MExec img b next (.cmpAlImm imm) m
      { m with rip := next, zf := (m.reg 0 &&& 0xFF) == UInt64.ofNat imm,
               cf := decide ((m.reg 0 &&& 0xFF) < UInt64.ofNat imm) }
  | jb {m t} : MExec img b next (.jb t) m { m with rip := if m.cf then ripOf t else next }
  /-- `add al, imm8`: the low byte of RAX, the rest kept. -/
  | addAlImm {m imm zf cf} : MExec img b next (.addAlImm imm) m
      { m with rip := next,
               reg := updN m.reg 0 ((m.reg 0 &&& 0xFFFFFFFFFFFFFF00) ||| ((m.reg 0 + UInt64.ofNat imm) &&& 0xFF)),
               zf := zf, cf := cf }
  /-- `cli`: interrupts are not modelled. -/
  | cli {m} : MExec img b next .cli m { m with rip := next }
  -- `hlt`: no rule; the machine stops there.
  /-- `jmp r64`. -/
  | jmpR {m r} : MExec img b next (.jmpR r) m { m with rip := (m.reg r).toNat }
  /-- `mov rax, [rcx + rax*8]`, from the image. -/
  | loadIdx {m w} : b ≤ (m.reg 1 + m.reg 0 * 8).toNat →
      rd64 (img.drop ((m.reg 1 + m.reg 0 * 8).toNat - b)) = some w →
      MExec img b next .loadIdx m { m with rip := next, reg := updN m.reg 0 (UInt64.ofNat w) }

/-- One step: decode the bytes at RIP and do it. -/
def MStep (img : List Piece) (b : Nat) (m m' : MX) : Prop :=
  ∃ mi len, b ≤ m.rip ∧ decode m.rip (img.drop (m.rip - b)) = some (mi, len) ∧
    MExec img b (m.rip + len) mi m m'

/-- Every run of the machine from `m` reaches `P`. -/
inductive MReaches (img : List Piece) (b : Nat) (P : MX → Prop) : MX → Prop where
  | done {m} : P m → MReaches img b P m
  | step {m} : (∃ m', MStep img b m m') → (∀ m', MStep img b m m' → MReaches img b P m') →
      MReaches img b P m

theorem MReaches.trans {img : List Piece} {b : Nat} {P Q : MX → Prop} {m : MX}
    (h : MReaches img b P m) (hq : ∀ m', P m' → MReaches img b Q m') : MReaches img b Q m := by
  induction h with
  | done hp => exact hq _ hp
  | step he _ ih => exact .step he ih

theorem MReaches.mono {img : List Piece} {b : Nat} {P Q : MX → Prop} {m : MX}
    (h : MReaches img b P m) (hpq : ∀ m', P m' → Q m') : MReaches img b Q m :=
  h.trans fun m' hp => .done (hpq m' hp)

/-- One instruction, decoded at RIP, then `P` from wherever it leads. -/
theorem MReaches.one {img : List Piece} {b : Nat} {P : MX → Prop} {m : MX} {mi : MInstr} {len : Nat}
    (hb : b ≤ m.rip) (hd : decode m.rip (img.drop (m.rip - b)) = some (mi, len))
    (hex : ∃ m', MExec img b (m.rip + len) mi m m')
    (h : ∀ m', MExec img b (m.rip + len) mi m m' → MReaches img b P m') : MReaches img b P m := by
  obtain ⟨m', hm'⟩ := hex
  refine .step ⟨m', mi, len, hb, hd, hm'⟩ fun m'' ⟨mi', len', _, hd', hx⟩ => ?_
  rw [hd] at hd'; cases hd'
  exact h m'' hx

/-! ## Code addresses as byte addresses -/

theorem Instr.size_pos (i : Instr) : 0 < i.size := by
  cases i <;> unfold Instr.size <;> (repeat' split) <;> omega

theorem codeAt_succ (code : List Instr) (k : Nat) (hk : k < code.length) :
    codeAt code (k + 1) = codeAt code k + code[k].size := by
  rw [codeAt_eq code _ hk, codeAt_eq code _ (by omega), List.take_succ_eq_append_getElem hk]
  simp only [sizes, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]; omega

theorem codeAt_lt (code : List Instr) (t t' : Nat) (h : t < t') (h' : t' ≤ code.length) :
    codeAt code t < codeAt code t' := by
  induction t' with
  | zero => omega
  | succ t' ih =>
    rw [codeAt_succ code t' (by omega)]
    have := Instr.size_pos code[t']
    rcases (by omega : t = t' ∨ t < t') with e | e
    · subst e; omega
    · have := ih e (by omega); omega

/-- Instruction `t`'s byte address; past the code, the addresses outside it (`bdec`). -/
def bpos (code : List Instr) (b t : Nat) : Nat :=
  if t ≤ code.length then b + codeAt code t else t - code.length - 1

/-- The instruction at a byte address, or one past the code for addresses outside it. -/
def bdec (code : List Instr) (b : Nat) (v : UInt64) : Nat :=
  match (List.range (code.length + 1)).find? (fun t => b + codeAt code t == v.toNat) with
  | some t => t
  | none => code.length + 1 + v.toNat

/-- Return addresses as the instructions' byte addresses in the image at `b`. -/
def byteMap (code : List Instr) (b : Nat) : AddrMap := ⟨fun t => UInt64.ofNat (bpos code b t), bdec code b⟩

theorem bpos_bdec (code : List Instr) (b : Nat) (v : UInt64) : bpos code b (bdec code b v) = v.toNat := by
  unfold bdec
  split
  · rename_i t ht
    have hm := List.mem_of_find?_eq_some ht
    have hp := List.find?_some ht
    simp only [List.mem_range, beq_iff_eq] at hm hp
    simp only [bpos, if_pos (by omega : t ≤ code.length)]; exact hp
  · simp only [bpos]; rw [if_neg (by omega)]; omega

theorem byteMap_ok (code : List Instr) (b : Nat) (hb : b + sizes code < 2 ^ 64) :
    @AddrMap.Ok (byteMap code b) code.length := by
  intro t ht
  show bdec code b (UInt64.ofNat (bpos code b t)) = t
  have hc := codeAt_le code t
  have e : (UInt64.ofNat (bpos code b t)).toNat = b + codeAt code t := by
    rw [bpos, if_pos ht, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  unfold bdec
  rw [e]
  split
  · rename_i t' ht'
    have hm := List.mem_of_find?_eq_some ht'
    have hp := List.find?_some ht'
    simp only [List.mem_range, beq_iff_eq] at hm hp
    rcases Nat.lt_trichotomy t' t with h | h | h
    · have := codeAt_lt code t' t h ht; omega
    · exact h
    · have := codeAt_lt code t t' h (by omega); omega
  · rename_i hn
    have := List.find?_eq_none.mp hn t (by simp only [List.mem_range]; omega)
    simp at this

/-! ## The state agrees -/

/-- The machine state `m` is the model state `x`, at byte addresses. -/
structure Rel (code : List Instr) (b : Nat) (x : X) (m : MX) : Prop where
  rip : m.rip = bpos code b x.pc
  reg : ∀ r : Reg, m.reg r.num = x.reg r
  zf : m.zf = x.zf
  cf : m.cf = x.cf
  stk : m.stk = x.stk
  st : m.st = x.st

theorem Reg.num_inj {r q : Reg} (h : r.num = q.num) : r = q := by
  cases r <;> cases q <;> first | rfl | (simp [Reg.num] at h)

theorem updN_agree {f : Nat → UInt64} {g : Reg → UInt64} (hfg : ∀ q : Reg, f q.num = g q) (r : Reg)
    {v w : UInt64} (hv : v = w) : ∀ q : Reg, updN f r.num v q.num = upd g r w q := by
  intro q
  unfold updN upd
  by_cases h : q = r
  · subst h; simp [hv]
  · rw [if_neg (fun e => h (Reg.num_inj e)), if_neg h]; exact hfg q

theorem aluVal_eval (op : BinOp) (a c : UInt64) : aluVal op a c = op.eval a c := by
  cases op <;> simp only [aluVal, BinOp.eval] <;> apply UInt64.eq_of_toBitVec_eq <;> simp

theorem setcc_movzx (a : UInt64) (bit : Bool) :
    ((a &&& 0xFFFFFFFFFFFFFF00) ||| (if bit then 1 else 0)) &&& 0xFF = if bit then 1 else 0 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  cases bit <;> simp

/-- Instruction `i`, at index `k`, branches or calls only to instructions up to `n`. -/
def tgtOk (n k : Nat) : Instr → Bool
  | .jz off | .jnz off | .jae off | .jmp off => decide (jumpTo k off ≤ n)
  | .callProc t => decide (t ≤ n)
  | _ => true

def targetsGo (n : Nat) : List Instr → Nat → Bool
  | [], _ => true
  | i :: r, k => tgtOk n k i && targetsGo n r (k + 1)

/-- Every branch and call targets an instruction of the code (or its end). -/
def targetsOk (code : List Instr) : Bool := targetsGo code.length code 0

theorem targetsGo_at (n : Nat) : ∀ (l : List Instr) (k : Nat), targetsGo n l k = true →
    ∀ j (hj : j < l.length), tgtOk n (k + j) l[j] = true
  | [], _, _, j, hj => by simp at hj
  | i :: r, k, h, j, hj => by
    simp only [targetsGo, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := targetsGo_at n r (k + 1) h.2 j (by simp at hj; omega)
      rw [show k + (j + 1) = k + 1 + j by omega]; simpa using this

theorem decodeL_cons {here : Nat} {l : List Piece} {n : Nat} {p : MInstr × Nat} {ps : List (MInstr × Nat)}
    (h : decodeL here l (n + 1) = some (p :: ps)) :
    decode here l = some p ∧ decodeL (here + p.2) (l.drop p.2) n = some ps := by
  simp only [decodeL] at h
  cases hd : decode here l with
  | none => rw [hd] at h; cases h
  | some q =>
    rw [hd] at h
    cases hl : decodeL (here + q.2) (l.drop q.2) n with
    | none => simp [hl] at h
    | some qs =>
      simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        List.cons.injEq] at h
      obtain ⟨e1, e2⟩ := h
      subst e1 e2; exact ⟨rfl, hl⟩

theorem image_decodeL (code : List Instr) (h : encOk code = true) (b k : Nat) (hk : k < code.length) :
    decodeL (b + codeAt code k) ((image code).drop (codeAt code k))
      (code[k].mach k (fun t => b + codeAt code t) (fun nm => b + tabAt code nm)).length =
      some ((code[k].mach k (fun t => b + codeAt code t) (fun nm => b + tabAt code nm)).zip code[k].lens) := by
  obtain ⟨rest, e⟩ := image_at code k hk
  rw [e, ← enc_shift k (codeAt code k) b]
  exact enc_decodeL _ _ _ _ _ rest ((fits_shift _ _ _ _ _ _).2 (fits_of_encOk code h k hk))

theorem decodeL_one {here : Nat} {l : List Piece} {mi : MInstr} {len : Nat}
    (h : decodeL here l 1 = some [(mi, len)]) : decode here l = some (mi, len) := (decodeL_cons h).1

theorem addr_toNat (N : Nat) (a : UInt64) (h : N + 8 * a.toNat < 2 ^ 64) :
    (UInt64.ofInt (N : Int) + a * 8).toNat = N + 8 * a.toNat := by
  simp only [UInt64.ofInt, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat']
  have : (8 : UInt64).toNat = 8 := rfl
  rw [this]; omega

theorem ripOf_nat (N : Nat) (h : N < 2 ^ 64) : ripOf (N : Int) = N := by unfold ripOf; omega

theorem rd64_length {l : List Piece} {w : Nat} (h : rd64 l = some w) : 8 ≤ l.length := by
  simp only [rd64] at h
  cases h1 : rd32 l with
  | none => simp [h1] at h
  | some lo =>
    cases h2 : rd32 (l.drop 4) with
    | none => simp [h1, h2] at h
    | some hi =>
      have r32 : ∀ l' : List Piece, ∀ v, rd32 l' = some v → 4 ≤ l'.length := by
        intro l' v hv
        match l', hv with
        | .byte _ :: .byte _ :: .byte _ :: .byte _ :: _, _ => simp
      have := r32 _ _ h2; simp at this; omega

theorem sizes_le_image (code : List Instr) : sizes code ≤ (image code).length := by
  simp [image, encFrom_length]

theorem PrimOp.sym_inj {p q : PrimOp} (h : p.sym = q.sym) : p = q := by
  cases p <;> cases q <;> first | rfl | (simp [PrimOp.sym, PrimOp.asm] at h)

theorem updN_agree2 {f : Nat → UInt64} {g : Reg → UInt64} (hfg : ∀ q : Reg, f q.num = g q) (r : Reg)
    {u v w : UInt64} (hv : v = w) : ∀ q : Reg, updN (updN f r.num u) r.num v q.num = upd g r w q := by
  intro q
  unfold updN upd
  by_cases h : q = r
  · subst h; simp [hv]
  · rw [if_neg (fun e => h (Reg.num_inj e)), if_neg (fun e => h (Reg.num_inj e)), if_neg h]; exact hfg q

end Snpfw.Fwl
