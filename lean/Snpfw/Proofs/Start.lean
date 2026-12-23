import Snpfw.Fwl.Start
import Snpfw.Fwl.Footer
import Snpfw.Fwl.Inject
import Snpfw.Proofs.Snp32

/-!
# The start, and what stops

`start_ok`: from the CPU's reset state (`Reset`), `rom/start.S`'s bytes get to `fw_reset32` in protected mode
(`Prot`), ESP at 0x9000, nothing on the way faulting or writing to memory.  `start_idt`, `gates64`: where no event can be
delivered.  `deliver_dead`, `Dead.runs`: an event in the 32-bit code, anywhere but at `fw_reset32`'s RDMSR, stops the CPU,
for ever, whatever other events come.  `Proofs/Gp32.lean` has the event at the RDMSR, and joins this to
`Fwl/M32.lean`'s machine.
-/

namespace Snpfw.Proofs.Start
open Snpfw Snpfw.Fwl Snpfw.Fwl.Start Snpfw.Gen

set_option linter.deprecated false

/-- `a = b` by the kernel's reduction alone (no axiom: a false one is a type error there). -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, a, _) := t.consumeMData.eq? | Lean.throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

/-- The state out of reset, with registers, data segments and memory anything. -/
def s0 (c : UInt32) (reg : Nat → UInt32) (seg : Nat → Seg) (mem : Nat → UInt8) : S :=
  { eip := 0xFFF0, reg, eflags := 2, cr0 := c, cs := ⟨0xF000, 0xFFFF0000, 0xFFFF, 0x9B, false⟩,
    seg, gdtr := ⟨0, 0xFFFF⟩, idtr := ⟨0, 0xFFFF⟩, mem }


theorem run_fl (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map S.eflags =
    some (arith 2 (o ((run o 5 (s0 c reg seg mem)).getD (s0 c reg seg mem))) false) := by rcases hc with rfl | rfl <;> kernel_rfl

theorem read_write (m : Nat → UInt8) (a : Nat) (v : UInt32) : read32 (write32 m a v) a = v := by
  simp only [read32, write32]
  simp only [Nat.le_refl, true_and, Nat.le_add_right, Nat.add_lt_add_iff_left, Nat.sub_self, Nat.add_sub_cancel_left,
    Nat.lt_add_right_iff_pos, Nat.reduceLT, ↓reduceIte, Nat.mul_zero, Nat.reduceMul]
  rw [← UInt32.toNat_inj]
  have h := v.toNat_lt
  simp only [UInt32.toNat_ofNat', UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow, Nat.reduceMod, Nat.div_one] at h ⊢
  omega

theorem read_write_ne (m : Nat → UInt8) (a b : Nat) (v : UInt32) (h : b + 4 ≤ a ∨ a + 4 ≤ b) :
    read32 (write32 m a v) b = read32 m b := by
  simp only [read32, write32]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ## Flags -/

theorem and_or (a b c : UInt32) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or]
  ext i hi; simp [Bool.and_or_distrib_right]

theorem arith_zf (e o : UInt32) (z : Bool) : arith e o z &&& 0x40 = if z then 0x40 else 0 := by
  unfold arith
  rw [and_or, and_or, UInt32.and_assoc, UInt32.and_assoc, show (~~~0x8D5 : UInt32) &&& 0x40 = 0 from by decide,
    show (0x895 : UInt32) &&& 0x40 = 0 from by decide]
  cases z <;> simp

theorem arith_keep (e o : UInt32) (z : Bool) : arith e o z &&& 0x24600 = e &&& 0x24600 := by
  unfold arith
  rw [and_or, and_or, UInt32.and_assoc, UInt32.and_assoc, show (~~~0x8D5 : UInt32) &&& 0x24600 = 0x24600 from by decide,
    show (0x895 : UInt32) &&& 0x24600 = 0 from by decide]
  cases z <;> simp

theorem sub_mask {e m k : UInt32} (h : e &&& m = 0) (hk : m &&& k = k) : e &&& k = 0 := by
  rw [← hk, ← UInt32.and_assoc, h]; simp

/-! ## From the reset vector -/

theorem reset_eq {s : S} (h : Reset s) : s = s0 s.cr0 s.reg s.seg s.mem := by
  obtain ⟨eip, reg, fl, cr0, cs, seg, g, i, mem⟩ := s
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := h
  simp only at h1 h2 h4 h5 h6
  subst h1 h2 h4 h5 h6; rfl

theorem run_e1 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map S.eip = some 0xFFFFF288 := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_e2 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map S.cs = some flatCode := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_e3 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map S.gdtr = some ⟨0xFFFFF058, 31⟩ := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_e4 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map S.idtr = some ⟨0xFFFFF080, 111⟩ := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_e5 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map S.mem = some mem := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_e6 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map (fun s => (s.cr0 &&& 1).toNat) = some 1 := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_e7 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map (fun s => s.reg 4) = some 0x9000 := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_g0 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map (fun s => s.seg 0) = some flatData := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_g2 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map (fun s => s.seg 2) = some flatData := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_g3 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map (fun s => s.seg 3) = some flatData := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_g4 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map (fun s => s.seg 4) = some flatData := by rcases hc with rfl | rfl <;> kernel_rfl
theorem run_g5 (o : S → UInt32) {c : UInt32} (hc : c = 0x10 ∨ c = 0x60000010) (reg seg mem) : (run o 17 (s0 c reg seg mem)).map (fun s => s.seg 5) = some flatData := by rcases hc with rfl | rfl <;> kernel_rfl

theorem entry_at : reset32Entry = 0xFFFFF288 := by decide +kernel
theorem gdt_at : Start.base + Start.gdt = 0xFFFFF058 := by decide +kernel
theorem idt_at : Start.base + Start.idt = 0xFFFFF080 := by decide +kernel

/-- **The start.**  From the CPU's reset state, whatever the registers, the data segments and the memory:
17 instructions, none of which faults, and the CPU is at `fw_reset32` in protected mode as `Prot` says, with the
stack at 0x9000, nothing written to memory. -/
theorem start_ok (o : S → UInt32) {s : S} (h : Reset s) :
    ∃ s', run o 17 s = some s' ∧ s'.eip = reset32Entry ∧ Prot s' ∧ s'.reg 4 = 0x9000 ∧ s'.mem = s.mem := by
  rw [reset_eq h]
  have hc := h.cr0
  generalize s.cr0 = c at hc ⊢; generalize s.reg = reg; generalize s.seg = seg; generalize s.mem = mem
  have e1 := run_e1 o hc reg seg mem
  have e2 := run_e2 o hc reg seg mem
  have e3 := run_e3 o hc reg seg mem
  have e4 := run_e4 o hc reg seg mem
  have e5 := run_e5 o hc reg seg mem
  have e6 := run_e6 o hc reg seg mem
  have e7 := run_e7 o hc reg seg mem
  have g0 := run_g0 o hc reg seg mem
  have g2 := run_g2 o hc reg seg mem
  have g3 := run_g3 o hc reg seg mem
  have g4 := run_g4 o hc reg seg mem
  have g5 := run_g5 o hc reg seg mem
  have e8 := run_fl o hc reg seg mem
  generalize run o 17 (s0 c reg seg mem) = r at *
  cases r with
  | none => cases e1
  | some s' =>
    simp only [Option.map_some, Option.some.injEq] at e1 e2 e3 e4 e5 e6 e7 e8 g0 g2 g3 g4 g5
    refine ⟨s', rfl, by rw [entry_at]; exact e1, ⟨UInt32.toNat_inj.mp e6, e2, ?_, by rw [gdt_at]; exact e3,
      by rw [idt_at]; exact e4, ?_⟩, e7, e5⟩
    · rintro r (rfl | rfl | rfl | rfl | rfl) <;> assumption
    · rw [e8, arith_keep]; decide

/-- Until the start has loaded the IDT (its 16th instruction) IDTR is as it was out of reset: base 0.  So the
entry of any vector (8 bytes in protected mode, 4 in real mode) is in page 0, which the launch
does not validate (`page0_not_launched`), and no event can be delivered. -/
theorem start_idt (o : S → UInt32) {s : S} (h : Reset s) {k : Nat} (hk : k < 16) :
    ∃ s', run o k s = some s' ∧ s'.idtr = ⟨0, 0xFFFF⟩ ∧ ∀ v, v < 256 → s'.idtr.base + 8 * v + 7 < 0x1000 := by
  have key : (run o k s).map S.idtr = some ⟨0, 0xFFFF⟩ := by
    rw [reset_eq h]
    have hc := h.cr0
    generalize s.cr0 = c at hc ⊢; generalize s.reg = reg; generalize s.seg = seg; generalize s.mem = mem
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
        k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hc with rfl | rfl <;>
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      kernel_rfl
  cases hr : run o k s with
  | none => rw [hr] at key; cases key
  | some s' =>
    rw [hr] at key
    simp only [Option.map_some, Option.some.injEq] at key
    exact ⟨s', rfl, key, fun v hv => by rw [key]; show 0 + 8 * v + 7 < _; omega⟩

/-- Page 0 is not in the pages the launch validates. -/
theorem page0_not_launched : ∀ d ∈ snpPages, 0x1000 ≤ d.1 := by decide

/-- The descriptor `fw_reset32`'s far jump loads into CS: a flat 64-bit code segment for CPL 0. -/
theorem desc64 : desc ⟨Start.base + Start.gdt, 31⟩ 0x10 = some (⟨0x10, 0, 0xFFFFFFFF, 0x9B, false⟩, true) := by
  decide +kernel

/-- From CR0.PG until that jump the CPU is in long mode, where a gate has 16 bytes: in this IDT those are
vectors 0-6, and none is present. -/
theorem gates64 : ∀ v, 16 * v + 15 ≤ 111 → Start.code[Start.idt + 16 * v + 5]? = some 0 := by
  intro v hv
  have : ∀ v < 7, Start.code[Start.idt + 16 * v + 5]? = some 0 := by decide +kernel
  exact this v (by omega)

/-! ## The #GP handler -/

/-- `fw_reset32`'s RDMSR of SEV_STATUS. -/
def gpAt : Nat := reset32Entry + 5

theorem step_at {o : S → UInt32} {s : S} {a k : Nat} {i : I} (hc : s.cs = flatCode) (he : s.eip = a)
    (hd : decode true (romFrom a) = some (i, k)) (ha : a ≤ 0xFFFFFFFF) : step o s = exec (o s) (a + k) i s := by
  unfold step
  rw [hc, he, if_pos (show a ≤ flatCode.limit from ha)]
  simp only [flatCode, Nat.zero_add, hd, Option.bind_some]

theorem d0 : decode true (romFrom 0xFFFFF03A) = some (.cmpSp 4 0xFFFFF28D, 8) := by decide +kernel
theorem d1 : decode true (romFrom 0xFFFFF042) = some (.jne 12, 2) := by decide +kernel
theorem d2 : decode true (romFrom 0xFFFFF044) = some (.addSp 4, 3) := by decide +kernel
theorem d3 : decode true (romFrom 0xFFFFF047) = some (.zero 0, 2) := by decide +kernel
theorem d4 : decode true (romFrom 0xFFFFF049) = some (.zero 2, 2) := by decide +kernel
theorem d5 : decode true (romFrom 0xFFFFF04B) = some (.addM 2, 4) := by decide +kernel
theorem d6 : decode true (romFrom 0xFFFFF04F) = some (.iret, 1) := by decide +kernel
theorem d7 : decode true (romFrom 0xFFFFF050) = some (.hlt, 1) := by decide +kernel
theorem d8 : decode true (romFrom 0xFFFFF051) = some (.jmp (-3), 2) := by decide +kernel

theorem gate13 : gate ⟨Start.base + Start.idt, 111⟩ 13 = some (8, 0xFFFFF03A) := by decide +kernel

theorem gate_other {v : Nat} (h : v ≠ 13) : gate ⟨Start.base + Start.idt, 111⟩ v = none := by
  by_cases hv : v < 13
  · have : ∀ v < 13, gate ⟨Start.base + Start.idt, 111⟩ v = none := by decide +kernel
    exact this v hv
  · unfold gate; rw [if_pos (show 111 < 8 * v + 7 by omega)]

theorem seg8 : codeSeg ⟨Start.base + Start.gdt, 31⟩ 8 = some flatCode := by decide +kernel

theorem cs_low (hi : UInt32) : ((hi <<< 16) ||| 8).toNat % 65536 = 8 := by
  rw [UInt32.toNat_or, show (65536 : Nat) = 2 ^ 16 from rfl, Nat.or_mod_two_pow]
  have : (hi <<< 16).toNat % 2 ^ 16 = 0 := by
    rw [UInt32.toNat_shiftLeft, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftLeft_eq]; omega
  rw [this]; rfl

theorem sub_toNat {a : UInt32} {k : Nat} (hk : k < 2 ^ 32) (h : k ≤ a.toNat) : (a - UInt32.ofNat k).toNat = a.toNat - k := by
  rw [UInt32.toNat_sub_of_le]
  · rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk]
  · rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk]; exact h

/-- What a delivery does, from protected mode: only #GP has a gate, and its frame goes below ESP. -/
theorem deliver_eq {s s1 : S} {e : Event} (hp : Prot s) (h : deliver e s = some s1) :
    e.v = 13 ∧ 0x1010 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat ≤ 0xFFFF0000 ∧
    s1 = (let f := push (push (push s (if e.rf then s.eflags ||| 0x10000 else s.eflags)) ((e.csHi <<< 16) ||| 8)) (UInt32.ofNat s.eip)
          let f := match e.err with | some c => push f c | none => f
          { f with eip := 0xFFFFF03A, cs := flatCode, eflags := s.eflags &&& ~~~0x34300 }) := by
  unfold deliver at h
  split at h
  · rename_i hc
    have hv : e.v = 13 := by
      by_cases hv : e.v = 13
      · exact hv
      · rw [hp.idtr, gate_other hv] at h; cases h
    rw [hp.idtr, hv, gate13, Option.bind_some] at h
    simp only [hp.gdtr, seg8, Option.bind_some] at h
    rw [if_pos (show 0xFFFFF03A ≤ flatCode.limit by decide), Option.some.injEq] at h
    refine ⟨hv, hc.2.2.2.1, hc.2.2.2.2, ?_⟩
    rw [← h, hp.cs]; rfl
  · cases h

/-- After it: protected mode still, at the handler, the registers but ESP as they were; and at ESP + 4 the EIP of
the interrupted code, or, without an error code, its CS. -/
theorem deliver_at {s s1 : S} {e : Event} (hp : Prot s) (h : deliver e s = some s1) :
    Prot s1 ∧ s1.eip = 0xFFFFF03A ∧ 0x1000 ≤ (s1.reg 4).toNat ∧ (s1.reg 4).toNat + 8 ≤ 0xFFFF0000 ∧
    read32 s1.mem ((s1.reg 4).toNat + 4) =
      (if e.err.isSome then UInt32.ofNat s.eip else (e.csHi <<< 16) ||| 8) := by
  obtain ⟨_, lo, hi, rfl⟩ := deliver_eq hp h
  have h4 : (s.reg 4 - 4).toNat = (s.reg 4).toNat - 4 := sub_toNat (k := 4) (by decide) (by omega)
  have h8 : (s.reg 4 - 4 - 4).toNat = (s.reg 4).toNat - 8 := by
    rw [show (s.reg 4 - 4 - 4) = (s.reg 4 - 4) - UInt32.ofNat 4 from rfl, sub_toNat (by decide) (by omega)]; omega
  have h12 : (s.reg 4 - 4 - 4 - 4).toNat = (s.reg 4).toNat - 12 := by
    rw [show (s.reg 4 - 4 - 4 - 4) = (s.reg 4 - 4 - 4) - UInt32.ofNat 4 from rfl, sub_toNat (by decide) (by omega)]; omega
  have h16 : (s.reg 4 - 4 - 4 - 4 - 4).toNat = (s.reg 4).toNat - 16 := by
    rw [show (s.reg 4 - 4 - 4 - 4 - 4) = (s.reg 4 - 4 - 4 - 4) - UInt32.ofNat 4 from rfl, sub_toNat (by decide) (by omega)]; omega
  have hpr : ∀ (f : S), f.cr0 = s.cr0 → f.seg = s.seg → f.gdtr = s.gdtr → f.idtr = s.idtr →
      Prot { f with eip := 0xFFFFF03A, cs := flatCode, eflags := s.eflags &&& ~~~0x34300 } := by
    intro f a b c d
    refine ⟨by rw [a]; exact hp.pe, rfl, by rw [b]; exact hp.seg, by rw [c]; exact hp.gdtr, by rw [d]; exact hp.idtr, ?_⟩
    show s.eflags &&& ~~~0x34300 &&& 0x24600 = 0
    rw [UInt32.and_assoc, UInt32.and_comm (~~~0x34300), ← UInt32.and_assoc, hp.fl]; simp
  cases he : e.err with
  | none =>
    refine ⟨hpr _ rfl rfl rfl rfl, rfl, ?_⟩
    simp only [push, upd32, ↓reduceIte, h4, h8, h12, Option.isSome, Bool.false_eq_true]
    refine ⟨by omega, by omega, ?_⟩
    rw [read_write_ne _ _ _ _ (by omega), show (s.reg 4).toNat - 12 + 4 = (s.reg 4).toNat - 8 by omega, read_write]
  | some c =>
    refine ⟨hpr _ rfl rfl rfl rfl, rfl, ?_⟩
    simp only [push, upd32, ↓reduceIte, h4, h8, h12, h16, Option.isSome]
    refine ⟨by omega, by omega, ?_⟩
    rw [read_write_ne _ _ _ _ (by omega), show (s.reg 4).toNat - 16 + 4 = (s.reg 4).toNat - 12 by omega, read_write]

/-- A CPU that has stopped: in the handler, on its way to the `hlt` and the jump back to it. -/
structure Dead (s : S) : Prop where
  prot : Prot s
  at_ : s.eip = 0xFFFFF050 ∨ s.eip = 0xFFFFF051 ∨ (s.eip = 0xFFFFF042 ∧ s.eflags &&& 0x40 = 0) ∨
    (s.eip = 0xFFFFF03A ∧ 0x1000 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat + 8 ≤ 0xFFFF0000 ∧
      read32 s.mem ((s.reg 4).toNat + 4) ≠ 0xFFFFF28D)

theorem _root_.Snpfw.Fwl.Start.Prot.ss {s : S} (h : Prot s) : s.seg 2 = flatData := h.seg 2 (by simp)

/-- It goes on being one, with nothing it does a write to memory. -/
theorem Dead.step {o : S → UInt32} {s : S} (h : Dead s) : ∃ s1, step o s = some s1 ∧ Dead s1 ∧ s1.mem = s.mem := by
  obtain ⟨hp, h | h | ⟨h, hz⟩ | ⟨h, h1, h2, h3⟩⟩ := h
  · rw [step_at hp.cs h d7 (by decide)]
    exact ⟨_, rfl, ⟨⟨hp.pe, hp.cs, hp.seg, hp.gdtr, hp.idtr, hp.fl⟩, .inr (.inl rfl)⟩, rfl⟩
  · rw [step_at hp.cs h d8 (by decide)]
    refine ⟨{ s with eip := 0xFFFFF050 }, ?_, ⟨⟨hp.pe, hp.cs, hp.seg, hp.gdtr, hp.idtr, hp.fl⟩, .inl rfl⟩, rfl⟩
    simp only [exec, hp.cs]; rfl
  · rw [step_at hp.cs h d1 (by decide)]
    refine ⟨{ s with eip := 0xFFFFF050 }, ?_, ⟨⟨hp.pe, hp.cs, hp.seg, hp.gdtr, hp.idtr, hp.fl⟩, .inl rfl⟩, rfl⟩
    simp only [exec, hp.cs, hz, if_true]; rfl
  · rw [step_at hp.cs h d0 (by decide)]
    refine ⟨{ s with eip := 0xFFFFF042, eflags := arith s.eflags (o s) false }, ?_,
      ⟨⟨hp.pe, hp.cs, hp.seg, hp.gdtr, hp.idtr, by show arith _ _ _ &&& _ = 0; rw [arith_keep]; exact hp.fl⟩,
        .inr (.inr (.inl ⟨rfl, by show arith _ _ _ &&& _ = 0; rw [arith_zf]; rfl⟩))⟩, rfl⟩
    simp only [exec, hp.ss]
    rw [if_pos ⟨by decide, by unfold ram; omega⟩, beq_eq_false_iff_ne.mpr h3]

theorem ofNat_ne {n : Nat} (h : n < 2 ^ 32) (hne : n ≠ 0xFFFFF28D) : UInt32.ofNat n ≠ 0xFFFFF28D := by
  intro e
  have := congrArg UInt32.toNat e
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h] at this
  exact hne this

/-- An event anywhere but at the RDMSR, or without an error code, stops the CPU. -/
theorem deliver_dead {s s1 : S} {e : Event} (hp : Prot s) (hlt : s.eip < 2 ^ 32)
    (hne : s.eip ≠ gpAt ∨ e.err = none) (h : deliver e s = some s1) : Dead s1 := by
  obtain ⟨a, b, c, d, f⟩ := deliver_at hp h
  refine ⟨a, .inr (.inr (.inr ⟨b, c, d, ?_⟩))⟩
  rw [f]
  cases he : e.err with
  | none =>
    rw [if_neg (by simp)]; intro e
    have := cs_low (Event.csHi (by assumption))
    rw [e] at this; exact absurd this (by decide)
  | some c =>
    rw [if_pos (by simp)]
    exact ofNat_ne hlt (by rcases hne with h | h; exact h; rw [he] at h; cases h)

theorem Dead.lt {s : S} (h : Dead s) : s.eip < 2 ^ 32 ∧ s.eip ≠ gpAt := by
  have : gpAt = 0xFFFFF28D := by decide +kernel
  rw [this]
  rcases h.at_ with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide

/-- **Stopped for good**: whatever it runs and whatever events come, however many. -/
theorem Dead.runs {o : S → UInt32} {s s' : S} (h : Dead s) (r : ERuns o s s') : Dead s' := by
  induction r with
  | refl => exact h
  | step h1 _ ih =>
    obtain ⟨s2, e, d, _⟩ := h.step (o := o)
    rw [h1] at e; cases e; exact ih d
  | event e h1 _ ih => exact ih (deliver_dead h.prot h.lt.1 (.inl h.lt.2) h1)

end Snpfw.Proofs.Start
