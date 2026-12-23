import Snpfw.Proofs.Start

/-!
# The 32-bit #GP handler

`gp_serve`: at `fw_reset32`'s RDMSR of SEV_STATUS the handler of `rom/start.S` makes it read 0 and steps over it.
`gp_event`: that, or the CPU stops for good, whatever event comes wherever in the 32-bit code.  `served_rdmsr`, `served_gp`: so
it is what `Fwl/M32.lean` and `Fwl/Inject.lean` say.  `reset_ok`: from the reset state to the far jump into 64-bit code.
-/

namespace Snpfw.Proofs.Start
open Snpfw Snpfw.Fwl Snpfw.Fwl.Start Snpfw.Gen Snpfw.Proofs.PageTables Snpfw.Proofs.Reset32

set_option linter.deprecated false

/-! ### The one it serves -/

theorem gpAt_val : gpAt = 0xFFFFF28D := by decide +kernel

/-- The flag bits a delivery adds (RF) are none the code has a use for. -/
theorem rf_bits (e k : UInt32) (b : Bool) (hk : (0x10000 : UInt32) &&& k = 0) :
    (if b then e ||| 0x10000 else e) &&& k = e &&& k := by
  cases b
  · rfl
  · rw [if_pos rfl, and_or, hk]; simp

/-- A state on the way, all its parts but the registers, memory and flags. -/
def mid (s : S) (eip : Nat) (reg : Nat → UInt32) (fl : UInt32) (mem : Nat → UInt8) : S :=
  { s with eip := eip, reg := reg, eflags := fl, cs := flatCode, mem := mem }

theorem run_step {o : S → UInt32} {n : Nat} {a b : S} {r : Option S} (h : step o a = some b) (hr : run o n b = r) :
    run o (n + 1) a = r := by simp only [run, h, Option.bind_some, hr]

/-- One instruction of the handler, from such a state. -/
theorem step_mid (o : S → UInt32) (s : S) {a k : Nat} {i : I} (r : Nat → UInt32) (f : UInt32) (m : Nat → UInt8)
    (hd : decode true (romFrom a) = some (i, k)) (ha : a ≤ 0xFFFFFFFF) :
    ∃ w, step o (mid s a r f m) = exec w (a + k) i (mid s a r f m) := ⟨_, step_at rfl rfl hd ha⟩

section
variable (o : S → UInt32) {s : S} (hp : Prot s) (r : Nat → UInt32) (f : UInt32) (m : Nat → UInt8)
include hp

theorem m_cmp (h4 : r 4 = 0x8FF0) (he : read32 m 0x8FF4 = 0xFFFFF28D) :
    ∃ w, step o (mid s 0xFFFFF03A r f m) = some (mid s 0xFFFFF042 r (arith f w true) m) := by
  obtain ⟨w, e⟩ := step_mid o s r f m d0 (by decide)
  refine ⟨w, e.trans ?_⟩
  simp only [exec, mid, hp.ss, h4]
  rw [if_pos (by decide), show read32 m ((0x8FF0 : UInt32).toNat + 4) = 0xFFFFF28D from he]; rfl

omit hp in
theorem m_jne (hz : f &&& 0x40 = 0x40) : step o (mid s 0xFFFFF042 r f m) = some (mid s 0xFFFFF044 r f m) := by
  obtain ⟨w, e⟩ := step_mid o s r f m d1 (by decide)
  refine e.trans ?_
  have hn : ¬ f &&& 0x40 = 0 := by rw [hz]; decide
  unfold exec
  exact if_neg hn

omit hp in
theorem m_addsp (h4 : r 4 = 0x8FF0) :
    ∃ w, step o (mid s 0xFFFFF044 r f m) = some (mid s 0xFFFFF047 (upd32 r 4 0x8FF4) (arith f w false) m) := by
  obtain ⟨w, e⟩ := step_mid o s r f m d2 (by decide)
  refine ⟨w, e.trans ?_⟩
  simp only [exec, mid, h4]; rfl

omit hp in
theorem m_zero0 : ∃ w, step o (mid s 0xFFFFF047 r f m) = some (mid s 0xFFFFF049 (upd32 r 0 0) (arith f w true) m) := by
  obtain ⟨w, e⟩ := step_mid o s r f m d3 (by decide)
  exact ⟨w, e.trans rfl⟩

omit hp in
theorem m_zero2 : ∃ w, step o (mid s 0xFFFFF049 r f m) = some (mid s 0xFFFFF04B (upd32 r 2 0) (arith f w true) m) := by
  obtain ⟨w, e⟩ := step_mid o s r f m d4 (by decide)
  exact ⟨w, e.trans rfl⟩

theorem m_addm (h4 : r 4 = 0x8FF4) (he : read32 m 0x8FF4 = 0xFFFFF28D) :
    ∃ w, step o (mid s 0xFFFFF04B r f m) =
      some (mid s 0xFFFFF04F r (arith f w false) (write32 m 0x8FF4 0xFFFFF28F)) := by
  obtain ⟨w, e⟩ := step_mid o s r f m d5 (by decide)
  refine ⟨w, e.trans ?_⟩
  simp only [exec, mid, hp.ss, h4]
  rw [if_pos (by decide), show read32 m (0x8FF4 : UInt32).toNat = 0xFFFFF28D from he]; rfl

theorem m_iret {hi g : UInt32} (h4 : r 4 = 0x8FF4) (hf : f &&& 0x24600 = 0) (hg : g &&& 0x24600 = 0)
    (w0 : read32 m 0x8FF4 = 0xFFFFF28F) (w1 : read32 m 0x8FF8 = (hi <<< 16) ||| 8) (w2 : read32 m 0x8FFC = g) :
    step o (mid s 0xFFFFF04F r f m) = some (mid s 0xFFFFF28F (upd32 r 4 0x9000) g m) := by
  obtain ⟨w, e⟩ := step_mid o s r f m d6 (by decide)
  refine e.trans ?_
  simp only [exec, mid, hp.ss, h4]
  rw [show (0x8FF4 : UInt32).toNat = 0x8FF4 from rfl, show 0x8FF4 + 4 = 0x8FF8 from rfl, show 0x8FF4 + 8 = 0x8FFC from rfl,
    w0, w1, w2, hp.gdtr, cs_low, seg8]
  rw [if_pos ⟨hp.pe, by decide, by decide, sub_mask hf (by decide), sub_mask hg (by decide)⟩]
  rfl

end

/-- The frame #GP leaves at 0x8ff0. -/
def frame (s : S) (e : Event) (c : UInt32) : Nat → UInt8 :=
  write32 (write32 (write32 (write32 s.mem 0x8FFC (if e.rf then s.eflags ||| 0x10000 else s.eflags))
    0x8FF8 ((e.csHi <<< 16) ||| 8)) 0x8FF4 (UInt32.ofNat s.eip)) 0x8FF0 c

theorem frame_eip (s : S) (e : Event) (c : UInt32) : read32 (frame s e c) 0x8FF4 = UInt32.ofNat s.eip := by
  unfold frame; rw [read_write_ne _ _ _ _ (by decide), read_write]

theorem write_out {m : Nat → UInt8} {a x : Nat} {v : UInt32} (h : x < a ∨ a + 4 ≤ x) : write32 m a v x = m x := by
  unfold write32; rw [if_neg (by omega)]

/-- **The RDMSR served.**  A #GP with an error code at `fw_reset32`'s RDMSR, ESP at 0x9000: seven instructions, each
from protected mode, in `rom/start.S`, and the CPU is past it with EAX = EDX = 0, every other
register, the segments, the control registers and the flags (but RF) as they were, and of the memory only
0x8ff0-0x8fff changed. -/
theorem gp_serve (o : S → UInt32) {s s1 : S} {e : Event} (hp : Prot s) (he : s.eip = gpAt)
    (h4 : s.reg 4 = 0x9000) (herr : e.err ≠ none) (h : deliver e s = some s1) :
    ∃ sF, run o 7 s1 = some sF ∧
      (∀ k < 7, ∃ x, run o k s1 = some x ∧ Prot x ∧ 0xFFFFF000 ≤ x.eip ∧ x.eip < reset32At) ∧
      Prot sF ∧ sF.eip = gpAt + 2 ∧ sF.reg = upd32 (upd32 s.reg 0 0) 2 0 ∧
      sF.eflags = (if e.rf then s.eflags ||| 0x10000 else s.eflags) ∧
      sF.cr0 = s.cr0 ∧ sF.seg = s.seg ∧ ∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → sF.mem x = s.mem x := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp herr
  obtain ⟨_, _, _, hs1⟩ := deliver_eq hp h
  rw [gpAt_val] at he ⊢
  have hfr := frame_eip s e c
  rw [he] at hfr
  let F := frame s e c
  let fl := s.eflags &&& ~~~0x34300
  have hfl : fl &&& 0x24600 = 0 := by
    show s.eflags &&& ~~~0x34300 &&& 0x24600 = 0
    rw [UInt32.and_assoc, UInt32.and_comm (~~~0x34300), ← UInt32.and_assoc, hp.fl]; simp
  have e1 : s1 = mid s 0xFFFFF03A (upd32 (upd32 (upd32 (upd32 s.reg 4 0x8FFC) 4 0x8FF8) 4 0x8FF4) 4 0x8FF0) fl F := by
    rw [hs1, hc]
    simp only [push, upd32, ↓reduceIte, h4]
    rfl
  have hprot : ∀ eip reg f mem, f &&& 0x24600 = 0 → Prot (mid s eip reg f mem) := fun _ _ _ _ hf =>
    ⟨hp.pe, rfl, hp.seg, hp.gdtr, hp.idtr, hf⟩
  generalize hr1 : upd32 (upd32 (upd32 (upd32 s.reg 4 0x8FFC) 4 0x8FF8) 4 0x8FF4) 4 0x8FF0 = r1 at e1
  have r14 : r1 4 = 0x8FF0 := by rw [← hr1]; rfl
  have k4 : ∀ {f : UInt32} {w z}, f &&& 0x24600 = 0 → arith f w z &&& 0x24600 = 0 := fun h => by rw [arith_keep, h]
  have hF : read32 F 0x8FF4 = 0xFFFFF28D := hfr
  obtain ⟨v2, s2⟩ := m_cmp o hp r1 fl F r14 hF
  rw [← e1] at s2
  have q2 := k4 (w := v2) (z := true) hfl
  have z2 : arith fl v2 true &&& 0x40 = 0x40 := by rw [arith_zf]; rfl
  generalize arith fl v2 true = f2 at s2 q2 z2
  have s3 := m_jne o (s := s) r1 f2 F z2
  obtain ⟨v4, s4⟩ := m_addsp o (s := s) r1 f2 F r14
  have q4 := k4 (w := v4) (z := false) q2
  generalize arith f2 v4 false = f4 at s4 q4
  obtain ⟨v5, s5⟩ := m_zero0 o (s := s) (upd32 r1 4 0x8FF4) f4 F
  have q5 := k4 (w := v5) (z := true) q4
  generalize arith f4 v5 true = f5 at s5 q5
  obtain ⟨v6, s6⟩ := m_zero2 o (s := s) (upd32 (upd32 r1 4 0x8FF4) 0 0) f5 F
  have q6 := k4 (w := v6) (z := true) q5
  generalize arith f5 v6 true = f6 at s6 q6
  obtain ⟨v7, s7⟩ := m_addm o hp (upd32 (upd32 (upd32 r1 4 0x8FF4) 0 0) 2 0) f6 F rfl hF
  have q7 := k4 (w := v7) (z := false) q6
  generalize arith f6 v7 false = f7 at s7 q7
  have w0 : read32 (write32 F 0x8FF4 0xFFFFF28F) 0x8FF4 = 0xFFFFF28F := read_write _ _ _
  have w1 : read32 (write32 F 0x8FF4 0xFFFFF28F) 0x8FF8 = (e.csHi <<< 16) ||| 8 := by
    show read32 (write32 (frame s e c) _ _) _ = _
    rw [read_write_ne _ _ _ _ (by decide)]; unfold frame
    rw [read_write_ne _ _ _ _ (by decide), read_write_ne _ _ _ _ (by decide), read_write]
  have w2 : read32 (write32 F 0x8FF4 0xFFFFF28F) 0x8FFC = (if e.rf then s.eflags ||| 0x10000 else s.eflags) := by
    show read32 (write32 (frame s e c) _ _) _ = _
    rw [read_write_ne _ _ _ _ (by decide)]; unfold frame
    rw [read_write_ne _ _ _ _ (by decide), read_write_ne _ _ _ _ (by decide), read_write_ne _ _ _ _ (by decide), read_write]
  have qF : (if e.rf then s.eflags ||| 0x10000 else s.eflags) &&& 0x24600 = 0 := by
    rw [rf_bits _ _ _ (by decide), hp.fl]
  have s8 := m_iret o hp (upd32 (upd32 (upd32 r1 4 0x8FF4) 0 0) 2 0) f7 (write32 F 0x8FF4 0xFFFFF28F) rfl q7 qF w0 w1 w2
  have R0 : ∀ x, run o 0 x = some x := fun _ => rfl
  have R1 : run o 0 s1 = some s1 := rfl
  have R2 := run_step s2 (R0 _)
  have R3 := run_step s2 (run_step s3 (R0 _))
  have R4 := run_step s2 (run_step s3 (run_step s4 (R0 _)))
  have R5 := run_step s2 (run_step s3 (run_step s4 (run_step s5 (R0 _))))
  have R6 := run_step s2 (run_step s3 (run_step s4 (run_step s5 (run_step s6 (R0 _)))))
  have R7 := run_step s2 (run_step s3 (run_step s4 (run_step s5 (run_step s6 (run_step s7 (R0 _))))))
  have R8 := run_step s2 (run_step s3 (run_step s4 (run_step s5 (run_step s6 (run_step s7 (run_step s8 (R0 _)))))))
  refine ⟨_, R8, ?_, hprot _ _ _ _ qF, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨_, R1, ?_⟩; rw [e1]; exact ⟨hprot _ _ _ _ hfl, by show (_ : Nat) ≤ 0xFFFFF03A; decide, by show (0xFFFFF03A : Nat) < _; decide⟩
    · exact ⟨_, R2, hprot _ _ _ _ q2, by show (_ : Nat) ≤ 0xFFFFF042; decide, by show (0xFFFFF042 : Nat) < _; decide⟩
    · exact ⟨_, R3, hprot _ _ _ _ q2, by show (_ : Nat) ≤ 0xFFFFF044; decide, by show (0xFFFFF044 : Nat) < _; decide⟩
    · exact ⟨_, R4, hprot _ _ _ _ q4, by show (_ : Nat) ≤ 0xFFFFF047; decide, by show (0xFFFFF047 : Nat) < _; decide⟩
    · exact ⟨_, R5, hprot _ _ _ _ q5, by show (_ : Nat) ≤ 0xFFFFF049; decide, by show (0xFFFFF049 : Nat) < _; decide⟩
    · exact ⟨_, R6, hprot _ _ _ _ q6, by show (_ : Nat) ≤ 0xFFFFF04B; decide, by show (0xFFFFF04B : Nat) < _; decide⟩
    · exact ⟨_, R7, hprot _ _ _ _ q7, by show (_ : Nat) ≤ 0xFFFFF04F; decide, by show (0xFFFFF04F : Nat) < _; decide⟩
  · funext r
    show upd32 (upd32 (upd32 (upd32 r1 4 _) 0 0) 2 0) 4 0x9000 r = upd32 (upd32 s.reg 0 0) 2 0 r
    rw [← hr1]
    unfold upd32
    by_cases h : r = 4
    · subst h; simp [h4]
    · simp [h]
  · intro x hx
    show write32 (frame s e c) _ _ x = _
    unfold frame
    rw [write_out (by omega), write_out (by omega), write_out (by omega), write_out (by omega), write_out (by omega)]

/-- Runs with events from a state on the handler's way: there still, or on from the next, or stopped. -/
theorem peel {o : S → UInt32} {x s' : S} (hp : Prot x) (hne : x.eip ≠ gpAt) (hlt : x.eip < 2 ^ 32)
    (r : ERuns o x s') : s' = x ∨ (∃ y, step o x = some y ∧ ERuns o y s') ∨ Dead s' := by
  cases r with
  | refl => exact .inl rfl
  | step h1 r => exact .inr (.inl ⟨_, h1, r⟩)
  | event e h1 r => exact .inr (.inr ((deliver_dead hp hlt (.inl hne) h1).runs r))

theorem run_succ' (o : S → UInt32) : ∀ n s, run o (n + 1) s = (run o n s).bind (step o) := by
  intro n
  induction n with
  | zero => intro s; show (step o s).bind some = step o s; simp
  | succ n ih =>
    intro s
    show (step o s).bind (run o (n + 1)) = ((step o s).bind (run o n)).bind (step o)
    rw [Option.bind_assoc]; congr 1; funext y; exact ih y

/-- The start's last instruction, the jump to `fw_reset32`, once the IDT is loaded: protected mode and ESP as after it,
so an event there stops the CPU (`deliver_dead`). -/
theorem start_last (o : S → UInt32) {s : S} (h : Reset s) :
    ∃ x, run o 16 s = some x ∧ Prot x ∧ x.eip = 0xFFFFF035 ∧ x.reg 4 = 0x9000 ∧
      ∀ e s1 s', deliver e x = some s1 → ERuns o s1 s' → Dead s' := by
  obtain ⟨s', hr, _, hp, h4, _⟩ := start_ok o h
  have e1 : (run o 16 s).map S.eip = some 0xFFFFF035 := by
    rw [reset_eq h]; have hc := h.cr0; generalize s.cr0 = c at hc ⊢; generalize s.reg = reg; generalize s.seg = seg
    generalize s.mem = mem; rcases hc with rfl | rfl <;> kernel_rfl
  have e2 : (run o 16 s).map S.cs = some flatCode := by
    rw [reset_eq h]; have hc := h.cr0; generalize s.cr0 = c at hc ⊢; generalize s.reg = reg; generalize s.seg = seg
    generalize s.mem = mem; rcases hc with rfl | rfl <;> kernel_rfl
  rw [run_succ'] at hr
  cases hx : run o 16 s with
  | none => rw [hx] at hr; cases hr
  | some x =>
    rw [hx] at hr e1 e2
    simp only [Option.map_some, Option.some.injEq, Option.bind_some] at e1 e2 hr
    have d : decode true (romFrom 0xFFFFF035) = some (.jmp 0x24E, 5) := by decide +kernel
    rw [step_at e2 e1 d (by decide)] at hr
    have ex : ∀ w, exec w (0xFFFFF035 + 5) (.jmp 0x24E) x = some { x with eip := 0xFFFFF288 } := by
      intro w; unfold exec; rw [e2]; rfl
    rw [ex, Option.some.injEq] at hr
    subst hr
    have px : Prot x := ⟨hp.pe, e2, hp.seg, hp.gdtr, hp.idtr, hp.fl⟩
    exact ⟨x, rfl, px, e1, h4, fun e s1 s' hd r =>
      (deliver_dead px (by rw [e1]; decide) (.inl (by rw [e1, gpAt_val]; decide)) hd).runs r⟩

/-- The state `gp_serve` ends in, in `Fwl/M32.lean`'s terms. -/
def Served (s sF : S) : Prop :=
  Prot sF ∧ sF.reg 4 = 0x9000 ∧
  (∀ x, ¬ (0x8ff0 ≤ x ∧ x < 0x9000) → sF.mem x = s.mem x) ∧
  ∀ cr3 cr4 efer, sF.m32 cr3 cr4 efer =
    { s.m32 cr3 cr4 efer with eip := gpAt + 2, reg := upd32 (upd32 s.reg 0 0) 2 0, mem := sF.mem }

/-- **What an event does to the 32-bit code**, whatever else comes after it.  `s` is protected mode with the stack at
0x9000, as `fw_reset32` runs.  If the event can be delivered at all it is #GP, and then after
any instructions and any more events the CPU has stopped for good (`Dead`), or: the event was at the RDMSR and had an error
code, and the CPU is one of the seven instructions into the handler, or has been where it ends, `Served`. -/
theorem gp_event (o : S → UInt32) {s s1 s' : S} {e : Event} (hp : Prot s) (hlt : s.eip < 2 ^ 32)
    (h4 : s.reg 4 = 0x9000) (h : deliver e s = some s1) (r : ERuns o s1 s') :
    e.v = 13 ∧ (Dead s' ∨ (s.eip = gpAt ∧ ((∃ k < 7, run o k s1 = some s') ∨ ∃ sF, Served s sF ∧ ERuns o sF s'))) := by
  refine ⟨(deliver_eq hp h).1, ?_⟩
  by_cases hc : s.eip = gpAt ∧ e.err ≠ none
  · obtain ⟨he, herr⟩ := hc
    obtain ⟨sF, hF, hk, pF, eF, rF, fF, cF, gF, mF⟩ := gp_serve o hp he h4 herr h
    have sv : Served s sF := by
      refine ⟨pF, by rw [rF]; exact h4, mF, fun _ _ _ => ?_⟩
      unfold S.m32
      rw [eF, rF, fF, cF, rf_bits _ _ _ (by decide), rf_bits _ _ _ (by decide)]
    have key : ∀ j, j ≤ 7 → ∀ x, run o (7 - j) s1 = some x → ERuns o x s' →
        Dead s' ∨ (∃ k < 7, run o k s1 = some s') ∨ ERuns o sF s' := by
      intro j
      induction j with
      | zero => intro _ x hx r; rw [show 7 - 0 = 7 from rfl, hF] at hx; cases hx; exact .inr (.inr r)
      | succ j ih =>
        intro hj x hx r
        obtain ⟨x', hx', px, -, lt⟩ := hk (7 - (j + 1)) (by omega)
        have ne : x'.eip ≠ gpAt := by rw [gpAt_val]; unfold reset32At at lt; omega
        have lt : x'.eip < 2 ^ 32 := by unfold reset32At at lt; omega
        rw [hx] at hx'; cases hx'
        rcases peel px ne lt r with rfl | ⟨y, hy, r'⟩ | d
        · exact .inr (.inl ⟨_, by omega, hx⟩)
        · refine ih (by omega) y ?_ r'
          rw [show 7 - j = 7 - (j + 1) + 1 by omega, run_succ', hx]; exact hy
        · exact .inl d
    rcases key 7 (by omega) s1 rfl r with d | k | r'
    · exact .inl d
    · exact .inr ⟨he, .inl k⟩
    · exact .inr ⟨he, .inr ⟨sF, sv, r'⟩⟩
  · refine .inl ((deliver_dead hp hlt ?_ h).runs r)
    by_cases he : s.eip = gpAt
    · exact .inr (Classical.not_not.mp fun hn => hc ⟨he, hn⟩)
    · exact .inl he

/-! ## Joined to `fw_reset32`'s machine -/

/-- `Served` is M32's RDMSR of SEV_STATUS where it faults. -/
theorem served_rdmsr {s sF : S} {cpu : Cpu} {cr3 cr4 : UInt32} {efer : UInt64} (h : Served s sF)
    (h1 : s.reg 1 = 0xC0010131) (hf : cpu.statusFaults = true) :
    Exec32 cpu (gpAt + 2) .rdmsr (s.m32 cr3 cr4 efer) (sF.m32 cr3 cr4 efer) := by
  rw [h.2.2.2]
  have := Exec32.rdmsr (cpu := cpu) (next := gpAt + 2) (m := s.m32 cr3 cr4 efer) (mem' := sF.mem)
    (fun _ => h.2.2.1) (fun hn => absurd ⟨h1, hf⟩ hn)
  have e : (s.m32 cr3 cr4 efer).reg 1 = 0xC0010131 := h1
  simp only [e, Cpu.status, hf, if_true] at this
  rw [if_neg (by decide)] at this
  exact this

/-- And it is `IRuns32`'s rule for an injected #GP. -/
theorem served_gp {img : List Piece} {b : Nat} {cpu : Cpu} {s sF : S} {cr3 cr4 : UInt32} {efer : UInt64} {t : IState32}
    (he : s.eip = gpAt) (h : Served s sF) (r : IRuns32 img b cpu gpAt (sF.m32 cr3 cr4 efer) t) :
    IRuns32 img b cpu gpAt (s.m32 cr3 cr4 efer) t := by
  rw [h.2.2.2] at r
  exact .gp (m := s.m32 cr3 cr4 efer) he h.2.2.1 r

/-- Whether an instruction of `fw_reset32`'s writes ESP. -/
def writesSp : I32 → Bool
  | .xorRR d _ | .movImm d _ | .movRR d _ | .movFromCr d _ | .alu _ d _ | .shlCl d | .inc d | .movRAbs d _
  | .movRMem d _ _ => d == 4
  | _ => false

theorem no_sp : ∀ k < 371, (match decode32 (reset32At + k) (reset32.drop k) with
    | some (i, _) => !writesSp i | none => true) = true := by decide +kernel

theorem reset32_length : reset32.length = 371 := by decide +kernel

theorem exec_sp {cpu : Cpu} {n : Nat} {i : I32} {m m' : S32} (h : Exec32 cpu n i m m') (hi : writesSp i = false) :
    m'.reg 4 = m.reg 4 := by
  have ne : ∀ {d : Nat}, (d == 4) = false → ¬ (4 : Nat) = d := fun h e => by subst e; cases h
  cases h <;> first
    | rfl
    | (simp only [writesSp] at hi; simp only [upd32, if_neg (ne hi)])

/-- **ESP stays where `rom/start.S` puts it** all through `fw_reset32`, events included: 0x9000, as `gp_event` needs. -/
theorem sp_kept {cpu : Cpu} {m : S32} {t : IState32} (r : IRuns32 reset32 reset32At cpu gpAt m t) :
    ∀ m', t = .run m' → m'.reg 4 = m.reg 4 := by
  induction r with
  | refl => intro _ e; cases e; rfl
  | stop => intro _ e; cases e
  | gp _ _ _ ih => intro m' e; rw [ih m' e]; rfl
  | @step m m1 _ _ h1 _ ih =>
    intro m' e
    rw [ih m' e]
    obtain ⟨i, len, hb, hd, hx⟩ := h1
    refine exec_sp hx ?_
    by_cases hl : m.eip - reset32At < 371
    · have := no_sp _ hl
      rw [show reset32At + (m.eip - reset32At) = m.eip by omega, hd] at this
      simpa using this
    · rw [List.drop_eq_nil_of_le (by rw [reset32_length]; omega)] at hd; cases hd

/-- **From the reset vector to long mode.**  From the CPU's reset state, `rom/start.S`'s 17 instructions, then every run of
`fw_reset32` (Proofs/Snp32.lean's `entry_full`): it stops at its `hlt`, only where `entryMask` is `none`, or gets to the
far jump into 64-bit code with the page tables for the C-bit that is there, the rest of memory as it was at reset, and paging on. -/
theorem reset_ok (o : S → UInt32) (cpu : Cpu) {s : S} (h : Reset s) (cr3 cr4 : UInt32) (efer : UInt64) :
    ∃ s', run o 17 s = some s' ∧ Prot s' ∧ s'.reg 4 = 0x9000 ∧
      Reaches32 reset32 reset32At cpu (fun m => (m.eip = reset32At + 368 ∧ Snp32.entryMask cpu s.mem = none) ∨
        ∃ E, Snp32.entryMask cpu s.mem = some E ∧ m.eip = reset32At + 257 ∧
        decode32 m.eip (reset32.drop (m.eip - reset32At)) = some (.ljmp 0x10 "fw_snp_entry", 7) ∧
        m.reg 6 = E ∧
        (∀ a, 0x1000 ≤ a → a < 0x9000 → a % 8 = 0 →
          word m.mem a = entry (E.toNat * 4294967296) a) ∧
        (∀ x, x < 0x1000 ∨ 0x9000 ≤ x → m.mem x = s.mem x) ∧
        m.cr3 = 0x1000 ∧ m.cr4 = cr4 ||| 0x20 ∧ m.efer = efer ||| 0x100 ∧
        m.cr0 = s'.cr0 ||| 0x80000000) (s'.m32 cr3 cr4 efer) := by
  obtain ⟨s', hr, he, hp, h4, hm⟩ := start_ok o h
  refine ⟨s', hr, hp, h4, ?_⟩
  have := Snp32.entry_full (img := reset32) (rest := []) (b := reset32At) (A := reset32At) (cpu := cpu) (Nat.le_refl _)
    (by rw [Nat.sub_self, List.drop_zero, List.append_nil]) (s'.m32 cr3 cr4 efer) he
  rw [show (s'.m32 cr3 cr4 efer).mem = s.mem from hm] at this
  exact this

end Snpfw.Proofs.Start
