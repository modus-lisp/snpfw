import Snpfw.Mod

/-!
# The RMP only gains Validated bits

`Grows m`: on every run of `m` that returns, every page whose RMP Validated bit was set is
still set.  Only PVALIDATE changes the bit (`Prim.pvalidate`), and it clears one only when asked
to (`validate = 0`), which the firmware never does (`validate.fw` passes 1).  So `Grows` holds of
every procedure, one lemma per construct as for `Mod`, and `grow_step` applies them; it is what
carries "the RAM is validated" from `validate-pages` to the hand-over.
-/

namespace Snpfw

def Grows {α : Type} (m : M α) : Prop :=
  ∀ s v s', m s = .ok v s' → ∀ g, s.rmp g = true → s'.rmp g = true

theorem Grows.pure {α : Type} (a : α) : Grows (Pure.pure a : M α) := by
  intro s v s' e; cases e; exact fun _ h => h

theorem Grows.fail {α : Type} (c : Nat) : Grows (Prim.fail c : M α) := by
  intro s v s' e; cases e

theorem Grows.bind {α β : Type} {m : M α} {f : α → M β} (hm : Grows m) (hf : ∀ a, Grows (f a)) :
    Grows (m >>= f) := by
  intro s v s' e
  obtain ⟨a, s1, e1, e2⟩ := bind_ok_inv e
  exact fun g h => hf a s1 v s' e2 g (hm s a s1 e1 g h)

theorem Grows.ite {α : Type} (c : Prop) [Decidable c] {a b : M α} (ha : c → Grows a)
    (hb : ¬ c → Grows b) : Grows (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

theorem Grows.forRange_loop (f : UInt64 → M Unit) (hf : ∀ i, Grows (f i)) :
    ∀ (n : Nat) (i : UInt64), Grows (forRange.loop f n i) := by
  intro n
  induction n with
  | zero => intro i; exact Grows.pure ()
  | succ n ih => intro i; exact Grows.bind (hf i) fun _ => ih (i + 1)

theorem Grows.forRange (a b : UInt64) (f : UInt64 → M Unit) (hf : ∀ i, Grows (f i)) :
    Grows (Snpfw.forRange a b f) :=
  Grows.forRange_loop f hf _ a

theorem Grows.forFold {σ : Type} (a b : UInt64) (x : σ) (f : UInt64 → σ → M σ)
    (hf : ∀ i y, Grows (f i y)) : Grows (Snpfw.forFold a b x f) := by
  unfold Snpfw.forFold
  generalize b.toNat - a.toNat = n
  induction n generalizing a x with
  | zero => exact Grows.pure x
  | succ n ih => exact Grows.bind (hf a x) fun y => ih (a + 1) y

theorem Grows.load8 (a : UInt64) : Grows (Prim.load8 a) := by
  intro s v s' e; cases e; exact fun _ h => h
theorem Grows.load64 (a : UInt64) : Grows (Prim.load64 a) := by
  intro s v s' e; cases e; exact fun _ h => h
theorem Grows.store8 (a v : UInt64) : Grows (Prim.store8 a v) := by
  intro s w s' e; cases e; exact fun _ h => h
theorem Grows.store64 (a v : UInt64) : Grows (Prim.store64 a v) := by
  intro s w s' e; cases e; exact fun _ h => h
theorem Grows.ioIn (w p : UInt64) : Grows (Prim.ioIn w p) := by
  intro s v s' e; cases e; exact fun _ h => h
theorem Grows.ioOut (w p v : UInt64) : Grows (Prim.ioOut w p v) := by
  intro s u s' e; cases e; exact fun _ h => h
theorem Grows.handover (a b : UInt64) : Grows (Prim.handover a b) := by
  intro s v s' e; cases e; exact fun _ h => h
theorem Grows.vmgexitMsr (r : UInt64) : Grows (Prim.vmgexitMsr r) := by
  intro s v s' e; cases e; exact fun _ h => h

/-- PVALIDATE asked to validate only sets a bit. -/
theorem Grows.pvalidate (gpa size v : UInt64) (hv : v ≠ 0) : Grows (Prim.pvalidate gpa size v) := by
  intro s w s' e g h
  simp only [Prim.pvalidate] at e
  split at e
  · cases e; exact h
  · split at e
    · cases e; exact h
    · cases e
      show (if g == gpa then (v != 0) else s.rmp g) = true
      split
      · simpa using hv
      · exact h

/-- One step of taking a procedure apart for `Grows`. -/
macro "grow_step" : tactic => `(tactic| first
  | with_reducible exact Grows.pure _ | with_reducible exact Grows.fail _
  | with_reducible exact Grows.load8 _ | with_reducible exact Grows.load64 _
  | with_reducible exact Grows.store8 _ _ | with_reducible exact Grows.store64 _ _
  | with_reducible exact Grows.ioIn _ _ | with_reducible exact Grows.ioOut _ _ _
  | with_reducible exact Grows.handover _ _ | with_reducible exact Grows.vmgexitMsr _
  | with_reducible exact Grows.pvalidate _ _ _ (by decide)
  | with_reducible refine Grows.bind ?_ fun _ => ?_
  | with_reducible refine Grows.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Grows.forRange _ _ _ fun _ => ?_
  | with_reducible refine Grows.forFold _ _ _ _ fun _ _ => ?_
  | split
  | (dsimp only))

end Snpfw
