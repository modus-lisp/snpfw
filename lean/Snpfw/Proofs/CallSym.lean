import Snpfw.Fwl.Decode

/-!
# The bytes that are read as a call of a name

`callSym_pieces`: where `decode` reads a call of a primitive of `rom/handlers.S` (`callSym`), there are the byte 0xE8 and
the four of a displacement to that name, no others.
-/

namespace Snpfw.Proofs.RomFile
open Snpfw Snpfw.Fwl

set_option linter.deprecated false

theorem ite_ne' {α : Type} {c : Prop} [Decidable c] {a b v : α} (ha : a ≠ v) (hb : b ≠ v) : (if c then a else b) ≠ v := by
  split <;> assumption

theorem map_ne {o : Option Nat} {g : Nat → MInstr × Nat} {s : String} {n : Nat} (h : ∀ v, (g v).1 ≠ .callSym s) :
    o.map g ≠ some (.callSym s, n) := by
  cases o with
  | none => nofun
  | some v => exact fun e => h v (congrArg Prod.fst (Option.some.inj e))

theorem some_ne {m : MInstr} {k n : Nat} {s : String} (h : m ≠ .callSym s) : some (m, k) ≠ some (.callSym s, n) :=
  fun e => h (congrArg Prod.fst (Option.some.inj e))

theorem none_ne {α : Type} {v : α} : none ≠ some v := by intro e; cases e

/-- Each way a decoder ends but in a call of a name. -/
macro "no_call" : tactic => `(tactic| repeat' first
  | ((with_reducible refine some_ne ?_); intro e; cases e; done)
  | with_reducible exact none_ne
  | ((with_reducible refine map_ne ?_); intro _ e; cases e; done)
  | with_reducible refine ite_ne' ?_ ?_
  | split)

theorem rexW_noCall (h x : Nat) (l : List Piece) (s : String) (n : Nat) : decodeRexW h x l ≠ some (.callSym s, n) := by
  unfold decodeRexW
  split <;> (try dsimp only) <;> no_call

theorem d0F_noCall (h : Nat) (l : List Piece) (s : String) (n : Nat) : decode0F h l ≠ some (.callSym s, n) := by
  unfold decode0F
  split <;> (try dsimp only) <;> no_call

/-- The only bytes read as a call of a name. -/
theorem callSym_pieces {h : Nat} {l : List Piece} {s : String} {n : Nat} (e : decode h l = some (.callSym s, n)) :
    ∃ r, l = .byte 0xE8 :: .rel s 0 :: .rel s 1 :: .rel s 2 :: .rel s 3 :: r := by
  cases l with
  | nil => cases e
  | cons p r =>
  cases p with
  | rel => cases e
  | abs => cases e
  | byte b0 =>
  by_cases hb : b0 = 0xE8
  · subst hb
    change (match r with
      | .rel s 0 :: .rel s1 1 :: .rel s2 2 :: .rel s3 3 :: _ =>
        if s1 = s ∧ s2 = s ∧ s3 = s then some (MInstr.callSym s, 5) else none
      | _ => (rd32 r).map fun v => (.call (h + 5 + sextI v), 5)) = _ at e
    split at e
    · split at e
      · rename_i hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        cases e
        exact ⟨_, rfl⟩
      · cases e
    · exact absurd e (map_ne fun _ => nofun)
  · refine absurd e ?_
    have hb : ¬ b0.toNat = 0xE8 := fun h => hb (UInt8.toNat_inj.mp h)
    unfold decode
    dsimp only
    refine ite_ne' (some_ne (by intro e; cases e)) ?_
    rw [if_neg hb]
    repeat' first
      | with_reducible exact rexW_noCall _ _ _ _ _
      | with_reducible exact d0F_noCall _ _ _ _
      | ((with_reducible refine some_ne ?_); intro e; cases e; done)
      | with_reducible exact none_ne
      | ((with_reducible refine map_ne ?_); intro _ e; cases e; done)
      | with_reducible refine ite_ne' ?_ ?_
      | split

end Snpfw.Proofs.RomFile
