import Lean

/-!
# `kernel_decide`: `decide` checked by the kernel alone, under binders

`kernel_decide n : ∀ x₁ … xₙ, decide p = true` adds the theorem `n` with the proof
`fun x₁ … xₙ => Eq.refl true`, which only the kernel checks (`addDecl`).  It holds when the
kernel reduces `decide p` to `true` without needing the `xᵢ`: for example a parse of a ROM
image that reads only bytes the hypotheses fix.  `decide +kernel` does the same for closed
goals; the elaborator's own defeq check (`rfl`, `decide`) is far too slow on these.  No axiom
is added: a false statement is a kernel type error.
-/

open Lean Elab Command Meta

elab "kernel_decide " n:ident " : " t:term : command => do
  let ty ← liftTermElabM do
    let ty ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty
  let val ← liftTermElabM do
    forallTelescope ty fun xs _ =>
      mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  liftCoreM <| addDecl (.thmDecl { name := n.getId, levelParams := [], type := ty, value := val })
