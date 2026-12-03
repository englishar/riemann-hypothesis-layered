module

public import Strip.Lib.ClassField.HeckeL.EulerProduct
public import Strip.Lib.ClassField.Local.ArtinMap
public import Strip.Lib.Weil.Construction.FiniteMultiplier
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.CongruenceLevels
import Galois.Discharge.Lib.Cohomology.Etale.Basic
public import Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField

/-! # `Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-! ## Algebraic characters from unitary Hecke characters of a CM field -/

section ToAlgebraic

open Finset Complex Real Variety

-- `Type _`: the algebraic characters need `E : Type`, the lemma on `finPart` has any universe.
variable {E : Type _} [Field E] [CMType E] {ψ : (𝔸f E)ˣ →* ℂˣ} {m : (E →+* ℂ) → ℤ} {k : ℤ}

/-- At the idele `locIdele w x` (equal to `x` at `w` and `1` elsewhere), the value of
`ψ |·| ^ (k / 2)` is `ψ x` times the power `k` of the square root of `|x|_w`. The logarithm of the
valuation of `x` is minus its order, so `|x|_w = q_w ^ log (v x)`, where `q_w = w.q` is the size of
the residue field at `w`. -/
@[simp]
lemma IsHeckeOfType.toAlgebraic_locIdele
    (hk : ∀ w : NumberField.InfinitePlace E, m (Φ w) + m (star (Φ w)) = k)
    (H : IsHeckeOfType ψ fun w : NumberField.InfinitePlace E ↦ m (Φ w) - m (star (Φ w)))
    (w : FinPlace E) (x : (LocField w)ˣ) :
    ((H.toAlgebraic hk).val.fst (locIdele w x)).val =
      ψ (locIdele w x) * √w.q ^ (k * (Valued.v x.val).log) := by
  simp [toAlgebraic, norm_locField_eq_q_zpow, sqrt_eq_rpow, zpow_mul', ← rpow_zpow_comm]

end ToAlgebraic

end New

end
