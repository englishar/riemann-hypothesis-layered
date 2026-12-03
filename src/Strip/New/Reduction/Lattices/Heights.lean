module

public import Aesop.BuiltinRules
public import Mathlib.NumberTheory.Padics.Complex
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
import Strip.Lib.General.Algebra.BezoutFlat
public import TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula

/-!
# Height bounds for families over pairs

Heights of families of complex numbers indexed by the pairs `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l`. The pairs (`TauCeti.PrimePadicIso`), the bound `TauCeti.PrimePadicIso.HeightLe y c`,
its calculus (`HeightLe.of_mul_le`, `mono`, `rpow_mul`, `inv_const`, `mul`, `prod`, `pow`), and
the product formula (`HeightLe.nonneg_of_one`) are all provided by Tau Ceti
(`TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula`).

This file adds one project helper:
* `TauCeti.PrimePadicIso.HeightLe.of_le`: a height bound from `l`-adic bounds alone.
-/

@[expose] public section

open Real

namespace New

export TauCeti (PrimePadicIso)
export TauCeti.PrimePadicIso (HeightLe)

variable {c : ℝ} {y : PrimePadicIso → ℂ}

/-- If reals `e l` have sum at most `c` over every finite set of primes, and `y ι` has `l`-adic norm
at most `exp (e l)` under `ι.iso` for every pair `ι` of a prime `l = ι.prime` and an isomorphism
`ι.iso : ℂ ≃+* ℚ̄_l`, then the family `y` has height at most `c`. The `e l` may have any sign. -/
lemma _root_.TauCeti.PrimePadicIso.HeightLe.of_le {e : ℕ → ℝ}
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe y c :=
  .of_mul_le (α := 0) one_ne_zero (by simp) e (by simpa using h_norm) (by simpa using h_sum)


end New
