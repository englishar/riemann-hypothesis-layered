module

import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Triangular
public import Strip.Lib.General.LinearAlgebra.MinorProducts
public import Strip.Lib.Adelic.QuotientMeasure.Basic
import Strip.Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Strip.Lib.DiscreteSeries.Haar.TotalMass
public import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors

/-! # `Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors` for the overview. -/

@[expose] public section

namespace New

/-!
## Holomorphic functions of a weight and products of minors

`New.IsHolOfWeight ε o u F` says that `F`, a function of a family of elements of `U(diag ε)` indexed
by `Φ`, extends analytically to the products `h * b` with `b` invertible and triangular for the
order `o` (`New.IsBorelMatrix`) and block diagonal for optional signs `ε'` (by default `1`, which
imposes no condition). The extension is `F h` times `∏ τ, New.diagChar (u τ) (b τ)`, where
`New.diagChar w b = ∏ i, b i i ^ w i`.
-/

section MinorEquivariance

open Matrix Finset DiscreteSeries Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o w : n → ℤ}

/-- A finite linear combination with complex coefficients of functions holomorphic of weight `u` for
the order `o` is holomorphic of weight `u`. Here `New.IsHolOfWeight ε o u F` says that some `F'` is
analytic at every product `g * b`, with each `b τ` invertible and upper triangular for `o`, block
diagonal for optional signs `ε'` (by default `1`, no condition), and equals
`(∏ τ, diagChar (u τ) (b τ)) * F g` there, where `diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsHolOfWeight.sum {Φ : Type} [Fintype Φ] {u : Φ → n → ℤ} {ι : Type*} {T : Finset ι}
    {f : ι → (Φ → USign ε) → ℂ} (c : ι → ℂ)
    (hf : ∀ i : ι, IsHolOfWeight ε o u (f i)) :
    IsHolOfWeight ε o u fun g : Φ → USign ε ↦ ∑ i ∈ T, c i * f i g := by
  -- the same linear combination of the extensions `f' i` of the `f i` is an extension
  choose f' hf' using hf
  refine ⟨∑ i ∈ T, c i • f' i, fun g b hb_borel hb_mem ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_sum T fun i _ ↦ (hf' i g b hb_borel hb_mem).left.const_smul
  · simp [Finset.sum_apply, (hf' _ g b hb_borel hb_mem).right, mul_sum, mul_left_comm]

/-- For an injective order `o`, the product of holomorphic functions of weights `u` and `v` is
holomorphic of weight `u + v`. Here `New.IsHolOfWeight ε o u F` says that some `F'` is analytic at
every product `h * b`, with each `b τ` invertible and upper triangular for `o`, block diagonal for
optional signs `ε'` (by default `1`, no condition), and equals `(∏ τ, diagChar (u τ) (b τ)) * F h`
there, where `diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsHolOfWeight.mul {Φ : Type} [Fintype Φ] {u v : Φ → n → ℤ} {F G : (Φ → USign ε) → ℂ}
    (ho : o.Injective) (hF : IsHolOfWeight ε o u F) (hG : IsHolOfWeight ε o v G) :
    IsHolOfWeight ε o (u + v) (F * G) := by
  -- multiply the extensions; `diagChar · b` is multiplicative, as `b` has nonzero diagonal
  obtain ⟨F', hF'⟩ := hF
  obtain ⟨G', hG'⟩ := hG
  refine ⟨F' * G', fun h b hb_borel hb_mem ↦ ?_⟩
  obtain ⟨hF_an, hF_eq⟩ := hF' h b hb_borel hb_mem
  obtain ⟨hG_an, hG_eq⟩ := hG' h b hb_borel hb_mem
  refine ⟨hF_an.mul hG_an, ?_⟩
  have h_char (τ : Φ) :
      diagChar ((u + v) τ) (b τ) = diagChar (u τ) (b τ) * diagChar (v τ) (b τ) :=
    diagChar_add _ _ ((hb_borel τ).diag_ne_zero ho)
  simp_rw [Pi.mul_apply, hF_eq, hG_eq, h_char, prod_mul_distrib]
  ring

end MinorEquivariance

end New
