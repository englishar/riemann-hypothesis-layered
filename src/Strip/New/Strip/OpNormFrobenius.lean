module

public import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false

/-!
# The operator norm of a complex matrix is at most its Frobenius norm

`New.opNorm_le_sqrt_sum`: `‖X‖ ≤ √(∑ i, ∑ j, ‖X i j‖²)` for the `L²` operator norm.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix Norms.L2Operator

variable {ι 𝔞 : Type} [Fintype ι] [Fintype 𝔞] [DecidableEq 𝔞]

/-- The operator norm is at most the Frobenius norm. -/
theorem opNorm_le_sqrt_sum (X : Matrix ι 𝔞 ℂ) : ‖X‖ ≤ √(∑ i, ∑ j, ‖X i j‖ ^ 2) := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h_app : ((toEuclideanLin.trans LinearMap.toContinuousLinearMap X) v) i =
      ∑ j, X i j * v j := by
    change (X *ᵥ v.ofLp) i = _
    simp [mulVec, dotProduct]
  rw [h_app]
  calc ‖∑ j, X i j * v j‖ ^ 2 ≤ (∑ j, ‖X i j‖ * ‖v j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (by simp)
    _ ≤ (∑ j, ‖X i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end New
