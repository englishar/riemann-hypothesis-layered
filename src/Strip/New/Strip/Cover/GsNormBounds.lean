module

public import Strip.New.Strip.Cover.SliceBaseBounds

set_option autoImplicit false

/-! # Polynomial bounds for the Gram–Schmidt factors

* `gsMat_inv_eq`, **`norm_gsMat_inv_le`**: `(gsMat Z)⁻¹ = κᴴ·diag(a)⁻¹`, so `‖(gsMat Z)⁻¹‖ ≤ M`
  whenever every `a_j⁻¹ ≤ M`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

lemma det_gsMat' (Z : D.shape.FrameMatrix) : (gsMat Z).det = Z.det := by
  have h := congrArg Matrix.det (eq_gsL_mul_gsMat Z)
  rw [Matrix.det_mul, det_gsL, one_mul] at h
  exact h.symm

/-- `∏ a_j = ‖det Z‖`. -/
lemma prod_baseA_eq {Z : D.shape.FrameMatrix} (hZ : Z ∈ D.shape.openCell) :
    ∏ j, baseA Z j = ‖Z.det‖ := by
  have hpos := baseA_pos hZ
  have h := congrArg Matrix.det (gsMat_mul_conjTranspose' Z)
  rw [Matrix.det_mul, det_conjTranspose, det_diagonal, det_gsMat'] at h
  have h2 : ‖Z.det‖ ^ 2 = (∏ j, baseA Z j) ^ 2 := by
    rw [← Finset.prod_pow]
    have h3 : ((‖Z.det‖ ^ 2 : ℝ) : ℂ) = ((∏ j, baseA Z j ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.ofReal_prod]; exact h
    exact_mod_cast h3
  exact (pow_left_inj₀ (Finset.prod_nonneg fun j _ ↦ (hpos j).le) (norm_nonneg _)
    two_ne_zero).1 h2.symm

end New.Strip34.Cover
