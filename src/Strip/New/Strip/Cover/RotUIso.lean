module

public import Strip.New.Strip.Cover.SmoothOmega

set_option autoImplicit false

/-! # `R_U` as a linear isometry equivalence; the node change of variables

* `rotUIso hU hU'`: `R_U` as `AhatE D ≃ₗᵢ[ℝ] AhatE D` for `U` unitary.
* **`integral_comp_rotU`**: `∫ f (R_U r) dr = ∫ f r dr` (Lebesgue is `R_U`-invariant).
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {P : Parameters} {D : Data P}

lemma frobMat_smul (c : ℝ) (r : AhatE D) : frobMat D (c • r) = (c : ℂ) • frobMat D r := by
  have : c • r = frobL D ((c : ℂ) • frobMat D r) := by
    rw [show ((c : ℂ) • frobMat D r) = c • frobMat D r by ext i j; simp [Complex.real_smul],
      map_smul, frobL_frobMat]
  rw [this, frobMat_frobL]

end New.Strip34.Cover
