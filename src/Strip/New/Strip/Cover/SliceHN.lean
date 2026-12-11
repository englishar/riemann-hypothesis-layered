module

public import Strip.New.Strip.Cover.LiftNetAssemble
public import Strip.New.Strip.Cover.TubeSlice
set_option linter.unusedSimpArgs false

set_option autoImplicit false

/-! # (H-N) at the tube slice point

`‖N(σ)‖² ≤ 1 + ρ²` for `σ = tubeSlicePt β y`, `y ∈ frameBox ρ` (`norm_movedX_tubeSlicePt_le`).
Proof: the Levi element fixes `x` and `z`, so `N(σ) = N(c)`, `ζ(σ) = ζ(c)` with `c` the canonical
centre; at a centre `canonY c = 0`, so `N(c) = N^⊥(c)`, and `‖N^⊥‖² ≤ 1 + ‖ζ‖²` (Lemma 1.0). This
is sharper than the target `ρ³R₁`. -/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape

variable {𝔰 : Shape}

/-! ### (H-σ): the tube point is `u·σ` with `u` in the chart ball -/

lemma unipotentOf_mul_neg (q : 𝔰.UnipotentParams) :
    unipotentOf q * unipotentOf (-q) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change (unipotentOf q).val.val * (unipotentOf (-q)).val.val = 1
  simp only [val_unipotentOf_coe, Prod.fst_neg, Prod.snd_neg, map_neg]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.one_mul, Matrix.mul_one]
  simp only [← Matrix.mul_assoc 𝔰.definiteColsᴴ, ← Matrix.mul_assoc 𝔰.dualColsᴴ,
    definiteCols_isotropicCols, definiteCols_gram, dualCols_isotropicCols, dualCols_definiteCols,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul]
  simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
    neg_neg, Matrix.mul_assoc, smul_neg]
  module

/-! ### The `P′` determinant factor at the slice point -/

end New.Strip34.Cover
