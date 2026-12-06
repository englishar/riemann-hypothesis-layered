module

public import Strip.New.Strip.Cover.LiftHypP

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Merge, item 3: the shift at the slice base and what `base_le` measures

With `γ = s₀ γ_Z k₀` (`SliceBase.eq`), the shift `t x := k₀⁻¹·k⁻¹(x)` satisfies `shift_eq` at
`Z₀ = B.Z`, `s = s₀` (`sliceShift_eq`), is measurable and fixer-valued. The `base_le` element is
then `k₀ t(x)⁻¹ k₀⁻¹ = k₀·(v·h)` (`conj_sliceShift_inv`): `base_le` bounds `fcY`/`fcC` of the
**k₀-translate** of the fixer coordinate, so a base with `base_le` is the k₀⁻¹-translate of xi's ball. -/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Matrix

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-! ### `base_le` by construction on the twisted base (decision) -/

section Gen
variable {𝔰 : Shape}

/-- `Eᴴ u(q) D = H_q`. -/
lemma iso_unip_dual (q : 𝔰.UnipotentParams) :
    (𝔰.isotropicCols)ᴴ * (unipotentOf q).val.val * 𝔰.dualCols = unipotentH q := by
  rw [val_unipotentOf_coe]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_one, isotropicCols_dualCols, definiteCols_dualCols, dualCols_gram,
    Matrix.mul_zero, add_zero, sub_zero, unipotentH]
  simp only [← Matrix.mul_assoc, conjTranspose_isotropicCols_mul_self, Matrix.one_mul,
    isotropicCols_definiteCols, Matrix.zero_mul, zero_sub, zero_add, sub_zero, add_zero]

/-- The `C`-column of `u(q)·h` is `H_q`. -/
lemma fcC_unip_embedH (q : 𝔰.UnipotentParams) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (𝔰.isotropicCols)ᴴ * ((unipotentOf q : 𝔰.G₁) * embedH h).val.val * 𝔰.dualCols =
      unipotentH q := by
  have e : ((unipotentOf q : 𝔰.G₁) * embedH h).val.val =
      (unipotentOf q).val.val * (embedH h : 𝔰.G₁).val.val := rfl
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : (embedH h : 𝔰.G₁).val.val * 𝔰.dualCols = 𝔰.dualCols := embedH_mul_dualCols' h
  rw [h2, ← Matrix.mul_assoc, iso_unip_dual]

end Gen

section FcY
variable {𝔰 : Shape}

/-- `Eᴴ u(q) X = q.1`. -/
lemma iso_unip_def (q : 𝔰.UnipotentParams) :
    (𝔰.isotropicCols)ᴴ * (unipotentOf q).val.val * 𝔰.definiteCols = q.1 := by
  rw [val_unipotentOf_coe]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_one, isotropicCols_definiteCols, definiteCols_gram, dualCols_definiteCols,
    Matrix.mul_zero, add_zero, sub_zero]
  simp only [← Matrix.mul_assoc, conjTranspose_isotropicCols_mul_self, Matrix.one_mul,
    isotropicCols_definiteCols, Matrix.zero_mul, zero_sub, zero_add, sub_zero, add_zero]

/-- The `Y`-column of `u(q)·h` is `q.1·h`. -/
lemma fcY_unip_embedH (q : 𝔰.UnipotentParams) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (𝔰.isotropicCols)ᴴ * ((unipotentOf q : 𝔰.G₁) * embedH h).val.val * 𝔰.definiteCols =
      q.1 * h.val.val := by
  have e : ((unipotentOf q : 𝔰.G₁) * embedH h).val.val =
      (unipotentOf q).val.val * (embedH h : 𝔰.G₁).val.val := rfl
  rw [e, Matrix.mul_assoc, Matrix.mul_assoc, embedH_mul_definiteCols, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, iso_unip_def]

end FcY

/-! ### Generic in the fixer element (`k₀ := kTw B`, `t x = k₀⁻¹·fixerShift x`) -/

end New.Strip34.Cover
