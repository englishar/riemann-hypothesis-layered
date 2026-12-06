module

public import Strip.New.Strip.Cover.ChartBall
public import Strip.New.Strip.Cover.TubeGram

set_option autoImplicit false

/-! # (MB) hAsub (b): left multiplication by `embedH` preserves the level tube

`phiE`, `gammaStar` are unchanged by `z ↦ embedH h * z` and `nX` picks up `h⁻¹` on the right, so
`canonY (embedH h * z) = canonY z * h⁻¹` and `canonS (embedH h * z) = canonS z`. Since `h⁻¹` is
unitary, the shifted ball (hence the level tube) is preserved.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

lemma val_embedH_mul_inv (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    ((embedH h * z)⁻¹).val.val = (z⁻¹).val.val * (embedH h⁻¹ : 𝔰.G₁).val.val := by
  rw [_root_.mul_inv_rev, embedH_inv']; rfl

lemma phiE_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    phiE (embedH h * z) = phiE z := by
  rw [phiE, val_embedH_mul_inv, Matrix.mul_assoc, embedH_mul_isotropicCols']; rfl

lemma gammaStar_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    gammaStar (embedH h * z) = gammaStar z := by
  rw [gammaStar, val_embedH_mul_inv, Matrix.mul_assoc, embedH_mul_dualCols']; rfl

lemma nX_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    nX (embedH h * z) = nX z * (h⁻¹).val.val := by
  rw [nX, val_embedH_mul_inv, Matrix.mul_assoc, embedH_mul_definiteCols, ← Matrix.mul_assoc]; rfl

lemma canonY_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    canonY (embedH h * z) = canonY z * (h⁻¹).val.val := by
  rw [canonY, canonY, phiE_embedH_mul, nX_embedH_mul, Matrix.neg_mul, Matrix.mul_assoc _ (nX z)]

lemma canonS_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    canonS (embedH h * z) = canonS z := by
  rw [canonS, canonS, phiGramInv, phiGramInv, phiE_embedH_mul, gammaStar_embedH_mul]

end New.Strip34.Cover
