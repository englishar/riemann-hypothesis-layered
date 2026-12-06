module

public import Strip.New.Strip.Cover.ClassCells

set_option autoImplicit false

/-! # The fixer in the class chart

A fixer-type element `f` acts on the frame columns by
`f E = E`, `f X = X H + E Y`, `f D = D + X B + E C` (for `f = u(Y_t, S_t)·h_t`:
`H = h_t`, `Y = Y_t h_t`-type, `B`, `C` from `unipotentOf_mul_dualCols`). Then:

* `canonY_inv_mul_of_cols`: `𝒴(f⁻¹ z) = 𝒴(z) H − Y`;
* `canonS_inv_mul_of_cols`: `𝒮(f⁻¹ z) = 𝒮(z) − skew(𝒴(z) B) + skew(C)`;
* `chartS_inv_mul_of_cols` (Lemma 4.0 (1) in the class chart):
  `S′_Q(f⁻¹ z) = S′_Q(z) + S′_f − β_Q(𝒴(z), B)`, with `S′_f = skewCoords(Q skew(C) Qᴴ)` depending on
  `f` only and `β_Q` the `𝒴`-bilinear term;
* `hatY_inv_mul_of_cols` (Lemma 4.0 (2)): `Ŷ(f⁻¹ z)·H⁻¹ = Ŷ(z) + A_f` with the offset
  `A_f = 𝔎̂ (H⁻¹ − 1) − Z_E Y H⁻¹` depending on `f` only (at `γ_Z`, `𝔎̂ = ν 𝔷 e₀ᵀ`, so
  `𝔎̂ H⁻¹ = ν𝔷θᵀ`).

The unipotent case (`H = 1`) recovers `canonY_unip_inv_mul` / `canonS_unip_inv_mul`.
-/

@[expose] public section

noncomputable section
open Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape} {f : 𝔰.G₁}

lemma phiE_inv_mul_of_cols (hE : f.val.val * 𝔰.isotropicCols = 𝔰.isotropicCols) (z : 𝔰.G₁) :
    phiE (f⁻¹ * z) = phiE z := by
  rw [phiE, val_inv_mul_inv, Matrix.mul_assoc, hE]; rfl

lemma nX_inv_mul_of_cols {H : Matrix 𝔰.κ 𝔰.κ ℂ} {Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ}
    (hX : f.val.val * 𝔰.definiteCols = 𝔰.definiteCols * H + 𝔰.isotropicCols * Y) (z : 𝔰.G₁) :
    nX (f⁻¹ * z) = nX z * H + phiE z * Y := by
  rw [nX, val_inv_mul_inv, Matrix.mul_assoc, hX, Matrix.mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]; rfl

lemma gammaStar_inv_mul_of_cols {B : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ} {C : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}
    (hD : f.val.val * 𝔰.dualCols = 𝔰.dualCols + 𝔰.definiteCols * B + 𝔰.isotropicCols * C)
    (z : 𝔰.G₁) :
    gammaStar (f⁻¹ * z) = gammaStar z + nX z * B + phiE z * C := by
  rw [gammaStar, val_inv_mul_inv, Matrix.mul_assoc, hD, Matrix.mul_add, Matrix.mul_add]
  simp only [← Matrix.mul_assoc]; rfl

/-- **Lemma 4.0 (1), `𝒴`**: `𝒴(f⁻¹ z) = 𝒴(z) H − Y`. -/
theorem canonY_inv_mul_of_cols {H : Matrix 𝔰.κ 𝔰.κ ℂ} {Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ}
    (hE : f.val.val * 𝔰.isotropicCols = 𝔰.isotropicCols)
    (hX : f.val.val * 𝔰.definiteCols = 𝔰.definiteCols * H + 𝔰.isotropicCols * Y) (z : 𝔰.G₁) :
    canonY (f⁻¹ * z) = canonY z * H - Y := by
  rw [canonY_eq, canonY_eq, phiGramInv, phiE_inv_mul_of_cols hE, ← phiGramInv,
    nX_inv_mul_of_cols hX, Matrix.mul_add, phiGramInv_mul_phiE_mul]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- **Lemma 4.0 (1), `𝒮`**: `𝒮(f⁻¹ z) = 𝒮(z) − skew(𝒴(z) B) + skew(C)`. -/
theorem canonS_inv_mul_of_cols {B : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ} {C : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}
    (hE : f.val.val * 𝔰.isotropicCols = 𝔰.isotropicCols)
    (hD : f.val.val * 𝔰.dualCols = 𝔰.dualCols + 𝔰.definiteCols * B + 𝔰.isotropicCols * C)
    (z : 𝔰.G₁) :
    canonS (f⁻¹ * z) = canonS z - skewM (canonY z * B) + skewM C := by
  have e : phiGramInv z * (phiE z)ᴴ * gammaStar (f⁻¹ * z) =
      phiGramInv z * (phiE z)ᴴ * gammaStar z - canonY z * B + C := by
    rw [gammaStar_inv_mul_of_cols hD, Matrix.mul_add, Matrix.mul_add, phiGramInv_mul_phiE_mul,
      canonY_eq, ← Matrix.mul_assoc, Matrix.neg_mul, sub_neg_eq_add]
  rw [canonS, canonS, phiGramInv, phiE_inv_mul_of_cols hE, ← phiGramInv, e, skewM_add,
    skewM_sub]

lemma skewCoords_add {ϱ : ℕ} (M N : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    skewCoords (M + N) = skewCoords M + skewCoords N := by
  funext p; simp only [skewCoords, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp

lemma skewCoords_neg {ϱ : ℕ} (M : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    skewCoords (-M) = -skewCoords M := by
  funext p; simp only [skewCoords, Pi.neg_apply, Matrix.neg_apply]; split_ifs <;> simp

lemma skewCoords_sub {ϱ : ℕ} (M N : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    skewCoords (M - N) = skewCoords M - skewCoords N := by
  rw [sub_eq_add_neg, skewCoords_add, skewCoords_neg, ← sub_eq_add_neg]

variable {P : Parameters} (D : Data P)

/-- The fixer's own chart shift `S′_f = skewCoords(Q skew(C) Qᴴ)` (depends on `f` only). -/
def fixerChartShift (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (C : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) : CellIdx D → ℝ :=
  skewCoords (Q * skewM C * Qᴴ)

/-- The `𝒴`-bilinear term `β_Q(𝒴, B) = skewCoords(Q skew(𝒴 B) Qᴴ)`. -/
def chartBilin (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (B : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ) :
    CellIdx D → ℝ :=
  skewCoords (Q * skewM (Y * B) * Qᴴ)

/-- **Lemma 4.0 (1) in the class chart**: `S′_Q(f⁻¹ z) = S′_Q(z) + S′_f − β_Q(𝒴(z), B)`. -/
theorem chartS_inv_mul_of_cols (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) {f : D.shape.G₁}
    {B : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ} {C : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ}
    (hE : f.val.val * D.shape.isotropicCols = D.shape.isotropicCols)
    (hD : f.val.val * D.shape.dualCols =
      D.shape.dualCols + D.shape.definiteCols * B + D.shape.isotropicCols * C)
    (z : D.shape.G₁) :
    chartS D Q (f⁻¹ * z) = chartS D Q z + fixerChartShift D Q C - chartBilin D Q (canonY z) B := by
  rw [chartS, canonS_inv_mul_of_cols hE hD, chartS, fixerChartShift, chartBilin,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, skewCoords_add,
    skewCoords_sub]
  abel

variable {D}

/-- **Lemma 4.0 (2)** (the slice rows): `Ŷ(f⁻¹ z)·H⁻¹ = Ŷ(z) + A_f`, with the offset
`A_f = 𝔎̂(H⁻¹ − 1) − Z_E Y H⁻¹` depending on `f` (and `γ`) only. -/
theorem hatY_inv_mul_of_cols {𝔰 : Shape} {f : 𝔰.G₁} {H Hi : Matrix 𝔰.κ 𝔰.κ ℂ}
    {Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ} (hH : H * Hi = 1)
    (hE : f.val.val * 𝔰.isotropicCols = 𝔰.isotropicCols)
    (hX : f.val.val * 𝔰.definiteCols = 𝔰.definiteCols * H + 𝔰.isotropicCols * Y)
    (γ z : 𝔰.G₁) :
    hatY γ (f⁻¹ * z) * Hi = hatY γ z +
      (fRows γ * 𝔰.definiteCols * (Hi - 1) - fRows γ * 𝔰.isotropicCols * Y * Hi) := by
  rw [hatY, hatY, canonY_inv_mul_of_cols hE hX, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_assoc (fRows γ * 𝔰.isotropicCols) (canonY z * H) Hi, Matrix.mul_assoc (canonY z),
    hH, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ Y Hi]
  abel

end New.Strip34.Cover
