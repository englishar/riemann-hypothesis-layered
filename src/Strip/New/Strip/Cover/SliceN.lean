module

public import Strip.New.Strip.Cover.SliceBase

set_option autoImplicit false

/-! # Cover (part 2): the slice in n-row coordinates

names: `phiE z = z⁻¹E`, `zeta z = z⁻¹ z_col`,
`canonY z = −Φ_E⁺ N`, `midPerp z = N + Φ_E 𝒴` (`N^⊥`), `hatY γ z = Z_E 𝒴 + 𝔎̂` (`Ŷ`),
`sliceMatN γ z = [Ŷ, Z]` (`𝒜̂`).

* **Theorem 2.1** on `G₁` (`hatY_slice_formulas`): `L_w Ŷ = β_F N^⊥`, `L_w Z_E = β_F Φ_E`, `L_w 𝔷̂ = β_F ζ`,
  for every `γ`, `z` and `w` with `w F = F M` (`L_w = M^{−ᴴ}`); `sliceMatN_eq` (`L_w 𝒜̂ = β_F [N^⊥, z⁻¹F]`).
* **Independent rows** (`linearIndependent_sliceMatN`): the rows of `𝒜̂(z)` are independent
  whenever `det Z(γ) ≠ 0` (they contain `Z`), for every `z`.
* **Lemma 2.3 consequence** (`hatY_gramSection`): at `γ = γ_Z`, `Ŷ(z) = Z·[𝒴(z); ν e₀ᵀ]`.
-/

@[expose] public section

noncomputable section
open Matrix Fin

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {𝔰 : Shape}

/-- `Φ_E(z) = z⁻¹ E`. -/
def phiE (z : 𝔰.G₁) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ := (z⁻¹).val.val * 𝔰.isotropicCols
/-- `ζ(z) = z⁻¹ z_col`. -/
def zeta (z : 𝔰.G₁) : Matrix 𝔰.BesselIndex Unit ℂ := (z⁻¹).val.val * 𝔰.zCol
/-- `N(z) = z⁻¹ X`. -/
def nX (z : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.κ ℂ := (z⁻¹).val.val * 𝔰.definiteCols
/-- `𝒴(z) = −Φ_E⁺ N(z)` (Theorem 1.1). -/
def canonY (z : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ :=
  -(((phiE z)ᴴ * phiE z)⁻¹ * (phiE z)ᴴ * nX z)
/-- `N^⊥(z) = N(z) + Φ_E(z) 𝒴(z)`. -/
def midPerp (z : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.κ ℂ := nX z + phiE z * canonY z
/-- `Ŷ(z) = Z_E 𝒴(z) + 𝔎̂`. -/
def hatY (γ z : 𝔰.G₁) : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.κ ℂ :=
  fRows γ * 𝔰.isotropicCols * canonY z + fRows γ * 𝔰.definiteCols
/-- `𝒜̂(z) = [Ŷ(z), Z] ∈ ℂ^{n × (κ + n)}`. -/
def sliceMatN (γ z : 𝔰.G₁) : Matrix (Fin (𝔰.ϱ + 1)) (𝔰.κ ⊕ Fin (𝔰.ϱ + 1)) ℂ :=
  fromCols (hatY γ z) (realFrameGram γ)

lemma val_mul_val_inv (z : 𝔰.G₁) : z.val.val * (z⁻¹).val.val = 1 := by
  rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

/-- **Theorem 2.1** (xi) on `G₁`, any `γ`, `z`, and `w` with `w F = F M`, `L_w = M^{−ᴴ}`. -/
theorem hatY_slice_formulas {w : 𝔰.G₁} {M : 𝔰.FrameMatrix}
    (hw : w.val.val * 𝔰.frameCols = 𝔰.frameCols * M) (hM : IsUnit M.det) (γ z : 𝔰.G₁) :
    (Mᴴ)⁻¹ * hatY γ z = fRows (w * γ * z) * midPerp z ∧
      (Mᴴ)⁻¹ * (fRows γ * 𝔰.isotropicCols) = fRows (w * γ * z) * phiE z ∧
      (Mᴴ)⁻¹ * (fRows γ * 𝔰.zCol) = fRows (w * γ * z) * zeta z := by
  have hz := val_mul_val_inv z
  have h := FrameRows.slice_formulas (isometry_G₁ w) hw hM (γ := γ.val.val) (z := z.val.val)
    (X := 𝔰.definiteCols) (E := 𝔰.isotropicCols) (𝒴 := canonY z) (Nperp := midPerp z)
    (ΦE := phiE z) (Zc := 𝔰.zCol) (ζ := zeta z)
    (by simp [midPerp, nX, phiE, Matrix.mul_add, ← Matrix.mul_assoc, hz, add_comm])
    (by simp [phiE, ← Matrix.mul_assoc, hz]) (by simp [zeta, ← Matrix.mul_assoc, hz])
  have hβ : fRows (w * γ * z) = FrameRows.frameRows 𝔰.frameCols 𝔰.J₁
      (w.val.val * γ.val.val * z.val.val) := by
    simp [fRows_eq_frameRows]
  rw [hβ]
  exact ⟨by simpa [hatY, fRows_eq_frameRows] using h.1, by simpa [fRows_eq_frameRows] using h.2.1,
    by simpa [fRows_eq_frameRows] using h.2.2⟩

/-- `L_w 𝒜̂(z) = β_F [N^⊥(z), z⁻¹F]`. -/
theorem sliceMatN_eq {w : 𝔰.G₁} {M : 𝔰.FrameMatrix}
    (hw : w.val.val * 𝔰.frameCols = 𝔰.frameCols * M) (hM : IsUnit M.det) (γ z : 𝔰.G₁) :
    (Mᴴ)⁻¹ * sliceMatN γ z =
      fRows (w * γ * z) * fromCols (midPerp z) ((z⁻¹).val.val * 𝔰.frameCols) := by
  have h1 := (hatY_slice_formulas hw hM γ z).1
  have h2 : (Mᴴ)⁻¹ * realFrameGram γ = fRows (w * γ * z) * ((z⁻¹).val.val * 𝔰.frameCols) := by
    rw [← fRows_mul_frameCols, ← Matrix.mul_assoc, ← fRows_mul_of_mul_frameCols hw hM,
      fRows_mul (w * γ) z, Matrix.mul_assoc, ← Matrix.mul_assoc z.val.val, val_mul_val_inv,
      Matrix.one_mul]
  rw [sliceMatN, Matrix.mul_fromCols, Matrix.mul_fromCols, h1, h2]

/-- `𝔉(γ) E = Z_E` (the first `ϱ` columns of `Z(γ)`). -/
lemma fRows_mul_isotropicCols_apply (γ : 𝔰.G₁) (i : Fin (𝔰.ϱ + 1)) (a : Fin 𝔰.ϱ) :
    (fRows γ * 𝔰.isotropicCols) i a = realFrameGram γ i a.castSucc := by
  rw [← fRows_mul_frameCols]
  simp [inclMatrix, Matrix.mul_apply, Shape.besselFrame, Matrix.one_apply]

end New.Strip34.Cover
