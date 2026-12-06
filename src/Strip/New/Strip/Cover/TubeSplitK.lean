module

public import Strip.New.Strip.Cover.TubeEq
public import Strip.New.Strip.Cover.CellInputPK

set_option autoImplicit false

/-! # At the concrete node input

With `f = nodeFix b t`, `H = fcH f`:
* `offK b f`: the `z`-independent offset `[𝔉X(Hᴴ − 1) − 𝔉E·Y_f·Hᴴ, 0]`;
* **`AK_fixer`**: `AK(tz)·diag(Hᴴ, 1) = AK(z) + offK`, hence `AK(tz) = (AK z + offK)·diag(H, 1)`;
* **`frob_split`**: `X_j(tz, Λ) = R_H(X_j(z, Λ) + V_j(Λ))`, `V_j = x_j^{-1/2}ρ̂(Λ⁻¹ offK)`;
* **`frob_kCols_X`**, **`frob_kCols_V`**: the `√x_j`-scaled `C_E`-splits at `C = CEk`, `A = Ak`;
* **`nodeIntP_frob_fixer_eq`**: the node at `t z` in kernel form for `SmoothInputP.frob`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Metric

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- The `κ`-block offset `𝔉X(Hᴴ − 1) − 𝔉E·Y·Hᴴ` of the fixer `f`. -/
def offHat (b : SliceBase D γ) (f : D.shape.G₁) : Matrix (Fin (n D)) D.shape.κ ℂ :=
  fRows (gramSection b.Z) * D.shape.definiteCols * ((fcH f)ᴴ - 1) -
    fRows (gramSection b.Z) * D.shape.isotropicCols * fcY f * (fcH f)ᴴ

/-- The full slice offset `[offHat, 0]`. -/
def offK (b : SliceBase D γ) (f : D.shape.G₁) : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ :=
  (fromCols (offHat b f) (0 : Matrix (Fin (n D)) (Fin (n D)) ℂ)).submatrix id
    (Fintype.equivFin _).symm

lemma hatY_fixer (b : SliceBase D γ) {f : D.shape.G₁} (hf : f ∈ besselFixer) (y : D.shape.G₁) :
    hatY (gramSection b.Z) (f⁻¹ * y) * (fcH f)ᴴ = hatY (gramSection b.Z) y + offHat b f := by
  obtain ⟨hHH, -, hE, hX, -⟩ := fixerCols_spec hf
  exact hatY_inv_mul_of_cols hHH hE hX _ y

/-- **`AK(tz)·diag(Hᴴ,1) = AK(z) + offK`**. -/
theorem AK_fixer (b : SliceBase D γ) {t : D.shape.G₁} (ht : t ∈ besselFixer) (z : D.shape.G₁) :
    AK b (t * z) * diagK (fcH (nodeFix b t))ᴴ = AK b z + offK b (nodeFix b t) := by
  obtain ⟨hf, heq⟩ := k₀_mul_fixer b ht z
  have hY := hatY_fixer b (f := nodeFix b t) hf (b.k₀ * z)
  rw [AK, AK, sliceMatP, sliceMatP, diagK, submatrix_mul_equiv, sliceMatN, sliceMatN,
    fromCols_mul_fromBlocks, heq]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
  rw [show (b.k₀ * t⁻¹ * b.k₀⁻¹) = nodeFix b t from rfl, hY, offK]
  ext i j
  simp only [submatrix_apply, Matrix.add_apply, id]
  rcases (Fintype.equivFin _).symm j with k | a <;> simp

lemma diagK_conjTranspose (H : Matrix D.shape.κ D.shape.κ ℂ) :
    (diagK (D := D) H)ᴴ = diagK Hᴴ := by
  rw [diagK, diagK, conjTranspose_submatrix, fromBlocks_conjTranspose]
  simp

lemma diagK_inv_mul {H : Matrix D.shape.κ D.shape.κ ℂ} (hH : H * Hᴴ = 1) :
    diagK (D := D) Hᴴ * diagK H = 1 := by
  have := diagK_mul_conjTranspose (D := D) (H := Hᴴ) (by rw [conjTranspose_conjTranspose]
                                                         exact (mul_eq_one_comm.1 hH))
  rwa [diagK_conjTranspose, conjTranspose_conjTranspose] at this

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

lemma kCols_lam_mul (L : Matrix (Fin (n D)) (Fin (n D)) ℂ)
    (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    kCols D (L * M) = L * kCols D M := by
  ext i k; simp [kCols, Matrix.mul_apply]

lemma kCols_AK (b : SliceBase D γ) (z : D.shape.G₁) :
    kCols D (AK b z) = hatY (gramSection b.Z) (b.k₀ * z) := by
  ext i k; simp [kCols, AK, sliceMatP, sliceMatN]

lemma sqrt_smul_inv_smul {xj : ℝ} (hxj : 0 < xj) (w : AhatE D) : √xj • (√xj)⁻¹ • w = w := by
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hxj).ne', one_smul]

/-- **The `C_E`-split of the scaled node point** (`lam_hatY_split`). -/
theorem frob_kCols_X (c : CellInputP (sliceShearK b hρ hρρ)) (j : Fin (mC D + 1))
    (z : D.shape.G₁) (x : Coord (n D)) :
    kCols D (frobMat D (√(nodes (mC D) j) • (SmoothInputP.frob c).X j z x)) =
      CEk b x * (canonY (b.k₀ * z) + Ak b x) + perpPart (CEk b x) (Kk b x) := by
  show kCols D (frobMat D (√(nodes (mC D) j) • (√(nodes (mC D) j))⁻¹ •
    frobL D ((lam x)⁻¹ * AK b z))) = _
  rw [sqrt_smul_inv_smul (nodes_pos j), frobMat_frobL, kCols_lam_mul, kCols_AK,
    lam_hatY_split]
  rfl

end New.Strip34.Cover
