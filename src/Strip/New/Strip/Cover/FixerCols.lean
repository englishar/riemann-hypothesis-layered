module

public import Strip.New.Strip.Cover.SliceK

set_option autoImplicit false

/-! # (route A, (A-ii)): explicit, continuous fixer columns

The columns `E, X, D` are standard basis columns, so the data `(H, Y, B, C)` of
`exists_fixerCols_of_mem_besselFixer` are submatrices of `f`:
`H = Xᴴ f X`, `Y = Eᴴ f X`, `B = Xᴴ f D`, `C = Eᴴ f D` (`fcH`, `fcY`, `fcB`, `fcC`).
**`fixerCols_spec`**: for `f ∈ besselFixer` these satisfy the column identities;
**`continuous_fcH`** etc.: they are continuous (hence measurable) in `f`.
-/

@[expose] public section

noncomputable section
open Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape}

lemma XX : 𝔰.definiteColsᴴ * 𝔰.definiteCols = 1 := conjTranspose_definiteCols_mul_self
lemma EE : 𝔰.isotropicColsᴴ * 𝔰.isotropicCols = 1 :=
  inclMatrix_gram_eq_one (fun i j h => by simpa using h)
lemma XE : 𝔰.definiteColsᴴ * 𝔰.isotropicCols = 0 :=
  inclMatrix_gram_eq_zero (fun i j => by simp [Shape.indexX₀])
lemma EX : 𝔰.isotropicColsᴴ * 𝔰.definiteCols = 0 :=
  inclMatrix_gram_eq_zero (fun i j => by simp [Shape.indexX₀])
lemma XD : 𝔰.definiteColsᴴ * 𝔰.dualCols = 0 :=
  inclMatrix_gram_eq_zero (fun i j => by simp [Shape.indexX₀, eStar])
lemma ED : 𝔰.isotropicColsᴴ * 𝔰.dualCols = 0 :=
  inclMatrix_gram_eq_zero (fun i j => by simp [eStar])

/-- `H = Xᴴ f X`. -/
def fcH (f : 𝔰.G₁) : Matrix 𝔰.κ 𝔰.κ ℂ := 𝔰.definiteColsᴴ * f.val.val * 𝔰.definiteCols
/-- `Y = Eᴴ f X`. -/
def fcY (f : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ := 𝔰.isotropicColsᴴ * f.val.val * 𝔰.definiteCols
/-- `B = Xᴴ f D`. -/
def fcB (f : 𝔰.G₁) : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ := 𝔰.definiteColsᴴ * f.val.val * 𝔰.dualCols
/-- `C = Eᴴ f D`. -/
def fcC (f : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := 𝔰.isotropicColsᴴ * f.val.val * 𝔰.dualCols

/-- **The explicit fixer columns satisfy Lemma 4.0's identities.** -/
theorem fixerCols_spec {f : 𝔰.G₁} (hf : f ∈ besselFixer) :
    (fcH f) * (fcH f)ᴴ = 1 ∧ (fcH f)ᴴ * fcH f = 1 ∧
      f.val.val * 𝔰.isotropicCols = 𝔰.isotropicCols ∧
      f.val.val * 𝔰.definiteCols = 𝔰.definiteCols * fcH f + 𝔰.isotropicCols * fcY f ∧
      f.val.val * 𝔰.dualCols = 𝔰.dualCols + 𝔰.definiteCols * fcB f + 𝔰.isotropicCols * fcC f := by
  obtain ⟨H, Hi, Y, B, C, hH, hH', hHu, hE, hX, hD⟩ := exists_fixerCols_of_mem_besselFixer hf
  have eH : fcH f = H := by
    rw [fcH, Matrix.mul_assoc, hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, XX, XE,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  have eY : fcY f = Y := by
    rw [fcY, Matrix.mul_assoc, hX, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, EX, EE,
      Matrix.one_mul, Matrix.zero_mul, zero_add]
  have eB : fcB f = B := by
    rw [fcB, Matrix.mul_assoc, hD, Matrix.mul_add, Matrix.mul_add, XD, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, XX, XE, Matrix.one_mul, Matrix.zero_mul,
      zero_add, add_zero]
  have eC : fcC f = C := by
    rw [fcC, Matrix.mul_assoc, hD, Matrix.mul_add, Matrix.mul_add, ED, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, EX, EE, Matrix.one_mul, Matrix.zero_mul,
      zero_add, zero_add]
  have hHi : Hi = Hᴴ := by
    calc Hi = (Hᴴ * H) * Hi := by rw [hHu, Matrix.one_mul]
      _ = Hᴴ := by rw [Matrix.mul_assoc, hH, Matrix.mul_one]
  refine ⟨?_, ?_, hE, ?_, ?_⟩
  · rw [eH, ← hHi, hH]
  · rw [eH, hHu]
  · rw [eH, eY, hX]
  · rw [eB, eC, hD]

lemma continuous_val_G₁ : Continuous fun f : 𝔰.G₁ => f.val.val :=
  Units.continuous_val.comp continuous_subtype_val

lemma continuous_fcH : Continuous (fcH (𝔰 := 𝔰)) := by
  unfold fcH; exact (continuous_const.matrix_mul continuous_val_G₁).matrix_mul continuous_const
lemma continuous_fcY : Continuous (fcY (𝔰 := 𝔰)) := by
  unfold fcY; exact (continuous_const.matrix_mul continuous_val_G₁).matrix_mul continuous_const
lemma continuous_fcB : Continuous (fcB (𝔰 := 𝔰)) := by
  unfold fcB; exact (continuous_const.matrix_mul continuous_val_G₁).matrix_mul continuous_const
lemma continuous_fcC : Continuous (fcC (𝔰 := 𝔰)) := by
  unfold fcC; exact (continuous_const.matrix_mul continuous_val_G₁).matrix_mul continuous_const

end New.Strip34.Cover
