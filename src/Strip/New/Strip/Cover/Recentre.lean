module

public import Strip.New.Strip.Cover.NodeSplit

set_option autoImplicit false

/-! # The recentred phase

Column cocycle of the explicit fixer columns: `fcH (g f) = fcH g · fcH f`,
`fcB (g f) = fcB g + fcH g · fcB f` (`fcB_mul`). With `v := recentreU A = u(−A, 0)`
(`fcH v = 1`, `fcY v = −A`, `fcB v = Aᴴ`), the recentred fixer `f̃ = v⁻¹ f v` has `fcH f̃ = fcH f`
and **`fcB f̃ = fcB f + (fcH f − 1)Aᴴ`** (`fcB_recentre`). This is exactly the `C`-part of the node
offset (`lam_hatY_fixer_split`), so the chart's `−β(𝒴 + A, B̃)` cancels the `ω` cross term
(**`recentred_phase_cancel`**).
-/

@[expose] public section

noncomputable section
open Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape}

lemma val_mul_G₁ (g f : 𝔰.G₁) : (g * f).val.val = g.val.val * f.val.val := rfl

theorem fcH_mul {g f : 𝔰.G₁} (hg : g ∈ besselFixer) (hf : f ∈ besselFixer) :
    fcH (g * f) = fcH g * fcH f := by
  obtain ⟨-, -, hEg, hXg, -⟩ := fixerCols_spec hg
  obtain ⟨-, -, hEf, hXf, -⟩ := fixerCols_spec hf
  rw [fcH, val_mul_G₁, Matrix.mul_assoc, Matrix.mul_assoc, hXf, Matrix.mul_add,
    ← Matrix.mul_assoc g.val.val, hXg, ← Matrix.mul_assoc g.val.val, hEg]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, XX, XE, Matrix.one_mul,
    Matrix.zero_mul, add_zero]

/-- **The `B`-cocycle** `B_{gf} = B_g + H_g B_f`. -/
theorem fcB_mul {g f : 𝔰.G₁} (hg : g ∈ besselFixer) (hf : f ∈ besselFixer) :
    fcB (g * f) = fcB g + fcH g * fcB f := by
  obtain ⟨-, -, hEg, hXg, hDg⟩ := fixerCols_spec hg
  obtain ⟨-, -, hEf, hXf, hDf⟩ := fixerCols_spec hf
  rw [fcB, val_mul_G₁, Matrix.mul_assoc, Matrix.mul_assoc, hDf]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc g.val.val, hDg, hXg, hEg]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, XX, XE, XD, Matrix.one_mul,
    Matrix.zero_mul, add_zero, zero_add]

lemma fcH_one : fcH (1 : 𝔰.G₁) = 1 := by
  rw [fcH, show (1 : 𝔰.G₁).val.val = 1 from rfl, Matrix.mul_one, XX]
lemma fcB_one : fcB (1 : 𝔰.G₁) = 0 := by
  rw [fcB, show (1 : 𝔰.G₁).val.val = 1 from rfl, Matrix.mul_one, XD]

/-- For `H_v = 1`: `B_{v⁻¹} = −B_v` and `H_{v⁻¹} = 1`. -/
lemma fcB_inv_of_fcH {v : 𝔰.G₁} (hv : v ∈ besselFixer) (hH : fcH v = 1) :
    fcB v⁻¹ = -fcB v ∧ fcH v⁻¹ = 1 := by
  have h1 := fcB_mul hv (inv_mem hv)
  have h2 := fcH_mul hv (inv_mem hv)
  rw [mul_inv_cancel, fcB_one, hH, Matrix.one_mul] at h1
  rw [mul_inv_cancel, fcH_one, hH, Matrix.one_mul] at h2
  exact ⟨by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1.symm, h2.symm⟩

/-- **Conjugation by an `H = 1` fixer**: `B(v⁻¹ f v) = B_f + (H_f − 1)B_v`, `H(v⁻¹ f v) = H_f`. -/
theorem fcB_conj {v f : 𝔰.G₁} (hv : v ∈ besselFixer) (hH : fcH v = 1) (hf : f ∈ besselFixer) :
    fcB (v⁻¹ * f * v) = fcB f + (fcH f - 1) * fcB v ∧ fcH (v⁻¹ * f * v) = fcH f := by
  obtain ⟨hBi, hHi⟩ := fcB_inv_of_fcH hv hH
  have hvi := inv_mem hv
  refine ⟨?_, ?_⟩
  · rw [fcB_mul (mul_mem hvi hf) hv, fcB_mul hvi hf, fcH_mul hvi hf, hBi, hHi, Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul]
    abel
  · rw [fcH_mul (mul_mem hvi hf) hv, fcH_mul hvi hf, hHi, hH, Matrix.one_mul, Matrix.mul_one]

/-- **The recentring element** `v = u(−A, 0) ∈ 𝖴⁰`. -/
def recentreU (A : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) : 𝔰.G₁ := unipotentOf (-A, 0)

lemma recentreU_mem (A : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) : recentreU A ∈ besselFixer :=
  mem_besselFixer_of_mem_besselU0 (unipotentOf_mem_besselU0 _)

lemma recentreU_cols (A : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) :
    fcH (recentreU A) = 1 ∧ fcY (recentreU A) = -A := by
  have hX := unipotentOf_mul_definiteCols (𝔰 := 𝔰) (-A, 0)
  refine ⟨?_, ?_⟩
  · rw [fcH, recentreU, Matrix.mul_assoc, hX]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, XX, XE, Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  · rw [fcY, recentreU, Matrix.mul_assoc, hX]
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, EX, EE, Matrix.one_mul, Matrix.zero_mul,
      zero_add]

/-- `B_v = Aᴴ` (`fixer_Y_eq` with `H = 1`). -/
lemma fcB_recentreU (A : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) : fcB (recentreU A) = Aᴴ := by
  have h := fixer_Y_eq (recentreU_mem A)
  obtain ⟨hH, hY⟩ := recentreU_cols A
  rw [hH, hY, conjTranspose_one, Matrix.mul_one, neg_inj] at h
  calc fcB (recentreU A) = ((fcB (recentreU A))ᴴ)ᴴ := (conjTranspose_conjTranspose _).symm
    _ = Aᴴ := by rw [← h]

/-- **The recentred fixer**: `B̃ = B +Aᴴ`, `H̃ = H`. -/
theorem fcB_recentre (A : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) {f : 𝔰.G₁} (hf : f ∈ besselFixer) :
    fcB ((recentreU A)⁻¹ * f * recentreU A) = fcB f + (fcH f - 1) * Aᴴ ∧
      fcH ((recentreU A)⁻¹ * f * recentreU A) = fcH f := by
  have := fcB_conj (recentreU_mem A) (recentreU_cols A).1 hf
  rwa [fcB_recentreU] at this

variable {P : Parameters} {D : Data P}

/-- The `C`-part of the node offset is `(B +Aᴴ)ᴴ`. -/
lemma nodeOffset_W_eq {f : 𝔰.G₁} (hf : f ∈ besselFixer) (A : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) :
    -(fcY f * (fcH f)ᴴ) + A * ((fcH f)ᴴ - 1) = (fcB f + (fcH f - 1) * Aᴴ)ᴴ := by
  rw [fixer_Y_eq hf, neg_neg, conjTranspose_add, conjTranspose_mul, conjTranspose_sub,
    conjTranspose_one, conjTranspose_conjTranspose]

end New.Strip34.Cover
