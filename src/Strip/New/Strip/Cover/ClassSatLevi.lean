module

public import Strip.New.Strip.Cover.ClassSatDet

set_option autoImplicit false

/-! # Theorem A.3 ingredients: the Levi-ball product law

* `exists_skewOfReal_eq`: every skew-hermitian matrix is `skewOfReal b` for a real `b`.
* `unipotentOf_mul_unipotentOf`: `n(a,b)·n(a',b') = n(a+a', b'')` with
  `sk b'' = sk b + sk b' − skewM(a a'ᴴ)`.
* `InLeviBall.mul`: `InLeviBall Q R₁ u → InLeviBall Q R₂ u' → InLeviBall Q (R₁+R₂) (u*u')`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape

variable {𝔰 : Shape}

lemma exists_skewOfReal_eq {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ)
    (hM : Mᴴ = -M) : ∃ b : Matrix m m ℝ, skewOfReal b = M :=
  ⟨New.skewCoords M, New.skewOfReal_skewCoords hM⟩

lemma unipotentOf_mul_unipotentOf (q q' : 𝔰.UnipotentParams) (b : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ)
    (hb : skewOfReal b = skewOfReal q.2 + skewOfReal q'.2 - skewM (q.1 * q'.1ᴴ)) :
    unipotentOf q * unipotentOf q' = unipotentOf (q.1 + q'.1, b) := by
  refine Subtype.ext (Units.ext ?_)
  change (unipotentOf q).val.val * (unipotentOf q').val.val = (unipotentOf (q.1 + q'.1, b)).val.val
  simp only [val_unipotentOf_coe, hb]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.one_mul, Matrix.mul_one]
  simp only [← Matrix.mul_assoc 𝔰.definiteColsᴴ, ← Matrix.mul_assoc 𝔰.dualColsᴴ,
    definiteCols_isotropicCols, definiteCols_gram, dualCols_isotropicCols, dualCols_definiteCols,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul]
  simp only [skewM, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_assoc]
  module

/-- **Levi-ball product law.** -/
theorem InLeviBall.mul {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁)
    (h2 : 0 ≤ R₂) {u u' : 𝔰.G₁} (hu : InLeviBall Q R₁ u) (hu' : InLeviBall Q R₂ u') :
    InLeviBall Q (R₁ + R₂) (u * u') := by
  obtain ⟨q, Y, S, rfl, hq1, hq2, hY, hS⟩ := hu
  obtain ⟨q', Y', S', rfl, hq1', hq2', hY', hS'⟩ := hu'
  set M := skewOfReal q'.2 + skewOfReal q.2 - skewM (q'.1 * q.1ᴴ)
  have hsk : ∀ c : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ, (skewOfReal c)ᴴ = -skewOfReal c :=
    fun c ↦ conjTranspose_skewOfReal (y := c)
  have hM : Mᴴ = -M := by
    simp only [M, conjTranspose_add, conjTranspose_sub, hsk, skewM, conjTranspose_smul,
      conjTranspose_conjTranspose]
    simp; abel_nf; module
  obtain ⟨b, hb⟩ := exists_skewOfReal_eq M hM
  refine ⟨(q'.1 + q.1, b), Y' + Y, S' + S - skewM (Y' * Yᴴ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← _root_.mul_inv_rev, unipotentOf_mul_unipotentOf q' q b hb]
  · simp [hq1, hq1', Matrix.mul_add]
  · simp only [hb, M, hq1, hq1', hq2, hq2', conjTranspose_mul, Matrix.mul_assoc,
      ← skewM_conj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [show Q * (Y' * (Yᴴ * Qᴴ)) = Q * (Y' * Yᴴ) * Qᴴ by simp only [Matrix.mul_assoc],
      skewM_conj, Matrix.mul_assoc]
  · exact (norm_add_le _ _).trans (by linarith)
  · have hc : ‖skewM (Y' * Yᴴ)‖ ≤ R₂ * R₁ :=
      (norm_skewM_le _).trans ((Matrix.l2_opNorm_mul Y' Yᴴ).trans (by
        rw [l2_opNorm_conjTranspose]
        exact mul_le_mul hY' hY (norm_nonneg _) h2))
    calc ‖S' + S - skewM (Y' * Yᴴ)‖ ≤ ‖S'‖ + ‖S‖ + ‖skewM (Y' * Yᴴ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ R₂ ^ 2 + R₁ ^ 2 + R₂ * R₁ := by gcongr
      _ ≤ (R₁ + R₂) ^ 2 := by nlinarith

end New.Strip34.Cover
