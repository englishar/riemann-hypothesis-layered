module

public import Strip.New.Strip.Cover.HAsubF
public import Strip.New.Strip.Cover.FibreVol

set_option autoImplicit false

/-! # (MB) The Frobenius fibre lemma

For the Frobenius shifted ball `shiftedBallF α R σ` (`σ` skew-Hermitian, any central shift), the
`u(q)`-fibre through `y` is, after the unit-Jacobian shear `fibreShear (𝒴 y) (𝒮 y − α⁻¹σα⁻ᴴ)` and
`leviParams α⁻¹`, the Frobenius parameter ball `unipBallF R`; hence
`∫ 1_A(u y) dbesselHaar₀ ≤ |det α⁻¹|^{2k+2ϱ}·vol(unipBallF R)` (`lintegral_besselHaar₀_fibre_le_F`).
-/

@[expose] public section

open MeasureTheory ENNReal Matrix Fintype Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape

variable {𝔰 : Shape}

/-- The Frobenius parameter ball: `|Y|_F ≤ R`, `‖skew S‖ ≤ R²`. -/
def unipBallF (𝔰 : Shape) (R : ℝ) : Set 𝔰.UnipotentParams :=
  {q | √(New.ShearHaar.frobSq q.1) ≤ R ∧ ‖skewOfReal q.2‖ ≤ R ^ 2}

lemma measurableSet_unipBallF (R : ℝ) : MeasurableSet (unipBallF 𝔰 R) := by
  have h1 : Continuous fun Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ ↦ √(New.ShearHaar.frobSq Y) := by
    unfold New.ShearHaar.frobSq
    exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).comp continuous_id).norm.pow 2).sqrt
  refine (IsClosed.inter (isClosed_le (h1.comp continuous_fst) continuous_const)
    (isClosed_le (continuous_norm.comp
      ((skewOfReal (n := Fin 𝔰.ϱ)).continuous_of_finiteDimensional.comp continuous_snd))
      continuous_const)).measurableSet

lemma measurable_leviParams' (α : GL (Fin 𝔰.ϱ) ℂ) :
    Measurable fun q : 𝔰.UnipotentParams => leviParams α q := by
  have : (fun q : 𝔰.UnipotentParams => leviParams α q) =
      Prod.map (leviParams₁ α) (leviParams₂ α) := by
    funext q; rw [leviParams_eq]; rfl
  rw [this]
  exact (leviParams₁ α).continuous_of_finiteDimensional.measurable.prodMap
    (leviParams₂ α).continuous_of_finiteDimensional.measurable

/-- **Frobenius fibre volume**: `∫ 1[unipBallF R](leviParams α⁻¹ (shear q)) = |det α⁻¹|^{…}·vol`. -/
theorem lintegral_fibre_indicatorF (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (Y₀ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ)
    (S₀ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    ∫⁻ q, (unipBallF 𝔰 R).indicator 1 (leviParams α⁻¹ (fibreShear Y₀ S₀ q)) =
      ENNReal.ofReal (‖(((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^
        (2 * 𝔰.k + 2 * 𝔰.ϱ)) * volume (unipBallF 𝔰 R) := by
  have hF : Measurable fun q : 𝔰.UnipotentParams =>
      (unipBallF 𝔰 R).indicator (1 : 𝔰.UnipotentParams → ℝ≥0∞) q :=
    measurable_one.indicator (measurableSet_unipBallF R)
  have hL : Measurable fun q : 𝔰.UnipotentParams =>
      (unipBallF 𝔰 R).indicator (1 : 𝔰.UnipotentParams → ℝ≥0∞) (leviParams α⁻¹ q) :=
    hF.comp (measurable_leviParams' α⁻¹)
  exact (lintegral_fibreShear Y₀ S₀ hL).trans ((lintegral_leviParams hF α⁻¹).trans
    (by rw [lintegral_indicator_one (measurableSet_unipBallF R)]))

/-- The fibre of `shiftedBallF` is the sheared Frobenius ball. -/
lemma unip_mul_mem_shiftedBallF_iff (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ)
    {σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hσ : σᴴ = -σ) (y : 𝔰.G₁) (q : 𝔰.UnipotentParams) :
    unipotentOf q * y ∈ shiftedBallF α R σ ↔
      leviParams α⁻¹ (fibreShear (canonY y) (canonS y -
        ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * σ *
          ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ) q) ∈ unipBallF 𝔰 R := by
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  set Ai := ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  have h1 : A * Ai = 1 := GL_mul_inv α
  have h2 : Aiᴴ * Aᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
  have hS₀ : (canonS y - Ai * σ * Aiᴴ)ᴴ = -(canonS y - Ai * σ * Aiᴴ) := by
    rw [conjTranspose_sub, canonS_conjTranspose, conjTranspose_mul, conjTranspose_mul, hσ,
      conjTranspose_conjTranspose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
  have eS : A * (canonS y - Ai * σ * Aiᴴ - skewM (canonY y * q.1ᴴ) - skewOfReal q.2) * Aᴴ =
      A * canonS (unipotentOf q * y) * Aᴴ - σ := by
    rw [canonS_unip_mul]
    have : A * (Ai * σ * Aiᴴ) * Aᴴ = σ := by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, this]; abel
  have hY : (leviParams α⁻¹ (fibreShear (canonY y) (canonS y - Ai * σ * Aiᴴ) q)).1 =
      A * (canonY y + q.1) := by
    simp only [leviParams, inv_inv, fibreShear]; rfl
  have hSk : skewOfReal (leviParams α⁻¹ (fibreShear (canonY y) (canonS y - Ai * σ * Aiᴴ) q)).2 =
      -(A * canonS (unipotentOf q * y) * Aᴴ - σ) := by
    rw [skewOfReal_leviParams, inv_inv, skewOfReal_fibreShear hS₀, ← eS]
    simp only [Matrix.mul_neg, Matrix.neg_mul]
    rfl
  simp only [shiftedBallF, unipBallF, Set.mem_ofPred_eq]
  rw [hY, hSk, norm_neg, canonY_unip_mul]

/-- **The `h_fibre` input, Frobenius `Y` and any skew central shift `σ`.** -/
theorem lintegral_besselHaar₀_fibre_le_F (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ)
    {σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hσ : σᴴ = -σ) {A : Set 𝔰.G₁}
    (hA : A ⊆ shiftedBallF α R σ) (y : 𝔰.G₁) :
    ∫⁻ u : besselU0 (T := 𝔰.middleGram (1 : ℂ)), A.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤
      ENNReal.ofReal (‖(((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^
        (2 * 𝔰.k + 2 * 𝔰.ϱ)) * volume (unipBallF 𝔰 R) := by
  rw [← lintegral_fibre_indicatorF α R (canonY y) (canonS y -
    ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * σ *
      ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ), Shape.besselHaar₀]
  refine (lintegral_map_le _ (continuous_unipotentOf.subtype_mk _).measurable.aemeasurable).trans ?_
  refine lintegral_mono fun q => ?_
  by_cases h : (unipotentOf q * y) ∈ A
  · have h'' := (unip_mul_mem_shiftedBallF_iff α R hσ y q).1 (hA h)
    simp only [Set.indicator_of_mem h'', Pi.one_apply]
    unfold Set.indicator; split_ifs <;> simp
  · simp only [Set.indicator_of_notMem (show ¬ ((⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩ :
      besselU0 (T := 𝔰.middleGram (1 : ℂ))) : 𝔰.G₁) * y ∈ A from h)]
    simp

end New.Strip34.Cover
