module

public import Strip.New.Strip.SchurTheoremS
public import Strip.New.Strip.BallVolume

set_option autoImplicit false

/-!
# The spectral input of hypothesis (i)

* **Lemma 3.4 (1)** (`New.IsBesselFunction.schurLeOn_volume`, `New.schurLeOn_haarBall`):
  `μ(B_R)` is an `L²`-remainder constant at radius `R`, and `μ(B_R) ≤ (2nr)^{2n²} R^{2nr}`.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1000000

namespace New

open MeasureTheory Filter Topology Matrix Set
open scoped InnerProductSpace ENNReal
open Norms.L2Operator

/-- Cauchy–Schwarz for lower integrals. -/
lemma sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have h2 : (∫⁻ a, f a * g a ∂μ) ^ 2 ≤
      ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ a, g a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by
    simp only [Pi.mul_apply] at h; gcongr
  refine h2.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_two]

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {ε : 𝔰.BesselIndex → ℤˣ}
  [DiscreteSeries.UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-- The ball `B_R = {y ∈ G₁ : ‖y‖ ≤ R}` (operator norm of the matrix). -/
def haarBall (𝔰 : Shape) (R : ℝ) : Set 𝔰.G₁ :=
  {y | ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R}

lemma measurableSet_haarBall (R : ℝ) : MeasurableSet (haarBall 𝔰 R) :=
  by
  have hc : Continuous fun y : 𝔰.G₁ ↦ ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ :=
    continuous_norm.comp (Units.continuous_val.comp continuous_subtypeVal)
  exact (isClosed_le hc continuous_const).measurableSet

/-- Cauchy–Schwarz on a set `B` containing the support of `φ`, Tonelli, and right invariance of `ν`. -/
theorem IsBesselFunction.lintegral_convolve_sq_le {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) {B : Set 𝔰.G₁} (hB : MeasurableSet B) {φ : 𝔰.G₁ → ℂ}
    (hφ : Integrable φ) (hsupp : ∀ y, φ y ≠ 0 → y ∈ B) :
    ∫⁻ γ, ‖∫ y, φ y • F (γ * y)‖ₑ ^ 2 ∂besselQuotMeasure ≤
      volume B * (∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) * ∫⁻ y, ‖φ y‖ₑ ^ 2 := by
  set S : ℝ≥0∞ := ∫⁻ y, ‖φ y‖ₑ ^ 2
  set g : 𝔰.G₁ × 𝔰.G₁ → ℝ≥0∞ := fun p ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * ‖F (p.1 * p.2)‖ₑ ^ 2
  have hFm : Measurable fun p : 𝔰.G₁ × 𝔰.G₁ ↦ ‖F (p.1 * p.2)‖ₑ :=
    hF.stronglyMeasurable.measurable.eNorm.comp measurable_mul
  have hg : Measurable g :=
    (measurable_const.indicator (measurable_snd hB)).mul (hFm.pow_const 2)
  have key : ∀ γ : 𝔰.G₁, ‖∫ y, φ y • F (γ * y)‖ₑ ^ 2 ≤ S * ∫⁻ y, g (γ, y) := by
    intro γ
    have h1 : ‖∫ y, φ y • F (γ * y)‖ₑ ≤
        ∫⁻ y, ‖φ y‖ₑ * (B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * ‖F (γ * y)‖ₑ) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
      by_cases hy : φ y = 0
      · simp [hy]
      · rw [eNorm_smul, Set.indicator_of_mem (hsupp y hy), one_mul]
    have h2 : Measurable fun y ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * ‖F (γ * y)‖ₑ :=
      (measurable_const.indicator hB).mul (hF.stronglyMeasurable.measurable.eNorm.comp (measurable_const_mul γ))
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
    refine (sq_lintegral_mul_le volume hφ.aestronglyMeasurable.eNorm h2.aemeasurable).trans_eq ?_
    refine congrArg (S * ·) (lintegral_congr fun y ↦ ?_)
    by_cases hy : y ∈ B
    · simp [g, Set.indicator_of_mem hy]
    · simp [g, Set.indicator_of_notMem hy]
  have hmeas : Measurable fun γ : 𝔰.G₁ ↦ ∫⁻ y, g (γ, y) := hg.lintegral_prod_right'
  have hswap : ∫⁻ γ, (∫⁻ y, g (γ, y)) ∂besselQuotMeasure = ∫⁻ y, ∫⁻ γ, g (γ, y) ∂besselQuotMeasure :=
    lintegral_lintegral_swap hg.aemeasurable
  have hinner : ∀ y, ∫⁻ γ, g (γ, y) ∂besselQuotMeasure =
      B.indicator (fun _ ↦ ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) y := by
    intro y
    by_cases hy : y ∈ B
    · simp only [g, Set.indicator_of_mem hy, one_mul]; exact hF.lintegral_translate y
    · simp [g, Set.indicator_of_notMem hy]
  calc ∫⁻ γ, ‖∫ y, φ y • F (γ * y)‖ₑ ^ 2 ∂besselQuotMeasure
      ≤ ∫⁻ γ, S * (∫⁻ y, g (γ, y)) ∂besselQuotMeasure := lintegral_mono key
    _ = S * ∫⁻ y, B.indicator (fun _ ↦ ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) y := by
        rw [lintegral_const_mul _ hmeas, hswap, lintegral_congr hinner]
    _ = _ := by rw [lintegral_indicator_const hB, mul_comm, mul_comm (∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure)]

/-- **Lemma 3.4 (1)**, the volume bound: for a Bessel function `F`, `μ(B_R) ‖F‖²` is a Schur
constant on `B_R`: `‖T_φ F‖² ≤ μ(B_R) ‖φ‖₂² ‖F‖²` for `φ` supported in `B_R`. -/
theorem IsBesselFunction.schurLeOn_volume {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) (R : ℝ) :
    SchurLeOn R F (volume (haarBall 𝔰 R) * ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) :=
  fun _ hφ hsupp ↦ hF.lintegral_convolve_sq_le (measurableSet_haarBall R) hφ hsupp

/-- **Lemma 3.4 (1) with `haar_normBall_le`**: for `r ≥ 55`, `𝔑_vol(R) = (2nr)^{2n²} R^{2nr}` is an
`L²`-remainder constant at radius `R` (Definition 3.3) on `ℋ`. -/
theorem IsBesselL2.schurLeOn_vol {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (hr : 55 ≤ 𝔰.r) (R : ℝ) :
    SchurLeOn R F (ENNReal.ofReal (((2 * 𝔰.n * 𝔰.r : ℝ) ^ (2 * 𝔰.n ^ 2) * R ^ (2 * 𝔰.n * 𝔰.r)) *
      ‖toH F‖ ^ 2)) := by
  refine (hF.bessel.schurLeOn_volume R).mono le_rfl ?_
  rw [← ofReal_norm_toH_sq hF.memLp]
  refine (mul_le_mul' (BallVolume.haar_normBall_le 𝔰 hr R) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_mul']
  positivity

/-- The volume constant `𝔑_vol(R) = (2nr)^{2n²} R^{2nr}`. -/
def volConst (𝔰 : Shape) (R : ℝ) : ℝ := (2 * 𝔰.n * 𝔰.r : ℝ) ^ (2 * 𝔰.n ^ 2) * R ^ (2 * 𝔰.n * 𝔰.r)

lemma volConst_nonneg (𝔰 : Shape) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ volConst 𝔰 R := by
  unfold volConst; positivity

end New
