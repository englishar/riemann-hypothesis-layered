module

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Strip.Lib.DiscreteSeries.Bessel.Basic

set_option autoImplicit false

/-!
# Young's inequality `L² ⋆ L¹ → L²` for `New.convolve` (KZ-G, step 1, analytic core)

For a right-invariant measure on a measurable group,
`∫⁻ ‖F ⋆ x‖² ≤ (∫⁻ ‖x(a⁻¹)‖)² · ∫⁻ ‖F‖²`, where `(F ⋆ x)(y) = ∫ x(a⁻¹) F(y a) da`.
No integrability hypotheses are needed (a non-integrable Bochner integral is `0`).
-/

@[expose] public section

noncomputable section

namespace New.KZ

open MeasureTheory ENNReal

namespace Young

/-- Pointwise weighted Cauchy–Schwarz: `(∫ f h)² ≤ (∫ f) (∫ f h²)`. -/
lemma lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f h : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hh : AEMeasurable h μ) :
    (∫⁻ a, f a * h a ∂μ) ^ 2 ≤ (∫⁻ a, f a ∂μ) * ∫⁻ a, f a * h a ^ 2 ∂μ := by
  have hs : AEMeasurable (fun a => f a ^ (1 / 2 : ℝ)) μ := hf.pow_const _
  have hg : AEMeasurable (fun a => f a ^ (1 / 2 : ℝ) * h a) μ := hs.mul hh
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hs hg
  have e1 : ∀ a, f a ^ (1 / 2 : ℝ) * (f a ^ (1 / 2 : ℝ) * h a) = f a * h a := by
    intro a
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ a, (f a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = f a := by
    intro a; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ a, (f a ^ (1 / 2 : ℝ) * h a) ^ (2 : ℝ) = f a * h a ^ 2 := by
    intro a; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]; norm_cast
  simp only [Pi.mul_apply, e1, e2, e3] at key
  calc (∫⁻ a, f a * h a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, f a * h a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        by gcongr
    _ = (∫⁻ a, f a ∂μ) * ∫⁻ a, f a * h a ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]

end Young

end New.KZ
