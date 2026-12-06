module

public import Mathlib
public import Strip.New.Strip.Prelude

set_option autoImplicit false

/-! # `h_bound` over a partition (`K = Σ_j K_j`, Cauchy–Schwarz)

For the operator `(Tβ)(x) = ∫ β(y)·F(x, y) dy`: if `‖Tβ‖²_{L²(μ)} ≤ K_j‖β‖²` for `β` supported in
`A_j`, then `‖Tβ‖² ≤ (Σ_j K_j)‖β‖²` for `β` supported in `⋃ A_j` (disjoint, measurable). -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace New.Strip34.Cover

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- `(∫⁻ ‖f‖²)^{1/2}`. -/
def l2E {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] (m : Measure Z) (f : Z → E) :
    ℝ≥0∞ :=
  (∫⁻ z, ‖f z‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ)

lemma l2E_eq_eLpNorm {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] (m : Measure Z)
    {f : Z → E}
    (hf : AEStronglyMeasurable f m) : l2E m f = eLpNorm f 2 m := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf, l2E,
    ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [← ENNReal.rpow_natCast]; norm_num

lemma l2E_sq {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] (m : Measure Z) (f : Z → E) :
    l2E m f ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂m := by
  rw [l2E, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma le_of_sq_le_sq_ennreal {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc; push Not at hc
  exact absurd h (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero hc))

/-- **`h_bound` over a partition.** `F` takes values in any complete normed `ℂ`-space; the
integrability inputs `hF`, `hTm` are only required for `β` supported in `⋃ A_j`. -/
theorem h_bound_of_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] (F : X → Y → E)
    (A : ι → Set Y)
    (hF : ∀ x, ∀ β : Y → ℂ, Measurable β → Integrable β ν → Function.support β ⊆ ⋃ j, A j →
      Integrable (fun y ↦ β y • F x y) ν)
    (hTm : ∀ β : Y → ℂ, Measurable β → Integrable β ν → Function.support β ⊆ ⋃ j, A j →
      AEStronglyMeasurable (fun x ↦ ∫ y, β y • F x y ∂ν) μ)
    (hmeas : ∀ j, MeasurableSet (A j))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j))) (K : ι → ℝ≥0∞)
    (hj : ∀ j, ∀ β : Y → ℂ, Measurable β → Integrable β ν → Function.support β ⊆ A j →
      ∫⁻ x, ‖∫ y, β y • F x y ∂ν‖ₑ ^ 2 ∂μ ≤ K j * ∫⁻ y, ‖β y‖ₑ ^ 2 ∂ν)
    (β : Y → ℂ) (hβ : Measurable β) (hβi : Integrable β ν)
    (hsupp : Function.support β ⊆ ⋃ j, A j) :
    ∫⁻ x, ‖∫ y, β y • F x y ∂ν‖ₑ ^ 2 ∂μ ≤ (∑ j, K j) * ∫⁻ y, ‖β y‖ₑ ^ 2 ∂ν := by
  classical
  set βj : ι → Y → ℂ := fun j ↦ (A j).indicator β
  have hβj_meas : ∀ j, Measurable (βj j) := fun j ↦ hβ.indicator (hmeas j)
  have hβj_int : ∀ j, Integrable (βj j) ν := fun j ↦ hβi.indicator (hmeas j)
  have hβj_supp : ∀ j, Function.support (βj j) ⊆ ⋃ i, A i := fun j y hy ↦ by
    by_cases h : y ∈ A j
    · exact Set.mem_iUnion.2 ⟨j, h⟩
    · exact absurd (Set.indicator_of_notMem h β) hy
  -- β = Σ_j β_j
  have hsum : ∀ y, β y = ∑ j, βj j y := by
    intro y
    by_cases hy : β y = 0
    · simp [βj, Set.indicator_apply, hy]
    obtain ⟨j, hj'⟩ := Set.mem_iUnion.1 (hsupp hy)
    rw [Finset.sum_eq_single j (fun i _ hij ↦ Set.indicator_of_notMem
      (fun h ↦ Set.disjoint_left.1 (hdisj hij) h hj') _) (by simp)]
    simp [βj, Set.indicator_of_mem hj']
  -- T β = Σ_j T β_j
  set T : (Y → ℂ) → X → E := fun b x ↦ ∫ y, b y • F x y ∂ν
  have hT : T β = ∑ j, T (βj j) := by
    funext x
    simp only [T, Finset.sum_apply]
    rw [← integral_finsetSum _ (fun j _ ↦ hF x _ (hβj_meas j) (hβj_int j) (hβj_supp j))]
    congr 1; funext y
    rw [hsum y, Finset.sum_smul]
  -- per-piece bound in `l2E` form
  have hpiece : ∀ j, l2E μ (T (βj j)) ≤ K j ^ (1 / 2 : ℝ) * l2E ν (βj j) := by
    intro j
    refine le_of_sq_le_sq_ennreal ?_
    rw [mul_pow, l2E_sq, l2E_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    exact hj j _ (hβj_meas j) (hβj_int j) (fun y hy ↦ by
      by_contra h; exact hy (Set.indicator_of_notMem h _))
  -- Σ_j ‖β_j‖² = ‖β‖²
  have hnorm : ∑ j, l2E ν (βj j) ^ 2 = l2E ν β ^ 2 := by
    simp only [l2E_sq]
    rw [← lintegral_finsetSum _ (fun j _ ↦ ((hβj_meas j).eNorm).pow_const 2)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : β y = 0
    · simp [βj, Set.indicator_apply, hy]
    obtain ⟨j, hj'⟩ := Set.mem_iUnion.1 (hsupp hy)
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [βj, Set.indicator_of_notMem (fun h ↦ Set.disjoint_left.1 (hdisj hij) h hj')]) (by simp)]
    simp [βj, Set.indicator_of_mem hj']
  -- combine
  have key : l2E μ (T β) ≤ (∑ j, K j) ^ (1 / 2 : ℝ) * l2E ν β := by
    calc l2E μ (T β) = eLpNorm (∑ j, T (βj j)) 2 μ := by
          rw [l2E_eq_eLpNorm μ (hTm β hβ hβi hsupp)]; exact congrArg (eLpNorm · 2 μ) hT
      _ ≤ ∑ j, eLpNorm (T (βj j)) 2 μ := eLpNorm_sum_le (by norm_num)
      _ = ∑ j, l2E μ (T (βj j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [l2E_eq_eLpNorm μ (hTm _ (hβj_meas j) (hβj_int j) (hβj_supp j))]
      _ ≤ ∑ j, K j ^ (1 / 2 : ℝ) * l2E ν (βj j) := Finset.sum_le_sum fun j _ ↦ hpiece j
      _ ≤ (∑ j, (K j ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑ j, l2E ν (βj j) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.inner_le_Lp_mul_Lq _ _ _ Real.HolderConjugate.two_two
      _ = (∑ j, K j) ^ (1 / 2 : ℝ) * l2E ν β := by
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← ENNReal.rpow_mul]; norm_num
          · have e2 : (∑ j, l2E ν (βj j) ^ (2 : ℝ)) = ∑ j, l2E ν (βj j) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← ENNReal.rpow_natCast]; norm_num
            rw [e2, hnorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
  have := pow_le_pow_left₀ (by simp) key 2
  rwa [l2E_sq, mul_pow, l2E_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show
    (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at this

end New.Strip34.Cover
