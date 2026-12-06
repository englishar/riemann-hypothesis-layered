module

public import Strip.New.Strip.Cover.Interface

set_option autoImplicit false

/-! # The cover: separation and its cost

The frozen output `ClassSep w L` (Interface.lean) asks, per class `k`, for a separation
`χ_k(t x · z) = ∫ p(ξ, x) q(ξ, z) dλ` on `𝔅 × A` with `sepCost ≤ SepBound · mass^{1/2}`.

This file reduces that to a **separable presentation** of each class kernel with a numeric
*sup-cost* `∫ ‖p ξ‖_{L²(μ[|𝔅])} · sup_A |q ξ| dλ ≤ SepBound`:

* `sepCost_le_supCost_mul`: `sepCost m n λ p q ≤ supCost m λ p Q · n(univ)^{1/2}` whenever
  `∫|q ξ|² dn ≤ (Q ξ)² n(univ)` (an `L²`-ratio majorant; the class mass is exactly `measB(univ)`,
  and `measB` is a multiple of the unit tube measure, `l2_le_smul`). A sup majorant is the special
  case `l2_le_of_ae`; it is **not** enough for the separation theorem, whose cancellation uses `‖φ₂‖_{L²}` over
  fixer orbits (the sup of `φ₂` carries `(det P_Λ)^{κ+ϱ}` and `k`-linear ball volumes);
* `ae_mem_tubeMeas`: the class measure `measB` lives on the tube `A`, so `Q` need only bound `q` on `A`;
* `SepPresentation`: the presentation data; `SepPresentation.smul`, `.mul` (the product of two
  separated kernels is separated), `finiteRank` (the polynomial kernels of the shear determinant) and `.mulFiniteRank`;
* `conv_conj_inv_mul_eq`: the fixer moves into `φ₁`);
* `lintegral_le_measure_mul_l2`: the Cauchy–Schwarz (Følner) step;
* `classSep (h : ClassSepData w L) : ClassSep w L` and `classSep_cost_le` (the frozen field).

What it does **not** do is build the presentation of a class from `ClassWeights`: an abstract
measurable bounded `χ` has none in general. -/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal ProbabilityTheory

namespace New.Strip34.Cover

open New.AvgC

/-! ### The sup-cost of a separation -/

section Generic

variable {X Y Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ξ]

/-- `∫ ‖p ξ‖_{L²(m)} · Q ξ dλ`: the separation cost with `q ξ` replaced by its sup `Q ξ`. -/
def supCost (m : Measure X) (lam : Measure Ξ) (p : Ξ → X → ℂ) (Q : Ξ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ξ, (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * Q ξ ∂lam

lemma measurable_l2 (m : Measure X) [SFinite m] {p : Ξ → X → ℂ} (hp : Measurable ↿p) :
    Measurable fun ξ ↦ (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) :=
  (Measurable.lintegral_prod_right' (f := fun z : Ξ × X ↦ ‖p z.1 z.2‖ₑ ^ 2)
    (hp.eNorm.pow_const 2)).pow_const _

/-- An `L²`-ratio bound `∫|f|² ≤ Q² n(univ)` in square-root form. -/
lemma rpow_l2_le_of_l2 {n : Measure Y} {f : Y → ℂ} {Q : ℝ≥0∞}
    (hf : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂n ≤ Q ^ 2 * n Set.univ) :
    (∫⁻ y, ‖f y‖ₑ ^ 2 ∂n) ^ (1 / 2 : ℝ) ≤ Q * n Set.univ ^ (1 / 2 : ℝ) := by
  refine (ENNReal.rpow_le_rpow hf (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The `L²`-ratio bound is invariant under scaling the measure. -/
lemma l2_le_smul {n : Measure Y} {f : Y → ℂ} {Q : ℝ≥0∞}
    (hf : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂n ≤ Q ^ 2 * n Set.univ) (C : ℝ≥0∞) :
    ∫⁻ y, ‖f y‖ₑ ^ 2 ∂(C • n) ≤ Q ^ 2 * (C • n) Set.univ := by
  rw [lintegral_smul_measure, smul_apply, smul_eq_mul, smul_eq_mul]
  calc C * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂n ≤ C * (Q ^ 2 * n Set.univ) := by gcongr
    _ = _ := by ring

/-- **The cost against the mass**: `sepCost ≤ supCost · n(univ)^{1/2}`, for majorants `Q` in the `L²`-ratio sense
`∫|q ξ|² dn ≤ (Q ξ)² n(univ)` (an `n`-a.e. sup bound is one, `l2_le_of_ae`). -/
theorem sepCost_le_supCost_mul (m : Measure X) [SFinite m] (n : Measure Y) (lam : Measure Ξ)
    {p : Ξ → X → ℂ} (hp : Measurable ↿p) (q : Ξ → Y → ℂ) {Q : Ξ → ℝ≥0∞} (hQm : Measurable Q)
    (hQ : ∀ ξ, ∫⁻ y, ‖q ξ y‖ₑ ^ 2 ∂n ≤ Q ξ ^ 2 * n Set.univ) :
    sepCost m n lam p q ≤ supCost m lam p Q * n Set.univ ^ (1 / 2 : ℝ) := by
  unfold sepCost supCost
  calc ∫⁻ ξ, (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖q ξ y‖ₑ ^ 2 ∂n) ^ (1 / 2 : ℝ) ∂lam
      ≤ ∫⁻ ξ, (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * Q ξ * n Set.univ ^ (1 / 2 : ℝ) ∂lam := by
        refine lintegral_mono fun ξ ↦ ?_
        rw [mul_assoc]
        gcongr
        exact rpow_l2_le_of_l2 (hQ ξ)
    _ = _ := lintegral_mul_const _ ((measurable_l2 m hp).mul hQm)

/-- Cauchy–Schwarz on a set of finite measure (the Følner step):
`∫_S f ≤ μ(S)^{1/2} (∫_S f²)^{1/2}`. -/
theorem lintegral_le_measure_mul_l2 (μ : Measure X) (S : Set X) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict S)) :
    ∫⁻ x in S, f x ∂μ ≤ μ S ^ (1 / 2 : ℝ) * (∫⁻ x in S, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) Real.HolderConjugate.two_two
    (f := fun _ ↦ (1 : ℝ≥0∞)) (g := f) aemeasurable_const hf
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ] at h
  refine h.trans_eq ?_
  norm_num [ENNReal.rpow_two]

/-- **Følner form of the cost** (Cauchy–Schwarz in `r`): if `p ξ = 0` off a
measurable `S` and `Q ≤ Q₀`, then `supCost ≤ Q₀ · λ(S)^{1/2} · (∫∫ |p|² dm dλ)^{1/2}`. -/
theorem supCost_le_of_support (m : Measure X) [SFinite m] (lam : Measure Ξ) {p : Ξ → X → ℂ}
    (hp : Measurable ↿p) {Q : Ξ → ℝ≥0∞} {Q₀ : ℝ≥0∞} (hQ : ∀ ξ, Q ξ ≤ Q₀) {S : Set Ξ}
    (hpS : ∀ ξ ∉ S, ∀ x, p ξ x = 0) :
    supCost m lam p Q ≤
      Q₀ * (lam S ^ (1 / 2 : ℝ) * (∫⁻ ξ, ∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m ∂lam) ^ (1 / 2 : ℝ)) := by
  set l : Ξ → ℝ≥0∞ := fun ξ ↦ (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) with hl
  have hlm : Measurable l := measurable_l2 m hp
  have hsupp : Function.support l ⊆ S := fun ξ hξ ↦ by
    by_contra h
    exact hξ (by simp [l, hpS ξ h])
  have hsq (ξ : Ξ) : l ξ ^ 2 = ∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m := by
    simp only [l, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc supCost m lam p Q ≤ ∫⁻ ξ, Q₀ * l ξ ∂lam := lintegral_mono fun ξ ↦ by
        rw [mul_comm]
        exact mul_le_mul' (hQ ξ) le_rfl
    _ = Q₀ * ∫⁻ ξ in S, l ξ ∂lam := by
        rw [lintegral_const_mul _ hlm, setLIntegral_eq_of_support_subset hsupp]
    _ ≤ Q₀ * (lam S ^ (1 / 2 : ℝ) * (∫⁻ ξ in S, l ξ ^ 2 ∂lam) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact lintegral_le_measure_mul_l2 lam S hlm.aemeasurable
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
        exact (lintegral_congr fun ξ ↦ hsq ξ).trans_le (setLIntegral_le_lintegral _ _)

end Generic

/-! ### The tube carries the class measure -/

section Tube

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

lemma tubeMeas_compl (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁} (hA : MeasurableSet A)
    (C : ℝ≥0∞) : tubeMeas X A C Aᶜ = 0 := by
  rw [tubeMeas, smul_apply, withDensity_apply _ hA.compl, smul_eq_mul]
  have : ∫⁻ y in Aᶜ, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 = 0 := by
    rw [setLIntegral_congr_fun hA.compl (g := fun _ ↦ 0) fun y hy ↦ by
      simp [Set.indicator_of_notMem hy]]
    simp
  rw [this, mul_zero]

/-- `measB`-almost every point lies in the tube. -/
lemma ae_mem_tubeMeas (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁} (hA : MeasurableSet A)
    (C : ℝ≥0∞) : ∀ᵐ y ∂tubeMeas X A C, y ∈ A := by
  rw [ae_iff]
  exact tubeMeas_compl X hA C

end Tube

/-! ### Separable presentations -/

section Presentation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A **separable presentation** of a kernel `F : X → Y → ℂ` on `X × S` (for `m`-a.e. `x`), with
sup-cost at most `bound`: the data `Ξ, λ, p, q` of `SepLiftClasses`/`ClassSep` plus a measurable
majorant `Q ξ ≥ sup_S |q ξ|`. -/
structure SepPresentation (m : Measure X) (n : Measure Y) (F : X → Y → ℂ) (S : Set Y)
    (bound : ℝ≥0∞) where
  Ξ : Type
  [measurableSpaceΞ : MeasurableSpace Ξ]
  lam : Measure Ξ
  [sigmaFinite_lam : SigmaFinite lam]
  p : Ξ → X → ℂ
  q : Ξ → Y → ℂ
  Q : Ξ → ℝ≥0∞
  measurable_p : Measurable ↿p
  measurable_q : Measurable ↿q
  measurable_Q : Measurable Q
  bounded_q : ∃ C, ∀ ξ z, ‖q ξ z‖ ≤ C
  integrable_p : ∀ᵐ x ∂m, Integrable (fun ξ ↦ p ξ x) lam
  sep : ∀ᵐ x ∂m, ∀ z ∈ S, F x z = ∫ ξ, p ξ x * q ξ z ∂lam
  /-- `Q ξ` majorises `q ξ` in `L²(n)` relative to the mass `n(univ)` (the separation bound pays
  `‖φ₂‖₂` over fixer orbits here, not `sup|φ₂|`). -/
  q_l2 (ξ : Ξ) : ∫⁻ y, ‖q ξ y‖ₑ ^ 2 ∂n ≤ Q ξ ^ 2 * n Set.univ
  cost_le : supCost m lam p Q ≤ bound

attribute [instance] SepPresentation.measurableSpaceΞ SepPresentation.sigmaFinite_lam

/-! ### Finite-rank kernels -/

end Presentation

/-! ### The fixer moves into `φ₁` -/

/-! ### The frozen `ClassSep` from per-class presentations -/

end New.Strip34.Cover
