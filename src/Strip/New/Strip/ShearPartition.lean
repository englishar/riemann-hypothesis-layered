module

public import Mathlib
public import Strip.New.Strip.Prelude

set_option autoImplicit false

/-! # The triangular shear partition: the group-free part

Track G (geometric). (Lemma 3.0, Theorem 3.1, Lemma 3.2),
(Lemma 2.0, Theorem 2.1, Lemma 2.2) and
(Theorem 3.1̂ with `ϱ → n`, `m → m̂ = n(n−1)/2`).

* `sum_pow_div_prod_sub`: the divided-difference identity `∑_j x_j^p / ∏_{l≠j}(x_j − x_l) = δ_{p,m}`.
* `integral_shift_eq_of_moments`, `integral_shift_abs_le`: the moment step of Theorem 3.1.
* `integral_radial_sq`: polar coordinates, `∫_E g(r² + ‖x‖²) = π^m/(m−1)! ∫_0^∞ g(r² + τ) τ^{m−1}`
  on a real inner product space of dimension `2m` (the last step of Lemma 3.0).
* `ShearChart`: the change of variables of Lemma 3.0 (classes → `ℂ^m`), as a structure;
  `ShearChart.integral_eq`: Lemma 3.0 from it.
* `ShearProfile` and Theorem 3.1 (`ShearChart.integral_partition_eq_one`, `…abs_le`, support).
* `flatProfile`: Lemma 3.2 — the profile `k = ∑_j α_j g₀(u/x_j)` from any flat radial bump `g₀`,
  with exact moments; `sum_abs_weight_le` and `lamAbs_le` give `Λ_abs ≤ (4e)^m` for the nodes
  `x_j = 1 + j/m`.
* `boxClass`: box-integrated Fintype classes, `∑_k χ_k = 1`, `∑_k |χ_k| ≤ Λ_abs`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace New.ShearPartition

/-! ### Divided differences -/

/-- **Divided differences** (Lemma 2.2 Lemma 3.2): for `m + 1` distinct
nodes and `p ≤ m`, `∑_j x_j^p / ∏_{l≠j}(x_j − x_l) = δ_{p,m}`. -/
theorem sum_pow_div_prod_sub {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : Function.Injective x)
    (p : ℕ) (hp : p ≤ m) :
    ∑ j, x j ^ p / ∏ l ∈ Finset.univ.erase j, (x j - x l) = if p = m then 1 else 0 := by
  classical
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin (m + 1))) := hx.injOn
  have hdeg : (Polynomial.X ^ p : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hp
  have h := congrArg (fun q : Polynomial ℝ ↦ q.coeff m) (Lagrange.eq_interpolate hinj hdeg)
  have hb : ∀ j, (Lagrange.basis Finset.univ x j).coeff m =
      (∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹ := by
    intro j
    have := Lagrange.natDegree_basis hinj (Finset.mem_univ j)
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
    rw [← Lagrange.leadingCoeff_basis hinj (Finset.mem_univ j), Polynomial.leadingCoeff, this]
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X, hb] at h
  simp_rw [div_eq_mul_inv]
  rw [← h]
  by_cases hpm : p = m
  · simp [hpm]
  · simp [hpm, Ne.symm hpm]

/-! ### The moment step -/

/-- Expansion of the shifted moment: `∫_0^∞ k(s+τ) τ^m dτ = ∑_i C(m,i) (−s)^{m−i} ∫_0^∞ k(u) u^i du`
when `k = 0` on `(0, s]`. -/
theorem integral_shift_eq_sum {k : ℝ → ℝ} {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hk0 : ∀ u ∈ Ioc 0 s, k u = 0)
    (hint : ∀ i ≤ m, IntegrableOn (fun u ↦ k u * u ^ i) (Ioi 0)) :
    ∫ τ in Ioi 0, k (s + τ) * τ ^ m =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-s) ^ (m - i) *
        ∫ u in Ioi 0, k u * u ^ i := by
  -- translate
  have htr : ∫ τ in Ioi 0, k (s + τ) * τ ^ m =
      ∫ u in Ioi 0, k u * (u - s) ^ m := by
    have e1 : ∫ τ in Ioi 0, k (s + τ) * τ ^ m =
        ∫ τ, (Ioi s).indicator (fun u ↦ k u * (u - s) ^ m) (s + τ) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext τ
      by_cases hτ : 0 < τ
      · rw [indicator_of_mem (by simpa using hτ), indicator_of_mem (by simpa using hτ)]
        simp
      · rw [indicator_of_notMem (by simpa using hτ), indicator_of_notMem (by simpa using hτ)]
    rw [e1, integral_add_left_eq_self (fun u ↦ (Ioi s).indicator (fun u ↦ k u * (u - s) ^ m) u) s,
      integral_indicator measurableSet_Ioi]
    -- the part on (0, s] vanishes
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi hs) fun u hu ↦ ?_).symm
    rw [hk0 u ⟨hu.1, not_lt.1 hu.2⟩, zero_mul]
  rw [htr]
  have hexp : ∀ u, k u * (u - s) ^ m =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (-s) ^ (m - i) * (k u * u ^ i) := by
    intro u
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
  · intro i hi
    exact (hint i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).const_mul _

/-- **The moment step of Theorem 3.1 (1)**: if `k = 0` on `(0, s]` and the moments `i < m` vanish,
`∫_0^∞ k(s+τ) τ^m dτ = ∫_0^∞ k(u) u^m du`. -/
theorem integral_shift_eq_of_moments {k : ℝ → ℝ} {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hk0 : ∀ u ∈ Ioc 0 s, k u = 0)
    (hint : ∀ i ≤ m, IntegrableOn (fun u ↦ k u * u ^ i) (Ioi 0))
    (hmom : ∀ i < m, ∫ u in Ioi 0, k u * u ^ i = 0) :
    ∫ τ in Ioi 0, k (s + τ) * τ ^ m = ∫ u in Ioi 0, k u * u ^ m := by
  rw [integral_shift_eq_sum hs hk0 hint, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi ↦ by rw [hmom i (Finset.mem_range.1 hi), mul_zero]]
  simp

/-- **The bound of Theorem 3.1 (2)**: for `k ≥ 0` (applied to `|k|`), `s ≥ 0`,
`∫_0^∞ k(s+τ) τ^m dτ ≤ ∫_0^∞ k(u) u^m du`. -/
theorem integral_shift_le {k : ℝ → ℝ} {m : ℕ} {s : ℝ} (hs : 0 ≤ s) (hk : ∀ u, 0 ≤ k u)
    (hint : IntegrableOn (fun u ↦ k u * u ^ m) (Ioi 0)) :
    ∫ τ in Ioi 0, k (s + τ) * τ ^ m ≤ ∫ u in Ioi 0, k u * u ^ m := by
  have e1 : ∫ τ in Ioi 0, k (s + τ) * τ ^ m =
      ∫ τ, (Ioi s).indicator (fun u ↦ k u * (u - s) ^ m) (s + τ) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext τ
    by_cases hτ : 0 < τ
    · rw [indicator_of_mem (by simpa using hτ), indicator_of_mem (by simpa using hτ)]
      simp
    · rw [indicator_of_notMem (by simpa using hτ), indicator_of_notMem (by simpa using hτ)]
  rw [e1, integral_add_left_eq_self (fun u ↦ (Ioi s).indicator (fun u ↦ k u * (u - s) ^ m) u) s,
    ← integral_indicator measurableSet_Ioi]
  have hle : ∀ u, (Ioi s).indicator (fun u ↦ k u * (u - s) ^ m) u ≤
      (Ioi 0).indicator (fun u ↦ k u * u ^ m) u := by
    intro u
    by_cases hus : s < u
    · have hu : (0 : ℝ) < u := lt_of_le_of_lt hs hus
      rw [indicator_of_mem (show u ∈ Ioi s from hus), indicator_of_mem (show u ∈ Ioi 0 from hu)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) m) (hk u)
    · rw [indicator_of_notMem (show u ∉ Ioi s from hus)]
      by_cases hu : (0 : ℝ) < u
      · rw [indicator_of_mem (show u ∈ Ioi 0 from hu)]
        exact mul_nonneg (hk u) (pow_nonneg hu.le m)
      · rw [indicator_of_notMem (show u ∉ Ioi 0 from hu)]
  have hint' : Integrable ((Ioi 0).indicator fun u ↦ k u * u ^ m) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  by_cases hi : Integrable ((Ioi s).indicator fun u ↦ k u * (u - s) ^ m)
  · exact integral_mono hi hint' hle
  · rw [integral_undef hi]
    exact integral_nonneg fun u ↦ by
      by_cases hu : (0 : ℝ) < u
      · rw [indicator_of_mem (show u ∈ Ioi 0 from hu)]
        exact mul_nonneg (hk u) (pow_nonneg hu.le m)
      · rw [indicator_of_notMem (show u ∉ Ioi 0 from hu)]
        exact le_rfl

/-! ### Polar coordinates (the last step of Lemma 3.0) -/

/-- The constant `c_m = π^m/(m−1)!` of polar coordinates in `ℂ^m`. -/
def cm (m : ℕ) : ℝ := π ^ m / (m - 1).factorial

lemma cm_pos (m : ℕ) : 0 < cm m :=
  div_pos (pow_pos pi_pos m) (by exact_mod_cast Nat.factorial_pos _)

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Polar coordinates in real dimension `2m`**: `∫_E g(‖x‖²) dx = π^m/(m−1)! ∫_0^∞ g(τ) τ^{m−1} dτ`
(Lemma 3.0 Lemma 2.0, last step). -/
theorem integral_radial_sq {m : ℕ} (hm : 0 < m) (hE : Module.finrank ℝ E = 2 * m)
    (g : ℝ → ℝ) :
    ∫ x : E, g (‖x‖ ^ 2) = cm m * ∫ τ in Ioi 0, g τ * τ ^ (m - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integral_fun_norm_addHaar (volume : Measure E) (fun y ↦ g (y ^ 2))]
  have hball : (volume : Measure E).real (Metric.ball 0 1) = π ^ m / m.factorial := by
    rw [measureReal_def, InnerProductSpace.volume_ball, hE]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal]
    · have h1 : ((2 * m : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 1 := by push_cast; ring
      rw [h1, Real.Gamma_nat_eq_factorial, pow_mul, Real.sq_sqrt pi_pos.le]
    · positivity
  have hsub : ∫ y in Ioi (0 : ℝ), y ^ (2 * m - 1) • g (y ^ 2) =
      (1 / 2 : ℝ) * ∫ τ in Ioi 0, g τ * τ ^ (m - 1) := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := fun τ ↦ g τ * τ ^ (m - 1)) (p := 2) two_pos,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy : 0 < y := hy
    simp only [smul_eq_mul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    have hm1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [hm1, pow_succ, pow_mul]
    ring
  rw [hE, hsub, hball, nsmul_eq_mul, smul_eq_mul]
  unfold cm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

end Radial

/-! ### Lemma 3.0 and Theorem 3.1 -/

/-- **The change of variables of Lemma 3.0** (Theorem 3.1̂), at one point
`𝒜`, as data: a measurable map `φ` from the class space `L` (on paper `N⁻_n` with Haar measure) to a
real inner product space of dimension `2m` (on paper `ℂ^m̂`, coordinates `η_{ba} = (Λ⁻¹L_𝒜)_{ba} d_a`)
carrying `μ` to `J⁻¹ · Lebesgue`, such that the class radius is `q = r² + ‖φ‖²`
(on paper `|Λ⁻¹𝒜|_F² = r(𝒜)² + ∑_{a<b} |M_{ba}|² d_a²`). -/
structure ShearChart {L : Type*} [MeasurableSpace L] (μ : Measure L) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (m : ℕ)
    (q : L → ℝ) (J r2 : ℝ) : Prop where
  finrank_eq : Module.finrank ℝ E = 2 * m
  J_pos : 0 < J
  r2_nonneg : 0 ≤ r2
  exists_map : ∃ φ : L → E, Measurable φ ∧ μ.map φ = ENNReal.ofReal J⁻¹ • volume ∧
    ∀ Λ, q Λ = r2 + ‖φ Λ‖ ^ 2

section Chart

variable {L : Type*} [MeasurableSpace L] {μ : Measure L} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {q : L → ℝ} {J r2 : ℝ}

/-- **Lemma 3.0** from the chart: `J ∫ g(q(Λ)) dΛ = π^m/(m−1)! ∫_0^∞ g(r² + τ) τ^{m−1} dτ`. -/
theorem ShearChart.integral_eq (h : ShearChart μ E m q J r2) (hm : 0 < m) {g : ℝ → ℝ}
    (hg : Measurable g) :
    J * ∫ Λ, g (q Λ) ∂μ = cm m * ∫ τ in Ioi 0, g (r2 + τ) * τ ^ (m - 1) := by
  obtain ⟨φ, hφ, hmap, hq⟩ := h.exists_map
  have hcont : Measurable fun x : E ↦ g (r2 + ‖x‖ ^ 2) :=
    hg.comp (measurable_const.add (continuous_norm.measurable.pow_const 2))
  have e1 : ∫ Λ, g (q Λ) ∂μ = ∫ x, g (r2 + ‖x‖ ^ 2) ∂(μ.map φ) := by
    rw [integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
    simp_rw [hq]
  rw [e1, hmap, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 h.J_pos.le), ← mul_assoc, mul_inv_cancel₀ h.J_pos.ne',
    one_mul]
  exact integral_radial_sq hm h.finrank_eq (fun τ ↦ g (r2 + τ))

end Chart

/-- **A shear profile** (Theorem 3.1 hypotheses): `k` vanishes on the core `u ≤ R_*²`
and off `u ≤ R₁²`, is bounded and measurable, has vanishing moments `i < m − 1` and normalised
moment `m − 1`. -/
structure ShearProfile (m : ℕ) (Rs R₁ : ℝ) where
  k : ℝ → ℝ
  measurable : Measurable k
  vanish_core : ∀ u ≤ Rs ^ 2, k u = 0
  vanish_out : ∀ u, R₁ ^ 2 < u → k u = 0
  bdd : ∃ C, ∀ u, |k u| ≤ C
  moments : ∀ i < m - 1, ∫ u in Ioi 0, k u * u ^ i = 0
  top : cm m * ∫ u in Ioi 0, k u * u ^ (m - 1) = 1

/-- `Λ_abs := π^m/(m−1)! ∫_0^∞ |k(u)| u^{m−1} du`. -/
def ShearProfile.lamAbs {m : ℕ} {Rs R₁ : ℝ} (P : ShearProfile m Rs R₁) : ℝ :=
  cm m * ∫ u in Ioi 0, |P.k u| * u ^ (m - 1)

/-- A bounded measurable function vanishing off `(−∞, R]` is integrable against `u^i` on `(0, ∞)`. -/
lemma integrableOn_mul_pow_of_bdd {k : ℝ → ℝ} (hk : Measurable k) {C R : ℝ}
    (hC : ∀ u, |k u| ≤ C) (hR : ∀ u, R < u → k u = 0) (i : ℕ) :
    IntegrableOn (fun u ↦ k u * u ^ i) (Ioi 0) := by
  have h1 : IntegrableOn (fun u ↦ k u * u ^ i) (Ioc 0 (max R 0)) := by
    refine Measure.integrableOn_of_bounded (M := C * (max R 0) ^ i) (by simp)
      ((hk.mul (measurable_id.pow_const i)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, abs_of_pos hu.1]
    exact mul_le_mul (hC u) (pow_le_pow_left₀ hu.1.le hu.2 i) (pow_nonneg hu.1.le i)
      ((abs_nonneg _).trans (hC u))
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun u hu ↦ ?_
  have : R < u := lt_of_le_of_lt (le_max_left R 0) (not_le.1 fun h ↦ hu.2 ⟨hu.1, h⟩)
  rw [hR u this, zero_mul]

namespace ShearProfile

variable {m : ℕ} {Rs R₁ : ℝ} (P : ShearProfile m Rs R₁)

lemma integrableOn (i : ℕ) : IntegrableOn (fun u ↦ P.k u * u ^ i) (Ioi 0) := by
  obtain ⟨C, hC⟩ := P.bdd
  exact integrableOn_mul_pow_of_bdd P.measurable hC P.vanish_out i

lemma integrableOn_abs (i : ℕ) : IntegrableOn (fun u ↦ |P.k u| * u ^ i) (Ioi 0) := by
  obtain ⟨C, hC⟩ := P.bdd
  exact integrableOn_mul_pow_of_bdd P.measurable.abs (fun u ↦ by rw [abs_abs]; exact hC u)
    (fun u hu ↦ by rw [P.vanish_out u hu, abs_zero]) i

variable {L : Type*} [MeasurableSpace L] {μ : Measure L} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : L → ℝ} {J r2 : ℝ}

/-- **Theorem 3.1 (1)** (Theorem 3.1̂): the class weights
`χ_Λ = J k(|Λ⁻¹𝒜|²)` integrate to `1` over the classes whenever `r(𝒜) ≤ R_*`. -/
theorem integral_partition_eq_one (hm : 0 < m) (h : ShearChart μ E m q J r2)
    (hr : r2 ≤ Rs ^ 2) : ∫ Λ, J * P.k (q Λ) ∂μ = 1 := by
  rw [integral_const_mul, h.integral_eq hm P.measurable,
    integral_shift_eq_of_moments h.r2_nonneg (fun u hu ↦ P.vanish_core u (hu.2.trans hr))
      (fun i _ ↦ P.integrableOn i) P.moments, P.top]

/-- **Theorem 3.1 (2)**: `∫ |χ_Λ| dΛ ≤ Λ_abs` at every point. -/
theorem integral_abs_partition_le (hm : 0 < m) (h : ShearChart μ E m q J r2) :
    ∫ Λ, |J * P.k (q Λ)| ∂μ ≤ P.lamAbs := by
  simp_rw [abs_mul, abs_of_pos h.J_pos]
  rw [integral_const_mul, h.integral_eq hm P.measurable.abs, lamAbs]
  exact mul_le_mul_of_nonneg_left
    (integral_shift_le h.r2_nonneg (fun u ↦ abs_nonneg _) (P.integrableOn_abs (m - 1)))
    (cm_pos m).le

/-- **Theorem 3.1 (3)**: a class with nonzero weight has radius at most `R₁`. -/
theorem le_of_ne_zero {u : ℝ} (hu : P.k u ≠ 0) : u ≤ R₁ ^ 2 :=
  not_lt.1 fun h ↦ hu (P.vanish_out u h)

/-- The weights are integrable over the classes. -/
theorem integrable_partition (hm : 0 < m) (h : ShearChart μ E m q J r2) :
    Integrable (fun Λ ↦ J * P.k (q Λ)) μ := by
  obtain ⟨φ, hφ, hmap, hq⟩ := h.exists_map
  obtain ⟨C, hC⟩ := P.bdd
  -- integrability through the chart
  have hE : Integrable (fun x : E ↦ J * P.k (r2 + ‖x‖ ^ 2)) (μ.map φ) := by
    rw [hmap]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine Integrable.const_mul ?_ J
    -- bounded, supported in a ball
    have hmeas : Measurable fun x : E ↦ P.k (r2 + ‖x‖ ^ 2) :=
      P.measurable.comp (measurable_const.add (continuous_norm.measurable.pow_const 2))
    refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 |R₁|)
      ?_).1 ?_
    · intro x hx
      by_contra hxb
      apply hx
      refine P.vanish_out _ ?_
      have h1 : |R₁| < ‖x‖ := by simpa using hxb
      have h2 : R₁ ^ 2 < ‖x‖ ^ 2 := by
        rw [← sq_abs R₁]; exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
      linarith [h.r2_nonneg]
    · refine Measure.integrableOn_of_bounded (M := C) measure_closedBall_lt_top.ne
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact hC _
  have := (integrable_map_measure (f := φ) hE.aestronglyMeasurable hφ.aemeasurable).1 hE
  refine this.congr (Filter.Eventually.of_forall fun Λ ↦ ?_)
  simp [hq]

end ShearProfile

/-! ### Box-integrated Fintype classes -/

section Box

variable {L : Type*} [MeasurableSpace L] (μ : Measure L) {K : Type*} [Fintype K]

/-- The box class `χ_k := ∫_{B_k} χ_Λ dΛ`. -/
def boxClass (B : K → Set L) (χ : L → ℝ) (k : K) : ℝ := ∫ Λ in B k, χ Λ ∂μ

/-- **Exactness of the box classes**: for disjoint measurable boxes covering the support of the
class weight, `∑_k χ_k = ∫ χ_Λ dΛ`. -/
theorem sum_boxClass {B : K → Set L} (hB : ∀ k, MeasurableSet (B k))
    (hdisj : Pairwise (Function.onFun Disjoint B)) {χ : L → ℝ} (hχ : Integrable χ μ)
    (hsupp : ∀ Λ, Λ ∉ ⋃ k, B k → χ Λ = 0) :
    ∑ k, boxClass μ B χ k = ∫ Λ, χ Λ ∂μ := by
  unfold boxClass
  rw [← integral_iUnion_fintype hB hdisj (fun k ↦ hχ.integrableOn),
    setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]

/-- **The `Λ_abs` bound of the box classes**: `∑_k |χ_k| ≤ ∫ |χ_Λ| dΛ`. -/
theorem sum_abs_boxClass_le {B : K → Set L} (hB : ∀ k, MeasurableSet (B k))
    (hdisj : Pairwise (Function.onFun Disjoint B)) {χ : L → ℝ} (hχ : Integrable χ μ) :
    ∑ k, |boxClass μ B χ k| ≤ ∫ Λ, |χ Λ| ∂μ := by
  unfold boxClass
  calc ∑ k, |∫ Λ in B k, χ Λ ∂μ| ≤ ∑ k, ∫ Λ in B k, |χ Λ| ∂μ :=
        Finset.sum_le_sum fun k _ ↦ abs_integral_le_integral_abs
    _ = ∫ Λ in ⋃ k, B k, |χ Λ| ∂μ :=
        (integral_iUnion_fintype hB hdisj (fun k ↦ hχ.abs.integrableOn)).symm
    _ ≤ ∫ Λ, |χ Λ| ∂μ :=
        setIntegral_le_integral hχ.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)

/-- **Box classes of a shear partition** (Theorem 3.1 + boxes): at a point with `r(𝒜) ≤ R_*`,
finitely many disjoint boxes covering the classes of radius `≤ R₁` give Fintype classes with
`∑_k χ_k = 1` and `∑_k |χ_k| ≤ Λ_abs`. -/
theorem ShearProfile.boxClasses {m : ℕ} {Rs R₁ : ℝ} (P : ShearProfile m Rs R₁) (hm : 0 < m)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {q : L → ℝ} {J r2 : ℝ} (h : ShearChart μ E m q J r2)
    {B : K → Set L} (hB : ∀ k, MeasurableSet (B k)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcov : ∀ Λ, q Λ ≤ R₁ ^ 2 → Λ ∈ ⋃ k, B k) :
    (r2 ≤ Rs ^ 2 → ∑ k, boxClass μ B (fun Λ ↦ J * P.k (q Λ)) k = 1) ∧
      ∑ k, |boxClass μ B (fun Λ ↦ J * P.k (q Λ)) k| ≤ P.lamAbs := by
  have hint := P.integrable_partition hm h
  refine ⟨fun hr ↦ ?_, (sum_abs_boxClass_le μ hB hdisj hint).trans
    (P.integral_abs_partition_le hm h)⟩
  rw [sum_boxClass μ hB hdisj hint, P.integral_partition_eq_one hm h hr]
  intro Λ hΛ
  by_contra hne
  exact hΛ (hcov Λ (P.le_of_ne_zero (right_ne_zero_of_mul hne)))

end Box

/-! ### Lemma 3.2: the profile from a flat radial bump -/

/-- **A flat radial bump** in the variable `u = |ŵ|²` (on paper `g₀`, the radial profile of the flat
top `G₀`): measurable, `0 ≤ g ≤ 1`, `= 1` on the core `u ≤ R_*²`, `= 0` for `u > S`, and
`M₀ = ∫_0^∞ g(u) u^{m−1} du > 0`. -/
structure FlatBump (m : ℕ) (Rs S : ℝ) where
  g : ℝ → ℝ
  measurable : Measurable g
  nonneg : ∀ u, 0 ≤ g u
  le_one : ∀ u, g u ≤ 1
  flat : ∀ u ≤ Rs ^ 2, g u = 1
  vanish : ∀ u, S < u → g u = 0
  M0_pos : 0 < ∫ u in Ioi 0, g u * u ^ (m - 1)

/-- Scaling: `∫_0^∞ g(u/x) u^i du = x^{i+1} ∫_0^∞ g(u) u^i du` for `x > 0`. -/
lemma integral_comp_div_mul_pow (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    ∫ u in Ioi 0, g (u / x) * u ^ i = x ^ (i + 1) * ∫ u in Ioi 0, g u * u ^ i := by
  have h := integral_comp_mul_left_Ioi (fun v ↦ g v * v ^ i) 0 (inv_pos.2 hx)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  have hx' : x ≠ 0 := hx.ne'
  have e : ∀ u, g (u / x) * u ^ i = x ^ i * (g (x⁻¹ * u) * (x⁻¹ * u) ^ i) := fun u ↦ by
    rw [div_eq_inv_mul, mul_pow, inv_pow]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, h, pow_succ]
  ring

namespace FlatBump

variable {m : ℕ} {Rs S : ℝ} (G : FlatBump m Rs S)

/-- `M₀`. -/
def M0 : ℝ := ∫ u in Ioi 0, G.g u * u ^ (m - 1)

/-- `β = (m−1)!/(π^m M₀)`. -/
def β : ℝ := (cm m * G.M0)⁻¹

/-- The weights `α_j = β / ∏_{l≠j} (x_j − x_l)`. -/
def α (x : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ :=
  G.β / ∏ l ∈ Finset.univ.erase j, (x j - x l)

/-- The profile `k(u) = ∑_j α_j g(u/x_j)`. -/
def profile (x : Fin (m + 1) → ℝ) (u : ℝ) : ℝ := ∑ j, G.α x j * G.g (u / x j)

lemma integrableOn_g_div (hS : 0 ≤ S) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    IntegrableOn (fun u ↦ G.g (u / x) * u ^ i) (Ioi 0) := by
  refine integrableOn_mul_pow_of_bdd (G.measurable.comp (measurable_id.div_const x))
    (C := 1) (R := x * S) (fun u ↦ ?_) (fun u hu ↦ G.vanish _ ?_) i
  · show |G.g (u / x)| ≤ 1
    rw [abs_of_nonneg (G.nonneg _)]; exact G.le_one _
  · show S < u / x
    rw [lt_div_iff₀ hx]; linarith

lemma integral_profile_mul_pow (hS : 0 ≤ S) {x : Fin (m + 1) → ℝ} (hx : ∀ j, 0 < x j) (i : ℕ) :
    ∫ u in Ioi 0, G.profile x u * u ^ i =
      ∑ j, G.α x j * (x j ^ (i + 1) * ∫ u in Ioi 0, G.g u * u ^ i) := by
  simp_rw [profile, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_comp_div_mul_pow G.g (hx j) i]
  · intro j _
    simp_rw [mul_assoc]
    exact (G.integrableOn_g_div hS (hx j) i).const_mul _

/-- **Lemma 3.2** (Lemma 2.2): for `m + 1` distinct nodes `1 ≤ x_j ≤ 2`,
the profile `k = ∑_j α_j g(u/x_j)` satisfies the hypotheses of Theorem 3.1 with `R₁ = √(2S)`. -/
def toShearProfile (hm : 0 < m) (hS : 0 ≤ S) {x : Fin (m + 1) → ℝ} (hx : Function.Injective x)
    (hx1 : ∀ j, 1 ≤ x j) (hx2 : ∀ j, x j ≤ 2) : ShearProfile m Rs (√(2 * S)) where
  k := G.profile x
  measurable := Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (G.measurable.comp (measurable_id.div_const _))
  vanish_core u hu := by
    have h1 : ∀ j, G.g (u / x j) = 1 := by
      intro j
      refine G.flat _ ?_
      have hxj : 0 < x j := lt_of_lt_of_le one_pos (hx1 j)
      rcases le_or_gt u 0 with h0 | h0
      · exact (div_nonpos_of_nonpos_of_nonneg h0 hxj.le).trans (sq_nonneg Rs)
      · exact (div_le_self h0.le (hx1 j)).trans hu
    simp only [profile, h1, mul_one, α, div_eq_mul_inv G.β, ← Finset.mul_sum]
    have := sum_pow_div_prod_sub hx 0 (Nat.zero_le m)
    simp only [pow_zero, one_div] at this
    rw [this, if_neg hm.ne, mul_zero]
  vanish_out u hu := by
    rw [Real.sq_sqrt (by linarith)] at hu
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hxj : 0 < x j := lt_of_lt_of_le one_pos (hx1 j)
    rw [G.vanish _ ?_, mul_zero]
    rw [lt_div_iff₀ hxj]
    nlinarith [hx2 j]
  bdd := ⟨∑ j, |G.α x j|, fun u ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (G.nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (G.le_one _)⟩
  moments i hi := by
    rw [G.integral_profile_mul_pow hS (fun j ↦ lt_of_lt_of_le one_pos (hx1 j)) i]
    simp only [α, div_eq_mul_inv G.β]
    have := sum_pow_div_prod_sub hx (i + 1) (by omega)
    rw [if_neg (by omega)] at this
    calc ∑ j, G.β * (∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹ *
          (x j ^ (i + 1) * ∫ u in Ioi 0, G.g u * u ^ i)
        = G.β * (∫ u in Ioi 0, G.g u * u ^ i) *
            ∑ j, x j ^ (i + 1) / ∏ l ∈ Finset.univ.erase j, (x j - x l) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  top := by
    rw [G.integral_profile_mul_pow hS (fun j ↦ lt_of_lt_of_le one_pos (hx1 j)) (m - 1)]
    simp only [α, div_eq_mul_inv G.β]
    have := sum_pow_div_prod_sub hx m le_rfl
    rw [if_pos rfl] at this
    have hm1 : m - 1 + 1 = m := by omega
    calc cm m * ∑ j, G.β * (∏ l ∈ Finset.univ.erase j, (x j - x l))⁻¹ *
          (x j ^ (m - 1 + 1) * ∫ u in Ioi 0, G.g u * u ^ (m - 1))
        = cm m * (G.β * G.M0) *
            ∑ j, x j ^ m / ∏ l ∈ Finset.univ.erase j, (x j - x l) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [hm1, FlatBump.M0]
          ring
      _ = 1 := by
          have hM0 : 0 < G.M0 := G.M0_pos
          rw [this, mul_one, β]
          field_simp [(cm_pos m).ne', hM0.ne']

end FlatBump

/-! ### The nodes `x_j = 1 + j/m` and `Λ_abs ≤ (4e)^m` -/

/-- `∏_{l ≤ m, l ≠ j} |j − l| = j! (m − j)!`. -/
lemma prod_range_abs_sub (j : ℕ) : ∀ m, j ≤ m →
    ∏ l ∈ Finset.range (m + 1), (if l = j then (1 : ℝ) else |(j : ℝ) - l|) =
      (j.factorial : ℝ) * ((m - j).factorial : ℝ)
  | m, hjm => by
    induction m with
    | zero =>
      obtain rfl : j = 0 := by omega
      simp
    | succ n ih =>
      rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n + 1 := by omega
        -- base: ∏_{l < j} (j − l) = j!
        rw [Finset.prod_range_succ, if_pos rfl, mul_one, Nat.sub_self, Nat.factorial_zero,
          Nat.cast_one, mul_one]
        have : ∀ l ∈ Finset.range (n + 1), (if l = n + 1 then (1 : ℝ) else |((n + 1 : ℕ) : ℝ) - l|) =
            ((n + 1 - l : ℕ) : ℝ) := by
          intro l hl
          have hl : l < n + 1 := Finset.mem_range.1 hl
          have hl' : (l : ℝ) ≤ n + 1 := by exact_mod_cast hl.le
          rw [if_neg hl.ne, abs_of_nonneg (by push_cast; linarith), Nat.cast_sub hl.le]
        rw [Finset.prod_congr rfl this, ← Nat.cast_prod]
        congr 1
        rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect]
        exact Finset.prod_congr rfl fun l hl ↦ by
          have := Finset.mem_range.1 hl; omega
      · rw [Finset.prod_range_succ, ih h, if_neg (by omega),
          show n + 1 - j = (n - j) + 1 by omega, Nat.factorial_succ]
        have hj' : (j : ℝ) ≤ n := by exact_mod_cast h
        rw [abs_of_nonpos (by push_cast; linarith)]
        push_cast [Nat.cast_sub h]
        ring

/-- The equally spaced nodes `x_j = 1 + j/m` in `[1, 2]`. -/
def nodes (m : ℕ) (j : Fin (m + 1)) : ℝ := 1 + (j : ℝ) / m

lemma nodes_injective {m : ℕ} (hm : 0 < m) : Function.Injective (nodes m) := by
  intro a b h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [nodes, add_right_inj] at h
  rw [div_left_inj' hm'.ne'] at h
  exact Fin.ext (by exact_mod_cast h)

lemma one_le_nodes (m : ℕ) (j : Fin (m + 1)) : 1 ≤ nodes m j :=
  le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma nodes_le_two {m : ℕ} (hm : 0 < m) (j : Fin (m + 1)) : nodes m j ≤ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  unfold nodes
  have : (j : ℝ) / m ≤ 1 := (div_le_one hm').2 this
  linarith

lemma abs_prod_nodes {m : ℕ} (hm : 0 < m) (j : Fin (m + 1)) :
    |∏ l ∈ Finset.univ.erase j, (nodes m j - nodes m l)| =
      (j : ℕ).factorial * (m - j).factorial / (m : ℝ) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Finset.abs_prod]
  have e1 : ∀ l ∈ Finset.univ.erase j, |nodes m j - nodes m l| = |(j : ℝ) - l| / m := by
    intro l _
    rw [nodes, nodes, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hm']
  rw [Finset.prod_congr rfl e1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  congr 1
  have h1 : ∏ l ∈ Finset.univ.erase j, |(j : ℝ) - (l : ℝ)| =
      ∏ l : Fin (m + 1), (if (l : ℕ) = j then (1 : ℝ) else |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), if_pos rfl, one_mul]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [if_neg (fun h ↦ (Finset.mem_erase.1 hl).1 (Fin.ext h))]
  rw [h1, Fin.prod_univ_eq_prod_range (fun l ↦ if l = (j : ℕ) then (1 : ℝ) else |((j : ℕ) : ℝ) - l|)]
  exact prod_range_abs_sub j m (Nat.lt_succ_iff.1 j.isLt)

/-- `∑_j |∏_{l≠j}(x_j − x_l)|⁻¹ ≤ (2e)^m` for the nodes `1 + j/m`. -/
lemma sum_inv_abs_prod_nodes_le {m : ℕ} (hm : 0 < m) :
    ∑ j, |∏ l ∈ Finset.univ.erase j, (nodes m j - nodes m l)|⁻¹ ≤ (2 * exp 1) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp_rw [abs_prod_nodes hm, inv_div]
  have e : ∀ j : Fin (m + 1), (m : ℝ) ^ m / ((j : ℕ).factorial * (m - j).factorial : ℝ) =
      (m : ℝ) ^ m / m.factorial * (m.choose j : ℝ) := by
    intro j
    rw [Nat.choose_eq_factorial_div_factorial (Nat.lt_succ_iff.1 j.isLt),
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (Nat.lt_succ_iff.1 j.isLt))
        (by positivity)]
    push_cast
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ (m.choose j : ℝ)), ← Nat.cast_sum,
    Nat.sum_range_choose, mul_pow]
  have h1 : (m : ℝ) ^ m / m.factorial ≤ exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm'.le m
  push_cast
  calc (m : ℝ) ^ m / m.factorial * 2 ^ m ≤ exp 1 ^ m * 2 ^ m :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ m * exp 1 ^ m := mul_comm _ _

end New.ShearPartition
