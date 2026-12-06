module

public import Strip.New.Strip.ShearPartition

set_option autoImplicit false

/-! # The cover: the flat-top bump (the profile that is actually separated)

The node functions of the profile are **flat tops**
`G(x) = |B_b|⁻¹ ∫ 1[|r| ≤ b] · 1[|x − r| ≤ a] dr` (`a = b + f`), not ball indicators. Only the flat
top has an exact separation `φ₁ ∗ φ₂` with both factors in `L²` (Lemma 4.1̂ (2), (4));
a ball indicator `1[|x| ≤ f]` would need `φ₂ = δ`.

* `ftVol_eq_lintegral`: `|B_b ∩ B_a(x)| = ∫ 1_{B_b}(r) 1_{B_a}(x − r) dr` (the separation);
* `flatTop_eq_one` (flat for `|x| ≤ a − b`), `flatTop_eq_zero` (`|x| > a + b`), `0 ≤ · ≤ 1`;
* `flatTop_isometry`, `flatTop_eq_radial`: radial, `G(x) = g(|x|²)`;
* `flatTopBump : FlatBump m (a − b) ((a + b)²)`: the radial profile, a drop-in replacement for
  `indBump` (`Classes.lean`), with `toShearProfile` unchanged.

Everything is stated on a finite-dimensional real inner product space `E` (for the classes:
`𝔸 = ℂ^{n×(κ+n)}` with `|·|_F`, real dimension `N̂ = 2n(κ+n)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.ShearPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `|B_b(0) ∩ B_a(x)|`. -/
def ftVol (b a : ℝ) (x : E) : ℝ≥0∞ := volume (closedBall (0 : E) b ∩ closedBall x a)

/-- **The flat top** `G(x) = |B_b ∩ B_a(x)| / |B_b|`. -/
def flatTop (b a : ℝ) (x : E) : ℝ := (ftVol b a x).toReal / (volume (closedBall (0 : E) b)).toReal

lemma measurable_ftVol (b a : ℝ) : Measurable (ftVol (E := E) b a) := by
  have hs : MeasurableSet {w : E × E | w.2 ∈ closedBall (0 : E) b ∩ closedBall w.1 a} := by
    have : {w : E × E | w.2 ∈ closedBall (0 : E) b ∩ closedBall w.1 a} =
        {w : E × E | ‖w.2‖ ≤ b} ∩ {w : E × E | dist w.2 w.1 ≤ a} := by
      ext w; simp [mem_closedBall]
    rw [this]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have h := Measurable.lintegral_prod_right' (ν := (volume : Measure E))
    ((measurable_one (α := ℝ≥0∞)).indicator hs)
  have e : ftVol (E := E) b a = fun x ↦ ∫⁻ y,
      {w : E × E | w.2 ∈ closedBall (0 : E) b ∩ closedBall w.1 a}.indicator 1 (x, y) := by
    funext x
    rw [ftVol, ← lintegral_indicator_one (measurableSet_closedBall.inter measurableSet_closedBall)]
    rfl
  rw [e]; exact h

lemma measurable_flatTop (b a : ℝ) : Measurable (flatTop (E := E) b a) :=
  (measurable_ftVol b a).ennreal_toReal.div_const _

lemma ftVol_le (b a : ℝ) (x : E) : ftVol b a x ≤ volume (closedBall (0 : E) b) :=
  measure_mono inter_subset_left

lemma flatTop_nonneg (b a : ℝ) (x : E) : 0 ≤ flatTop b a x := by
  unfold flatTop; positivity

lemma flatTop_le_one (b a : ℝ) (x : E) : flatTop b a x ≤ 1 := by
  unfold flatTop
  rcases eq_or_ne (volume (closedBall (0 : E) b)).toReal 0 with h | h
  · rw [h]; simp
  · rw [div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h))]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (ftVol_le b a x)

/-- **Flat**: `G(x) = 1` for `|x| ≤ a − b` (`b > 0`, `E ≠ 0`). -/
theorem flatTop_eq_one [Nontrivial E] {b a : ℝ} (hb : 0 < b) {x : E} (hx : ‖x‖ ≤ a - b) :
    flatTop b a x = 1 := by
  have hsub : closedBall (0 : E) b ⊆ closedBall x a := by
    intro r hr
    rw [mem_closedBall, dist_zero_right] at hr
    rw [mem_closedBall, dist_eq_norm]
    calc ‖r - x‖ ≤ ‖r‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ a := by linarith
  rw [flatTop, ftVol, inter_eq_left.2 hsub, div_self]
  exact (ENNReal.toReal_pos (measure_closedBall_pos volume _ hb).ne'
    measure_closedBall_lt_top.ne).ne'

/-- **Vanishing**: `G(x) = 0` for `|x| > a + b`. -/
theorem flatTop_eq_zero {b a : ℝ} {x : E} (hx : a + b < ‖x‖) : flatTop b a x = 0 := by
  have hdis : closedBall (0 : E) b ∩ closedBall x a = ∅ := by
    ext r
    simp only [mem_inter_iff, mem_closedBall, dist_zero_right, mem_empty_iff_false, iff_false,
      not_and, not_le]
    intro hr
    rw [dist_eq_norm]
    have := norm_sub_norm_le x r
    rw [norm_sub_rev] at this
    linarith [norm_sub_rev r x]
  rw [flatTop, ftVol, hdis, measure_empty, ENNReal.toReal_zero, zero_div]

/-- **Isometry invariance.** -/
theorem flatTop_isometry (f : E ≃ₗᵢ[ℝ] E) (b a : ℝ) (x : E) :
    flatTop b a (f x) = flatTop b a x := by
  have hpre : f ⁻¹' (closedBall (0 : E) b ∩ closedBall (f x) a) =
      closedBall (0 : E) b ∩ closedBall x a := by
    ext r; simp [mem_closedBall, dist_eq_norm]
  rw [flatTop, flatTop, ftVol, ftVol, ← hpre,
    (f.measurePreserving).measure_preimage
      (measurableSet_closedBall.inter measurableSet_closedBall).nullMeasurableSet]

/-- **Radial**: `G(x) = G(|x| e)` for a unit vector `e`. -/
theorem flatTop_eq_radial (b a : ℝ) {e : E} (he : ‖e‖ = 1) (x : E) :
    flatTop b a x = flatTop b a (‖x‖ • e) := by
  have h : ‖x‖ = ‖‖x‖ • e‖ := by rw [norm_smul, he, mul_one, norm_norm]
  rw [← Submodule.reflection_sub h, flatTop_isometry]

/-- The radial profile `g(u) = G(√u · e)`. -/
def flatTopG (b a : ℝ) (e : E) (u : ℝ) : ℝ := flatTop b a (√u • e)

/-- `G(x) = g(|x|²)`. -/
theorem flatTop_eq_flatTopG (b a : ℝ) {e : E} (he : ‖e‖ = 1) (x : E) :
    flatTop b a x = flatTopG b a e (‖x‖ ^ 2) := by
  rw [flatTopG, Real.sqrt_sq (norm_nonneg x), flatTop_eq_radial b a he]

/-- **The flat-top bump** `FlatBump m (a − b) ((a + b)²)` (for `0 < b < a`): the drop-in for
`indBump` that admits the exact separation `ftVol_eq_lintegral`. -/
def flatTopBump [Nontrivial E] (m : ℕ) {b a : ℝ} (hb : 0 < b) (hba : b < a) {e : E}
    (he : ‖e‖ = 1) : FlatBump m (a - b) ((a + b) ^ 2) where
  g := flatTopG b a e
  measurable := (measurable_flatTop b a).comp (Real.continuous_sqrt.smul continuous_const).measurable
  nonneg u := flatTop_nonneg b a _
  le_one u := flatTop_le_one b a _
  flat u hu := by
    refine flatTop_eq_one hb ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √u ≤ √((a - b) ^ 2) := Real.sqrt_le_sqrt hu
      _ = a - b := Real.sqrt_sq (by linarith)
  vanish u hu := by
    refine flatTop_eq_zero ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc a + b = √((a + b) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < √u := Real.sqrt_lt_sqrt (sq_nonneg _) hu
  M0_pos := by
    set g := flatTopG b a e
    set S := (a + b) ^ 2
    set c := (a - b) ^ 2
    have hcS : c ≤ S := by simp only [c, S]; nlinarith
    have hgm : Measurable g :=
      (measurable_flatTop b a).comp (Real.continuous_sqrt.smul continuous_const).measurable
    have hg0 (u : ℝ) (hu : S < u) : g u = 0 := by
      refine flatTop_eq_zero ?_
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc a + b = √((a + b) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < √u := Real.sqrt_lt_sqrt (sq_nonneg _) hu
    have hg1 (u : ℝ) (hu : u ≤ c) : g u = 1 := by
      refine flatTop_eq_one hb ?_
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc √u ≤ √((a - b) ^ 2) := Real.sqrt_le_sqrt hu
        _ = a - b := Real.sqrt_sq (by linarith)
    have hbd (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) S) : ‖g u * u ^ (m - 1)‖ ≤ S ^ (m - 1) := by
      have hg : 0 ≤ g u := flatTop_nonneg b a _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg,
        abs_of_nonneg (pow_nonneg hu.1.le _)]
      calc g u * u ^ (m - 1) ≤ 1 * S ^ (m - 1) :=
            mul_le_mul (flatTop_le_one b a _) (pow_le_pow_left₀ hu.1.le hu.2 _)
              (pow_nonneg hu.1.le _) zero_le_one
        _ = _ := one_mul _
    have hint : IntegrableOn (fun u ↦ g u * u ^ (m - 1)) (Ioc 0 S) :=
      Measure.integrableOn_of_bounded (M := S ^ (m - 1)) measure_Ioc_lt_top.ne
        ((hgm.mul (continuous_pow _).measurable).aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hbd))
    have e1 : ∫ u in Ioi 0, g u * u ^ (m - 1) = ∫ u in Ioc 0 S, g u * u ^ (m - 1) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self fun u hu ↦ ?_
      have : S < u := by
        by_contra h; exact hu.2 ⟨hu.1, not_lt.1 h⟩
      rw [hg0 u this, zero_mul]
    have hc : 0 < c := pow_pos (by linarith) 2
    have e2 : ∫ u in Ioc 0 c, u ^ (m - 1) = ∫ u in Ioc 0 c, g u * u ^ (m - 1) :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [hg1 u hu.2]
    have hpos : 0 < ∫ u in Ioc 0 c, u ^ (m - 1) := by
      rw [← intervalIntegral.integral_of_le hc.le, integral_pow]
      have : 0 < c ^ (m - 1 + 1) := by positivity
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        sub_zero]
      positivity
    rw [e1]
    refine hpos.trans_le (e2.le.trans ?_)
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall fun u (hu : u ∈ Ioc 0 c) ↦ Ioc_subset_Ioc_right hcS hu)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu ↦ ?_)
    exact mul_nonneg (flatTop_nonneg b a _) (pow_nonneg hu.1.le _)

end New.ShearPartition
