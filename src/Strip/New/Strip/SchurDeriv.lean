module

public import Strip.New.Strip.CovL2

set_option autoImplicit false

/-!
# Lemmas 5.1 and 5.2

* `New.IsDerivFamily`: a word family of continuous Bessel functions in `ℋ` with the chain rule
  (clauses (a), (b) of `New.RealPlace.HasSchurBoundPerLetterOn`, plus square integrability).
* **Lemma 5.1** (`New.IsDerivFamily.hasDerivAt_toH`): for `Y` in the Lie algebra of `G₁`,
  `s ↦ R(exp sY) V u` is differentiable in `ℋ` at `0` with derivative `∑ Y_ab V((a,b) :: u)`.
* **Lemma 5.2** (`New.IsDerivFamily.inner_cons_eq`): for an orthogonal projection `Q` of `L²(ν)`
  that commutes with right translation on `ℋ`,
  `⟪V (l :: u), Q V u'⟫ = -s_l ⟪V u, Q V (l† :: u')⟫`.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1000000

namespace New

open MeasureTheory Filter Topology Matrix Set
open scoped InnerProductSpace ENNReal Interval

/-! ### Cauchy–Schwarz for a lower integral -/

lemma sq_lintegral_le_measure_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ a, f a ∂μ) ^ 2 ≤ μ univ * ∫⁻ a, f a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ ↦ 1) (g := f) aemeasurable_const hf
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 : (∫⁻ a, f a ∂μ) ^ 2 ≤
      ((μ univ) ^ (1 / (2 : ℝ)) * (∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
  refine h2.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-- A word family in `ℋ` with the chain rule. -/
structure IsDerivFamily (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)) : Prop where
  l2 : ∀ u, IsBesselL2 rep (V u)
  deriv : ∀ (u : List 𝔰.EntryIndex) (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)
    (t : ℝ), HasDerivAt (fun s : ℝ ↦ (γ s).val.val) (γ t * X) t →
    HasDerivAt (V u ∘ γ) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: u) (γ t)) t

/-- The derivative `∑ Z_ab V ((a, b) :: u)` of the word family in the direction `Z`. -/
def letterSum (V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I))
    (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (u : List 𝔰.EntryIndex) (g : 𝔰.G₁) :
    EuclideanSpace ℂ I :=
  ∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, Z a b • V ((a, b) :: u) g

variable {V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)}

lemma continuous_letterSum (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (u : List 𝔰.EntryIndex) :
    Continuous (letterSum V Z u) := by
  unfold letterSum; fun_prop

lemma IsDerivFamily.letterSum_l2 (hV : IsDerivFamily rep V)
    (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (u : List 𝔰.EntryIndex) :
    IsBesselL2 rep (letterSum V Z u) := by
  classical
  have h1 : ∀ s : Finset 𝔰.BesselIndex, ∀ a, IsBesselL2 rep
      (fun g ↦ ∑ b ∈ s, Z a b • V ((a, b) :: u) g) := by
    intro s a
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simpa using (isBesselFunction_zero (I := I) (𝔰 := 𝔰) (rep := rep)), by simp⟩
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact ((hV.l2 _).const_smul (Z a b)).add ih
  have h2 : ∀ s : Finset 𝔰.BesselIndex, IsBesselL2 rep
      (fun g ↦ ∑ a ∈ s, ∑ b : 𝔰.BesselIndex, Z a b • V ((a, b) :: u) g) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simpa using (isBesselFunction_zero (I := I) (𝔰 := 𝔰) (rep := rep)), by simp⟩
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h1 _ a).add ih
  exact h2 Finset.univ

lemma toH_letterSum (hV : IsDerivFamily rep V) (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)
    (u : List 𝔰.EntryIndex) :
    toH (letterSum V Z u) = ∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
      Z a b • toH (V ((a, b) :: u)) := by
  unfold letterSum
  rw [toH_finsetSum _ fun a _ ↦ ?_]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [toH_finsetSum _ fun b _ ↦ ((hV.l2 _).const_smul _).memLp]
    exact Finset.sum_congr rfl fun b _ ↦ toH_smul (hV.l2 _).memLp _
  · have : MemLp (fun g ↦ ∑ b ∈ Finset.univ, Z a b • V ((a, b) :: u) g) 2 besselQuotMeasure := by
      have := memLp_finsetSum' (Finset.univ : Finset 𝔰.BesselIndex)
        (f := fun b g ↦ Z a b • V ((a, b) :: u) g) fun b _ ↦ ((hV.l2 _).const_smul _).memLp
      simpa [Finset.sum_fn] using this
    exact this

/-! ### Lemma 5.1 -/

section Lemma51

variable (hV : IsDerivFamily rep V) (Y : unitaryLie 𝔰.J₁) (u : List 𝔰.EntryIndex)

/-- The curve `s ↦ exp (s Y)` in `G₁`. -/
abbrev expCurve (Y : unitaryLie 𝔰.J₁) (s : ℝ) : 𝔰.G₁ := expU (s • Y)

lemma continuous_expCurve : Continuous (expCurve (𝔰 := 𝔰) Y) :=
  continuous_expU.comp (continuous_id.smul continuous_const)

lemma expCurve_zero : expCurve (𝔰 := 𝔰) Y 0 = 1 := by simp [expCurve]

include hV in
/-- The fundamental theorem of calculus along `τ ↦ g exp (τ Y)`. -/
lemma IsDerivFamily.integral_letterSum (g : 𝔰.G₁) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, (letterSum V Y.val u (g * expCurve Y τ) - letterSum V Y.val u g) =
      V u (g * expCurve Y t) - t • letterSum V Y.val u g - V u g := by
  have hcont : Continuous fun τ ↦ letterSum V Y.val u (g * expCurve Y τ) - letterSum V Y.val u g :=
    ((continuous_letterSum _ _).comp (continuous_const.mul (continuous_expCurve Y))).sub
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ ↦ V u (g * expCurve Y τ) - τ • letterSum V Y.val u g) (fun τ _ ↦ ?_)
    (hcont.intervalIntegrable _ _)]
  · simp [expCurve]
  · refine HasDerivAt.sub ?_ ((hasDerivAt_id τ).smul_const _ |>.congr_deriv (by simp))
    exact hV.deriv u (fun s ↦ g * expCurve Y s) Y.val τ (hasDerivAt_expU Y g τ)

include hV in
/-- The pointwise estimate behind Lemma 5.1:
`‖t⁻¹ (V u (g e_t) - V u g) - D g‖² ≤ |t|⁻¹ ∫_{Ι 0 t} ‖D (g e_τ) - D g‖²`. -/
lemma IsDerivFamily.enorm_sq_slope_le (g : 𝔰.G₁) {t : ℝ} (ht : t ≠ 0) :
    ‖t⁻¹ • (V u (g * expCurve Y t) - V u g) - letterSum V Y.val u g‖ₑ ^ 2 ≤
      (ENNReal.ofReal |t|)⁻¹ * ∫⁻ τ in Ι 0 t,
        ‖letterSum V Y.val u (g * expCurve Y τ) - letterSum V Y.val u g‖ₑ ^ 2 := by
  set h : ℝ → EuclideanSpace ℂ I :=
    fun τ ↦ letterSum V Y.val u (g * expCurve Y τ) - letterSum V Y.val u g with hh
  have hcont : Continuous h :=
    ((continuous_letterSum _ _).comp (continuous_const.mul (continuous_expCurve Y))).sub
      continuous_const
  have h_eq : t⁻¹ • (V u (g * expCurve Y t) - V u g) - letterSum V Y.val u g =
      t⁻¹ • ∫ τ in (0 : ℝ)..t, h τ := by
    rw [hh, hV.integral_letterSum Y u g t]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul]
    abel
  have hT : ENNReal.ofReal |t| ≠ 0 := by simpa using ht
  have hT' : ENNReal.ofReal |t| ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : ‖∫ τ in (0 : ℝ)..t, h τ‖ₑ ≤ ∫⁻ τ in Ι 0 t, ‖h τ‖ₑ := by
    rw [← ofReal_norm_eq_enorm, intervalIntegral.norm_integral_eq_norm_integral_uIoc,
      ofReal_norm_eq_enorm]
    exact enorm_integral_le_lintegral_enorm _
  have h2 := sq_lintegral_le_measure_mul (volume.restrict (Ι 0 t)) (f := fun τ ↦ ‖h τ‖ₑ)
    hcont.enorm.aemeasurable
  rw [Measure.restrict_apply_univ, Real.volume_uIoc, sub_zero] at h2
  rw [h_eq, enorm_smul, mul_pow]
  have h3 : ‖t⁻¹‖ₑ = (ENNReal.ofReal |t|)⁻¹ := by
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_inv, ENNReal.ofReal_inv_of_pos
      (abs_pos.2 ht)]
  rw [h3]
  calc (ENNReal.ofReal |t|)⁻¹ ^ 2 * ‖∫ τ in (0 : ℝ)..t, h τ‖ₑ ^ 2
      ≤ (ENNReal.ofReal |t|)⁻¹ ^ 2 * (ENNReal.ofReal |t| * ∫⁻ τ in Ι 0 t, ‖h τ‖ₑ ^ 2) := by
        gcongr; exact (pow_le_pow_left' h1 2).trans h2
    _ = (ENNReal.ofReal |t|)⁻¹ * ∫⁻ τ in Ι 0 t, ‖h τ‖ₑ ^ 2 := by
        rw [pow_two, ← mul_assoc, mul_assoc _ _ (ENNReal.ofReal |t|),
          ENNReal.inv_mul_cancel hT hT', mul_one]

include hV in
/-- **Lemma 5.1 (L² derivatives)**: `s ↦ R(exp sY) V u` is differentiable in `ℋ` at `0`, with
derivative `D_Y V u = ∑ Y_ab V ((a, b) :: u)`. The proof uses the strong continuity of right
translation (`New.IsBesselL2.tendsto_translate`) for `D_Y V u`. -/
theorem IsDerivFamily.hasDerivAt_toH :
    HasDerivAt (fun s : ℝ ↦ toH (fun g ↦ V u (g * expCurve Y s)))
      (toH (letterSum V Y.val u)) 0 := by
  set D := letterSum V Y.val u with hD
  have hDl2 : IsBesselL2 rep D := hV.letterSum_l2 _ u
  have hVl2 := hV.l2 u
  -- the integrated strong continuity
  set φ : ℝ → ℝ≥0∞ := fun τ ↦ ∫⁻ g, ‖D (g * expCurve Y τ) - D g‖ₑ ^ 2 ∂besselQuotMeasure
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by
    have h1 := hDl2.tendsto_translate (continuous_letterSum _ _)
      (γ := expCurve Y) (by simpa [expCurve_zero] using (continuous_expCurve Y).tendsto 0)
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1
    have h2 : Tendsto (fun τ ↦ ENNReal.ofReal (‖toH (fun g ↦ D (g * expCurve Y τ)) - toH D‖ ^ 2))
        (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp ((h1.pow 2))
      rw [show ENNReal.ofReal ((0 : ℝ) ^ 2) = 0 by simp] at this
      exact this
    refine h2.congr fun τ ↦ ?_
    rw [← toH_sub (hDl2.translate _).memLp hDl2.memLp,
      ofReal_norm_toH_sq ((hDl2.translate _).sub hDl2).memLp]
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ) < (ε / 2) ^ 2 := by positivity
  obtain ⟨δ, hδ, hδφ⟩ := Metric.eventually_nhds_iff.1
    ((ENNReal.tendsto_nhds_zero.1 hφ) (ENNReal.ofReal ((ε / 2) ^ 2)) (by simpa using hε2))
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hδ)] with t ht
  obtain ⟨ht0, htδ⟩ := ht
  have ht0' : t ≠ 0 := ht0
  simp only [dist_zero_right, norm_norm, zero_add]
  -- the slope as one class
  have h_slope : t⁻¹ • (toH (fun g ↦ V u (g * expCurve Y t)) -
        toH (fun g ↦ V u (g * expCurve Y 0))) - toH D =
      toH (fun g ↦ t⁻¹ • (V u (g * expCurve Y t) - V u g) - D g) := by
    simp only [expCurve_zero, mul_one]
    have e1 : (fun g ↦ t⁻¹ • (V u (g * expCurve Y t) - V u g) - D g) =
        (fun g ↦ ((t⁻¹ : ℝ) : ℂ) • (V u (g * expCurve Y t) - V u g) - D g) := by
      funext g; rw [Complex.coe_smul]
    rw [e1, toH_sub (((hVl2.translate _).sub hVl2).const_smul _).memLp hDl2.memLp,
      toH_smul ((hVl2.translate _).sub hVl2).memLp,
      toH_sub (hVl2.translate _).memLp hVl2.memLp, Complex.coe_smul]
    rfl
  have hmem : MemLp (fun g ↦ t⁻¹ • (V u (g * expCurve Y t) - V u g) - D g) 2
      besselQuotMeasure := by
    have := ((((hVl2.translate (expCurve Y t)).sub hVl2).const_smul ((t⁻¹ : ℝ) : ℂ)).sub
      hDl2).memLp
    simpa only [Complex.coe_smul] using this
  rw [h_slope]
  -- the integrated estimate
  have h_int : ∫⁻ g, ‖t⁻¹ • (V u (g * expCurve Y t) - V u g) - D g‖ₑ ^ 2 ∂besselQuotMeasure ≤
      ENNReal.ofReal ((ε / 2) ^ 2) := by
    have hT : ENNReal.ofReal |t| ≠ 0 := by simpa using ht0'
    have hmeas : Measurable fun p : 𝔰.G₁ × ℝ ↦
        ‖D (p.1 * expCurve Y p.2) - D p.1‖ₑ ^ 2 := by
      have : Continuous fun p : 𝔰.G₁ × ℝ ↦ D (p.1 * expCurve Y p.2) - D p.1 :=
        ((continuous_letterSum _ _).comp (continuous_fst.mul
          ((continuous_expCurve Y).comp continuous_snd))).sub
          ((continuous_letterSum _ _).comp continuous_fst)
      exact this.measurable.enorm.pow_const 2
    calc ∫⁻ g, ‖t⁻¹ • (V u (g * expCurve Y t) - V u g) - D g‖ₑ ^ 2 ∂besselQuotMeasure
        ≤ ∫⁻ g, (ENNReal.ofReal |t|)⁻¹ * (∫⁻ τ in Ι 0 t,
            ‖D (g * expCurve Y τ) - D g‖ₑ ^ 2) ∂besselQuotMeasure :=
          lintegral_mono fun g ↦ hV.enorm_sq_slope_le Y u g ht0'
      _ = (ENNReal.ofReal |t|)⁻¹ * ∫⁻ τ in Ι 0 t, φ τ := by
          rw [lintegral_const_mul _
            (hmeas.lintegral_prod_right' (ν := volume.restrict (Ι 0 t)))]
          congr 1
          exact lintegral_lintegral_swap (f := fun g τ ↦ ‖D (g * expCurve Y τ) - D g‖ₑ ^ 2)
            hmeas.aemeasurable
      _ ≤ (ENNReal.ofReal |t|)⁻¹ * ∫⁻ _ in Ι 0 t, ENNReal.ofReal ((ε / 2) ^ 2) := by
          refine mul_le_mul' le_rfl (setLIntegral_mono measurable_const fun τ hτ ↦ hδφ ?_)
          have h5 := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hτ)
          simp only [sub_zero] at h5
          have h6 : |t| < δ := by simpa using htδ
          rw [dist_zero_right, Real.norm_eq_abs]
          exact h5.trans_lt h6
      _ = ENNReal.ofReal ((ε / 2) ^ 2) := by
          rw [setLIntegral_const, Real.volume_uIoc, sub_zero,
            mul_comm (ENNReal.ofReal ((ε / 2) ^ 2)), ← mul_assoc,
            ENNReal.inv_mul_cancel hT ENNReal.ofReal_ne_top, one_mul]
  rw [norm_toH_eq_sqrt hmem]
  calc Real.sqrt (∫⁻ g, ‖t⁻¹ • (V u (g * expCurve Y t) - V u g) - D g‖ₑ ^ 2
        ∂besselQuotMeasure).toReal
      ≤ Real.sqrt ((ε / 2) ^ 2) := by
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) h_int
    _ = ε / 2 := Real.sqrt_sq (by positivity)
    _ < ε := by linarith

end Lemma51

/-! ### The dagger -/

/-- The involution of the basis given by `J₁`: `e_a ↔ e*_a`, the middle indices fixed. -/
def Shape.starIdx (𝔰 : Shape) : 𝔰.BesselIndex → 𝔰.BesselIndex
  | .inl a => .inr (.inr a)
  | .inr (.inl m) => .inr (.inl m)
  | .inr (.inr a) => .inl a

/-- The diagonal sign of `J₁` along the involution: `-1` at `z`, `1` elsewhere. -/
def Shape.jSign (𝔰 : Shape) : 𝔰.BesselIndex → ℂ
  | .inr (.inl (.inr _)) => -1
  | _ => 1

@[simp] lemma Shape.starIdx_starIdx (x : 𝔰.BesselIndex) : 𝔰.starIdx (𝔰.starIdx x) = x := by
  rcases x with a | m | a <;> rfl

@[simp] lemma Shape.jSign_starIdx (x : 𝔰.BesselIndex) : 𝔰.jSign (𝔰.starIdx x) = 𝔰.jSign x := by
  rcases x with a | (k | u) | a <;> rfl

lemma Shape.norm_jSign (x : 𝔰.BesselIndex) : ‖𝔰.jSign x‖ = 1 := by
  rcases x with a | (k | u) | a <;> simp [Shape.jSign]

lemma Shape.starIdx_eq_iff {x y : 𝔰.BesselIndex} : 𝔰.starIdx x = y ↔ x = 𝔰.starIdx y := by
  constructor <;> rintro rfl <;> simp

/-- `J₁` is the signed permutation matrix of the involution. -/
lemma Shape.J₁_apply (x y : 𝔰.BesselIndex) :
    𝔰.J₁ x y = if x = 𝔰.starIdx y then 𝔰.jSign y else 0 := by
  rcases x with a | (k | u) | a <;> rcases y with b | (k' | u') | b <;>
    simp [Shape.J₁, Shape.Form.splitGram, Floors.hyperbolicGram, Shape.middleGram, Shape.starIdx,
      Shape.jSign, Matrix.one_apply, Matrix.fromBlocks, Matrix.fromCols, Matrix.fromRows,
      eq_comm, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply] <;> rfl

/-- `l† = (b*, a*)`. -/
def Shape.dagger (𝔰 : Shape) (l : 𝔰.EntryIndex) : 𝔰.EntryIndex := (𝔰.starIdx l.2, 𝔰.starIdx l.1)

/-- `s_l = -j_a j_b`. -/
def Shape.letterSign (𝔰 : Shape) (l : 𝔰.EntryIndex) : ℂ := -(𝔰.jSign l.1 * 𝔰.jSign l.2)

lemma Shape.norm_letterSign (l : 𝔰.EntryIndex) : ‖𝔰.letterSign l‖ = 1 := by
  simp [Shape.letterSign, Shape.norm_jSign]

/-- The conjugation `σ Z = -J₁ Zᴴ J₁` of `gl_r(ℂ)` whose fixed space is the Lie algebra of `G₁`. -/
def Shape.sigma (𝔰 : Shape) (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :
    Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := -(𝔰.J₁ * Zᴴ * 𝔰.J₁)

lemma Shape.J₁_mul_mul_J₁_apply (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (x y : 𝔰.BesselIndex) :
    (𝔰.J₁ * M * 𝔰.J₁) x y = 𝔰.jSign x * M (𝔰.starIdx x) (𝔰.starIdx y) * 𝔰.jSign y := by
  have hx : ∀ p, (x = 𝔰.starIdx p) ↔ (p = 𝔰.starIdx x) := fun p ↦ by
    rw [← Shape.starIdx_eq_iff, eq_comm]
  have hy : ∀ q, (q = 𝔰.starIdx y) ↔ (q = 𝔰.starIdx y) := fun q ↦ Iff.rfl
  simp only [Matrix.mul_apply, Shape.J₁_apply, hx, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Shape.jSign_starIdx]

/-- **`σ(E_ab) = s_l E_{l†}`.** -/
lemma Shape.sigma_single (a b : 𝔰.BesselIndex) :
    𝔰.sigma (Matrix.single a b 1) =
      𝔰.letterSign (a, b) • Matrix.single (𝔰.starIdx b) (𝔰.starIdx a) 1 := by
  ext x y
  have e1 : (a = 𝔰.starIdx y) ↔ (y = 𝔰.starIdx a) := by rw [← Shape.starIdx_eq_iff, eq_comm]
  have e2 : (b = 𝔰.starIdx x) ↔ (x = 𝔰.starIdx b) := by rw [← Shape.starIdx_eq_iff, eq_comm]
  simp only [Shape.sigma, Matrix.neg_apply, Shape.J₁_mul_mul_J₁_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply, Matrix.smul_apply, Shape.letterSign, smul_eq_mul, e1, e2]
  by_cases h : x = 𝔰.starIdx b ∧ y = 𝔰.starIdx a
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, if_true, star_one, mul_one, Shape.jSign_starIdx]
    ring
  · have h' : ¬ (y = 𝔰.starIdx a ∧ x = 𝔰.starIdx b) := fun h2 ↦ h ⟨h2.2, h2.1⟩
    simp [h, h']
    try (intro h1 h2; exact absurd ⟨h1.symm, h2.symm⟩ h)

lemma Shape.sigma_conjTranspose_mul_J₁ (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :
    (𝔰.sigma Z)ᴴ * 𝔰.J₁ = -(𝔰.J₁ * Z) := by
  have hJ : IsHermitianInvolution 𝔰.J₁ := inferInstance
  have hH : 𝔰.J₁ᴴ = 𝔰.J₁ := hJ.isHermitian
  have hJJ : 𝔰.J₁ * 𝔰.J₁ = 1 := hJ.mul_self
  simp only [Shape.sigma, conjTranspose_neg, conjTranspose_mul, hH, conjTranspose_conjTranspose,
    Matrix.neg_mul]
  simp only [Matrix.mul_assoc, hJJ, Matrix.mul_one]

lemma Shape.J₁_mul_sigma (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :
    𝔰.J₁ * 𝔰.sigma Z = -(Zᴴ * 𝔰.J₁) := by
  have hJ : IsHermitianInvolution 𝔰.J₁ := inferInstance
  have hJJ : 𝔰.J₁ * 𝔰.J₁ = 1 := hJ.mul_self
  simp only [Shape.sigma, Matrix.mul_neg]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]

lemma Shape.add_sigma_mem (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :
    (2⁻¹ : ℂ) • (Z + 𝔰.sigma Z) ∈ unitaryLie 𝔰.J₁ := by
  change ((2⁻¹ : ℂ) • (Z + 𝔰.sigma Z))ᴴ * 𝔰.J₁ + 𝔰.J₁ * ((2⁻¹ : ℂ) • (Z + 𝔰.sigma Z)) = 0
  have hs : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  rw [conjTranspose_smul, conjTranspose_add, Matrix.smul_mul, Matrix.add_mul,
    Shape.sigma_conjTranspose_mul_J₁, Matrix.mul_smul, Matrix.mul_add, Shape.J₁_mul_sigma, hs,
    ← smul_add]
  convert smul_zero (2⁻¹ : ℂ) using 2
  abel

lemma Shape.sub_sigma_mem (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :
    (-Complex.I / 2) • (Z - 𝔰.sigma Z) ∈ unitaryLie 𝔰.J₁ := by
  change ((-Complex.I / 2) • (Z - 𝔰.sigma Z))ᴴ * 𝔰.J₁ +
    𝔰.J₁ * ((-Complex.I / 2) • (Z - 𝔰.sigma Z)) = 0
  have hs : star (-Complex.I / 2) = -(-Complex.I / 2) := by
    simp [Complex.ext_iff] <;> norm_num
  rw [conjTranspose_smul, conjTranspose_sub, Matrix.smul_mul, Matrix.sub_mul,
    Shape.sigma_conjTranspose_mul_J₁, Matrix.mul_smul, Matrix.mul_sub, Shape.J₁_mul_sigma, hs,
    neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm (𝔰.J₁ * Z), neg_add_cancel]

/-! ### Lemma 5.2 -/

/-- A projection of `L²(ν)` that is orthogonal and commutes with right translation on `ℋ`, in the
form `⟪R(a) F, Q R(a) G⟫ = ⟪F, Q G⟫`. -/
structure IsInvariantProj (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (Q : BesselL2 𝔰 I →L[ℂ] BesselL2 𝔰 I) : Prop where
  orth : SchurInterp.IsOrthProj Q
  invariant : ∀ (F G : 𝔰.G₁ → EuclideanSpace ℂ I), IsBesselL2 rep F → IsBesselL2 rep G →
    ∀ a : 𝔰.G₁, ⟪toH (fun g ↦ F (g * a)), Q (toH (fun g ↦ G (g * a)))⟫_ℂ = ⟪toH F, Q (toH G)⟫_ℂ

variable {Q : BesselL2 𝔰 I →L[ℂ] BesselL2 𝔰 I} (hV : IsDerivFamily rep V)

/-- The vector `∑ Z_ab V ((a, b) :: u)` of `L²(ν)`, linear in `Z`. -/
def letterVec (V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I))
    (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (u : List 𝔰.EntryIndex) : BesselL2 𝔰 I :=
  ∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, Z a b • toH (V ((a, b) :: u))

lemma letterVec_add_smul (Z Z' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (c : ℂ)
    (u : List 𝔰.EntryIndex) :
    letterVec V (Z + c • Z') u = letterVec V Z u + c • letterVec V Z' u := by
  simp only [letterVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

lemma letterVec_sub_smul (Z Z' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (c : ℂ)
    (u : List 𝔰.EntryIndex) :
    letterVec V (Z - c • Z') u = letterVec V Z u - c • letterVec V Z' u := by
  simp only [letterVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_smul, mul_smul,
    Finset.sum_sub_distrib, Finset.smul_sum]

lemma letterVec_single (a b : 𝔰.BesselIndex) (c : ℂ) (u : List 𝔰.EntryIndex) :
    letterVec V (c • Matrix.single a b 1) u = c • toH (V ((a, b) :: u)) := by
  unfold letterVec
  rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
    simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun y _ hy ↦ by simp [Matrix.single_apply, Ne.symm hy]) (by simp)]
  simp

include hV in
/-- **Lemma 5.2, real directions**: `⟪D_Y V u, Q V u'⟫ + ⟪V u, Q D_Y V u'⟫ = 0` for `Y ∈ 𝔤`. -/
lemma IsDerivFamily.inner_letterVec_add (hQ : IsInvariantProj rep Q) (Y : unitaryLie 𝔰.J₁)
    (u u' : List 𝔰.EntryIndex) :
    ⟪letterVec V Y.val u, Q (toH (V u'))⟫_ℂ + ⟪toH (V u), Q (letterVec V Y.val u')⟫_ℂ = 0 := by
  have h := SchurInterp.inner_deriv_add_inner_deriv_eq_zero Q (hV.hasDerivAt_toH Y u)
    (hV.hasDerivAt_toH Y u') fun s ↦ ?_
  · simp only [expCurve_zero, mul_one, toH_letterSum hV] at h
    simp only [letterVec]
    convert h using 4
  · rw [hQ.invariant _ _ (hV.l2 u) (hV.l2 u') (expCurve Y s)]
    simp [expCurve_zero]

include hV in
/-- **Lemma 5.2, complex directions**: `⟪D_Z V u, Q V u'⟫ = -⟪V u, Q D_{σZ} V u'⟫`. -/
lemma IsDerivFamily.inner_letterVec_eq (hQ : IsInvariantProj rep Q)
    (Z : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (u u' : List 𝔰.EntryIndex) :
    ⟪letterVec V Z u, Q (toH (V u'))⟫_ℂ = -⟪toH (V u), Q (letterVec V (𝔰.sigma Z) u')⟫_ℂ := by
  set X : unitaryLie 𝔰.J₁ := ⟨_, 𝔰.add_sigma_mem Z⟩
  set Y : unitaryLie 𝔰.J₁ := ⟨_, 𝔰.sub_sigma_mem Z⟩
  have hZ : Z = X.val + Complex.I • Y.val := by
    simp only [X, Y, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp
    ring_nf
    simp [Complex.I_sq]; ring
  have hσ : 𝔰.sigma Z = X.val - Complex.I • Y.val := by
    simp only [X, Y, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp
    ring_nf
    simp [Complex.I_sq]; ring
  have hX := hV.inner_letterVec_add hQ X u u'
  have hY := hV.inner_letterVec_add hQ Y u u'
  rw [hσ, letterVec_sub_smul, map_sub, map_smul, inner_sub_right, inner_smul_right, hZ,
    letterVec_add_smul, inner_add_left, inner_smul_left]
  rw [← eq_neg_iff_add_eq_zero] at hX hY
  rw [hX, hY]
  simp only [Complex.conj_I]
  ring

include hV in
/-- **Lemma 5.2**: for every letter `l` and words `u`, `u'`,
`⟪V (l :: u), Q V u'⟫ = -s_l ⟪V u, Q V (l† :: u')⟫`. -/
theorem IsDerivFamily.inner_cons_eq (hQ : IsInvariantProj rep Q) (l : 𝔰.EntryIndex)
    (u u' : List 𝔰.EntryIndex) :
    ⟪toH (V (l :: u)), Q (toH (V u'))⟫_ℂ =
      -(𝔰.letterSign l) * ⟪toH (V u), Q (toH (V (𝔰.dagger l :: u')))⟫_ℂ := by
  obtain ⟨a, b⟩ := l
  have h := hV.inner_letterVec_eq hQ (Matrix.single a b 1) u u'
  have h1 : letterVec V (Matrix.single a b 1) u = toH (V ((a, b) :: u)) := by
    simpa using letterVec_single (V := V) a b 1 u
  rw [h1, Shape.sigma_single, letterVec_single] at h
  rw [h, map_smul, inner_smul_right]
  simp [Shape.dagger]

include hV in
/-- **Proposition 5.3 (interpolation)** for a word family:
`‖Q V w‖² ≤ ‖Q V []‖ · ‖V (w†w)‖`. -/
theorem IsDerivFamily.norm_sq_proj_le (hQ : IsInvariantProj rep Q) (w : List 𝔰.EntryIndex) :
    ‖Q (toH (V w))‖ ^ 2 ≤ ‖Q (toH (V []))‖ * ‖toH (V ((w.map 𝔰.dagger).reverse ++ w))‖ :=
  SchurInterp.norm_sq_proj_word_le hQ.orth (fun w ↦ toH (V w)) 𝔰.dagger 𝔰.letterSign
    𝔰.norm_letterSign (fun l u u' ↦ hV.inner_cons_eq hQ l u u') w

end New
