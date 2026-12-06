module

public import Strip.New.Strip.Cover.SepFibre

set_option autoImplicit false

/-! # Cauchy–Schwarz over the fibres, the fibre volume, `Γ_W`

* `fibre_cost_CS`: the right side of `smoothNodeSep_cost_fibre` is at most
  `((b+R)^{d₁}(2R_s+1)^{#ι} m(univ))^{1/2}·ω₁·(∫_{B_b} g²)^{1/2}·(∫_{B_b} β^{d₁})^{1/2}`
  (`ω₁ = |B^{E₁}_1|`), by `(β + R) ≤ b + R` and Cauchy–Schwarz in `t`. No centre needs to coincide:
  each factor is integrated separately (no rearrangement is needed).
* `fibre_volume`: `ω₁·∫_{B_b} β(t)^{d₁} dt = |{(s, t) : |s|² + |t|² ≤ b²}|` (slice formula).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {X : Type*} [MeasurableSpace X]

/-- The radial ball of the product `{(s, t) : |s|² + |t|² ≤ r²}`. -/
def radBall (E₁ E₂ : Type) [Norm E₁] [Norm E₂] (r : ℝ) : Set (E₁ × E₂) :=
  {z | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ r ^ 2}

omit [MeasurableSpace E₂] [BorelSpace E₂] in
lemma continuous_fibreRad (b : ℝ) : Continuous (fibreRad (E₂ := E₂) b) := by
  unfold fibreRad; fun_prop

omit [MeasurableSpace E₂] [BorelSpace E₂] in
lemma fibreRad_nonneg (b : ℝ) (t : E₂) : 0 ≤ fibreRad b t := Real.sqrt_nonneg _

omit [MeasurableSpace E₂] [BorelSpace E₂] in
lemma fibreRad_le {b : ℝ} (hb : 0 ≤ b) (t : E₂) : fibreRad b t ≤ b := by
  unfold fibreRad
  rw [Real.sqrt_le_left hb]; nlinarith [sq_nonneg ‖t‖]

/-- **The fibre volume** (slice formula). -/
theorem fibre_volume {μ₂ : Measure E₂} [SFinite μ₂] {b : ℝ} (hb : 0 ≤ b) :
    (volume : Measure E₁) (ball 0 1) *
        ∫⁻ t, (closedBall (0 : E₂) b).indicator
          (fun t ↦ ENNReal.ofReal (fibreRad b t ^ Module.finrank ℝ E₁)) t ∂μ₂ =
      ((volume : Measure E₁).prod μ₂) (radBall E₁ E₂ b) := by
  have hm : MeasurableSet (radBall E₁ E₂ b) :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.prod_apply_symm hm, ← lintegral_const_mul' _ _ measure_ball_lt_top.ne]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : ‖t‖ ≤ b
  · rw [indicator_of_mem (by simpa using ht)]
    have hs : (fun s : E₁ ↦ (s, t)) ⁻¹' radBall E₁ E₂ b = closedBall 0 (fibreRad b t) := by
      ext s
      have h0 : 0 ≤ b ^ 2 - ‖t‖ ^ 2 := by have := norm_nonneg t; nlinarith
      simp only [radBall, mem_preimage, mem_setOf_eq, mem_closedBall, dist_zero_right, fibreRad,
        Real.le_sqrt (norm_nonneg _) h0]
      constructor <;> intro h <;> linarith
    rw [hs, Measure.addHaar_closedBall _ _ (fibreRad_nonneg b t), mul_comm]
  · rw [indicator_of_notMem (by simpa using ht), mul_zero]
    have hs : (fun s : E₁ ↦ (s, t)) ⁻¹' radBall E₁ E₂ b = ∅ := by
      ext s
      simp only [radBall, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      push Not at ht
      have := norm_nonneg t
      nlinarith [sq_nonneg ‖s‖]
    rw [hs, measure_empty]

/-- **Cauchy–Schwarz over the fibres**. -/
theorem fibre_cost_CS {ι : Type} [Fintype ι] (m : Measure X) {μ₂ : Measure E₂} {b R Rs : ℝ}
    (hb : 0 ≤ b) (hR : 0 ≤ R) {g : E₂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, (closedBall (0 : E₂) b).indicator (fun t ↦ g t *
        ((volume (closedBall (0 : E₁) (fibreRad b t + R)) *
          ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι) ^ (1 / 2 : ℝ) *
          (m univ * volume (closedBall (0 : E₁) (fibreRad b t))) ^ (1 / 2 : ℝ))) t ∂μ₂ ≤
      (ENNReal.ofReal ((b + R) ^ Module.finrank ℝ E₁) *
          ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι * m univ) ^ (1 / 2 : ℝ) *
        (volume : Measure E₁) (ball 0 1) *
        ((∫⁻ t, (closedBall (0 : E₂) b).indicator (fun t ↦ g t ^ 2) t ∂μ₂) ^ (1 / 2 : ℝ) *
          (∫⁻ t, (closedBall (0 : E₂) b).indicator
            (fun t ↦ ENNReal.ofReal (fibreRad b t ^ Module.finrank ℝ E₁)) t ∂μ₂) ^ (1 / 2 : ℝ)) := by
  set d := Module.finrank ℝ E₁
  set ω := (volume : Measure E₁) (ball 0 1)
  set K := (ENNReal.ofReal ((b + R) ^ d) * ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι *
    m univ) ^ (1 / 2 : ℝ) * ω
  set Bb := closedBall (0 : E₂) b
  set G : E₂ → ℝ≥0∞ := Bb.indicator g
  set H : E₂ → ℝ≥0∞ := Bb.indicator (fun t ↦ ENNReal.ofReal (fibreRad b t ^ d) ^ (1 / 2 : ℝ))
  have hBm : MeasurableSet Bb := isClosed_closedBall.measurableSet
  have hβm : Measurable fun t : E₂ ↦ ENNReal.ofReal (fibreRad b t ^ d) :=
    ENNReal.measurable_ofReal.comp ((continuous_fibreRad b).measurable.pow_const d)
  have hsq : ∀ y : ℝ≥0∞, y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := fun y ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  -- pointwise bound
  have hpt : ∀ t, (closedBall (0 : E₂) b).indicator (fun t ↦ g t *
      ((volume (closedBall (0 : E₁) (fibreRad b t + R)) *
        ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι) ^ (1 / 2 : ℝ) *
        (m univ * volume (closedBall (0 : E₁) (fibreRad b t))) ^ (1 / 2 : ℝ))) t ≤
      K * (G t * H t) := by
    intro t
    by_cases ht : t ∈ Bb
    · have ht' : t ∈ closedBall (0 : E₂) b := ht
      rw [indicator_of_mem ht']
      simp only [G, H, indicator_of_mem ht]
      have h0 := fibreRad_nonneg b t
      have hle : fibreRad b t + R ≤ b + R := by linarith [fibreRad_le hb t]
      rw [Measure.addHaar_closedBall _ _ (by linarith), Measure.addHaar_closedBall _ _ h0]
      calc g t * ((ENNReal.ofReal ((fibreRad b t + R) ^ d) * ω *
            ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι) ^ (1 / 2 : ℝ) *
            (m univ * (ENNReal.ofReal (fibreRad b t ^ d) * ω)) ^ (1 / 2 : ℝ))
          ≤ g t * ((ENNReal.ofReal ((b + R) ^ d) * ω *
            ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι) ^ (1 / 2 : ℝ) *
            (m univ * (ENNReal.ofReal (fibreRad b t ^ d) * ω)) ^ (1 / 2 : ℝ)) := by
            gcongr
        _ = (ENNReal.ofReal ((b + R) ^ d) * ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι *
              m univ) ^ (1 / 2 : ℝ) * (ω ^ (1 / 2 : ℝ) * ω ^ (1 / 2 : ℝ)) *
            (g t * ENNReal.ofReal (fibreRad b t ^ d) ^ (1 / 2 : ℝ)) := by
            simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            ring
        _ = K * (g t * ENNReal.ofReal (fibreRad b t ^ d) ^ (1 / 2 : ℝ)) := by
            rw [hsq]
    · have ht' : t ∉ closedBall (0 : E₂) b := ht
      rw [indicator_of_notMem ht']
      exact zero_le
  have hGm : Measurable G := hg.indicator hBm
  have hHm : Measurable H := (hβm.pow_const _).indicator hBm
  calc _ ≤ ∫⁻ t, K * (G t * H t) ∂μ₂ := lintegral_mono hpt
    _ = K * ∫⁻ t, (G * H) t ∂μ₂ := lintegral_const_mul _ (hGm.mul hHm)
    _ ≤ K * ((∫⁻ t, G t ^ (2 : ℝ) ∂μ₂) ^ (1 / 2 : ℝ) * (∫⁻ t, H t ^ (2 : ℝ) ∂μ₂) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ₂ Real.HolderConjugate.two_two
          hGm.aemeasurable hHm.aemeasurable
    _ = _ := by
        have e1 : ∀ t, G t ^ (2 : ℝ) = Bb.indicator (fun t ↦ g t ^ 2) t := by
          intro t; by_cases ht : t ∈ Bb <;> simp [G, ht]
        have e2 : ∀ t, H t ^ (2 : ℝ) = Bb.indicator (fun t ↦ ENNReal.ofReal (fibreRad b t ^ d)) t := by
          intro t; by_cases ht : t ∈ Bb
          · simp only [H, indicator_of_mem ht, ENNReal.rpow_two]
            rw [sq, hsq]
          · simp [H, ht]
        simp_rw [e1, e2]

end New.Strip34.Cover
