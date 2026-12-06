module

public import Strip.New.Strip.Cover.SepFibre2

set_option autoImplicit false

/-! # The `q`-side integral, `Γ_W`, and the normalised fibred cost

`E₂ = P ⊕ W` (`WithLp 2 (P × W)`), the `q`-side `⊥`-centre `c ∈ P` is `θ`-constant, `W` is the
orbit-varying block.

* `qInt_le`: if `g(t)² ≤ M·1[|t_P − c| ≤ a]·α(t_P − c)^{d₁}` (`α = fibreRad a`), then
  `∫_{B_b} g² ≤ M·|B^W_b|·∫_{B^P_a} α^{d₁}` (drop `|t_W| ≤ b` to `|t_W| ≤ b`, translate by `c`).
* `radBall_smul_volume`: `|radBall E₁ P r| = r^{d₁+d_P}·|radBall E₁ P 1|`.
* `radBall_ratio`: `|B^W_b|·|radBall E₁ P a| ≤ Γ·|radBall E₁ E₂ b|`,
  `Γ = (a/b)^{d₁+d_P}/((1−ε²)^{(d₁+d_P)/2} ε^{d_W})`, from
  `radBall E₁ E₂ b ⊇ radBall E₁ P ((1−ε²)^{1/2} b) × B^W_{εb}`.
* **`smoothNodeSep_cost_fibre'`**: `|B_b|⁻¹·cost ≤ ((b+R)^{d₁}(2R_s+1)^{#ι} m(univ)·M·Γ)^{1/2}`
  (`|B_b| = |radBall E₁ E₂ b|`, the `N̂`-ball under the block isometry).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set
open scoped Pointwise

namespace New.Strip34.Cover

open scoped Classical

variable {E₁ P W : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  {X : Type*} [MeasurableSpace X]

/-- **The `q`-side integral.** -/
theorem qInt_le {b a : ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤) {c : P} {g : WithLp 2 (P × W) → ℝ≥0∞}
    (hg2 : ∀ t : WithLp 2 (P × W), g t ^ 2 ≤ M * (closedBall c a).indicator
      (fun tP ↦ ENNReal.ofReal (fibreRad a (tP - c) ^ Module.finrank ℝ E₁)) t.fst) :
    ∫⁻ t, (closedBall (0 : WithLp 2 (P × W)) b).indicator (fun t ↦ g t ^ 2) t ≤
      M * (volume (closedBall (0 : W) b) *
        ∫⁻ tP, (closedBall (0 : P) a).indicator
          (fun tP ↦ ENNReal.ofReal (fibreRad a tP ^ Module.finrank ℝ E₁)) tP) := by
  set d := Module.finrank ℝ E₁
  set h : P → ℝ≥0∞ := fun tP ↦ ENNReal.ofReal (fibreRad a tP ^ d)
  have hh : Measurable h := ENNReal.measurable_ofReal.comp ((continuous_fibreRad a).measurable.pow_const d)
  set F : P → ℝ≥0∞ := (closedBall c a).indicator (fun tP ↦ h (tP - c))
  have hF : Measurable F :=
    (hh.comp (measurable_id.sub_const c)).indicator isClosed_closedBall.measurableSet
  set Iw : W → ℝ≥0∞ := (closedBall (0 : W) b).indicator 1
  have hIw : Measurable Iw := measurable_one.indicator isClosed_closedBall.measurableSet
  have hpt : ∀ t : WithLp 2 (P × W),
      (closedBall (0 : WithLp 2 (P × W)) b).indicator (fun t ↦ g t ^ 2) t ≤
        M * (F t.fst * Iw t.snd) := by
    intro t
    by_cases ht : t ∈ closedBall (0 : WithLp 2 (P × W)) b
    · rw [indicator_of_mem ht]
      have hw : t.snd ∈ closedBall (0 : W) b := by
        simp only [mem_closedBall, dist_zero_right] at ht ⊢
        have h1 := WithLp.prod_norm_sq_eq_of_L2 t
        have : ‖t.snd‖ ^ 2 ≤ ‖t‖ ^ 2 := by rw [h1]; nlinarith [sq_nonneg ‖t.fst‖]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this |>.trans ht
      simp only [Iw, indicator_of_mem hw, Pi.one_apply, mul_one]
      exact hg2 t
    · rw [indicator_of_notMem ht]; exact zero_le
  calc ∫⁻ t, (closedBall (0 : WithLp 2 (P × W)) b).indicator (fun t ↦ g t ^ 2) t
      ≤ ∫⁻ t : WithLp 2 (P × W), M * (F t.fst * Iw t.snd) := lintegral_mono hpt
    _ = ∫⁻ z : P × W, M * (F z.1 * Iw z.2) := by
        have hm : Measurable fun t : WithLp 2 (P × W) ↦ M * (F t.fst * Iw t.snd) :=
          measurable_const.mul ((hF.comp (measurable_fst.comp
            (MeasurableEquiv.toLp 2 (P × W)).symm.measurable)).mul
            (hIw.comp (measurable_snd.comp (MeasurableEquiv.toLp 2 (P × W)).symm.measurable)))
        rw [← (WithLp.volume_preserving_toLp (U := P) (V := W)).lintegral_comp hm]
        rfl
    _ = M * ∫⁻ z : P × W, F z.1 * Iw z.2 :=
        lintegral_const_mul _ ((hF.comp measurable_fst).mul (hIw.comp measurable_snd))
    _ = M * ((∫⁻ tP, F tP) * ∫⁻ w, Iw w) := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul hF.aemeasurable hIw.aemeasurable]
    _ = _ := by
        have e1 : ∫⁻ w, Iw w = volume (closedBall (0 : W) b) :=
          lintegral_indicator_one isClosed_closedBall.measurableSet
        have e2 : ∫⁻ tP, F tP = ∫⁻ tP, (closedBall (0 : P) a).indicator h tP := by
          have : ∀ tP, F tP = ((closedBall (0 : P) a).indicator h) (tP - c) := by
            intro tP
            by_cases hm : tP ∈ closedBall c a
            · have hm' : tP - c ∈ closedBall (0 : P) a := by
                simpa [mem_closedBall, dist_eq_norm] using hm
              simp [F, indicator_of_mem hm, indicator_of_mem hm']
            · have hm' : tP - c ∉ closedBall (0 : P) a := by
                simpa [mem_closedBall, dist_eq_norm] using hm
              simp [F, indicator_of_notMem hm, indicator_of_notMem hm']
          simp_rw [this]
          exact lintegral_sub_right_eq_self _ c
        rw [e1, e2, mul_comm (∫⁻ tP, _)]

/-- `radBall` scales. -/
lemma radBall_smul {r : ℝ} (hr : 0 < r) : radBall E₁ P r = r • radBall E₁ P 1 := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [radBall, mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hr, mul_pow, one_pow]
  rw [← mul_add, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]

lemma radBall_volume {r : ℝ} (hr : 0 < r) :
    ((volume : Measure E₁).prod (volume : Measure P)) (radBall E₁ P r) =
      ENNReal.ofReal (r ^ (Module.finrank ℝ E₁ + Module.finrank ℝ P)) *
        ((volume : Measure E₁).prod (volume : Measure P)) (radBall E₁ P 1) := by
  rw [radBall_smul hr, Measure.addHaar_smul, Module.finrank_prod, abs_of_nonneg (by positivity)]

/-- **The `Γ_W` comparison.** -/
theorem radBall_ratio {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 < ε) (hε1 : ε < 1) :
    volume (closedBall (0 : W) b) *
        ((volume : Measure E₁).prod (volume : Measure P)) (radBall E₁ P a) ≤
      ENNReal.ofReal ((a / b) ^ (Module.finrank ℝ E₁ + Module.finrank ℝ P) /
          (√(1 - ε ^ 2) ^ (Module.finrank ℝ E₁ + Module.finrank ℝ P) *
            ε ^ Module.finrank ℝ W)) *
        ((volume : Measure E₁).prod (volume : Measure (WithLp 2 (P × W))))
          (radBall E₁ (WithLp 2 (P × W)) b) := by
  set dVP := Module.finrank ℝ E₁ + Module.finrank ℝ P
  set dW := Module.finrank ℝ W
  set r₁ := √(1 - ε ^ 2) * b
  have hs0 : 0 < 1 - ε ^ 2 := by nlinarith
  have hsq : √(1 - ε ^ 2) ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt hs0.le
  have hr₁ : 0 < r₁ := by positivity
  set U := ((volume : Measure E₁).prod (volume : Measure P)) (radBall E₁ P 1)
  set ωW := (volume : Measure W) (ball 0 1)
  -- the inclusion
  set φ : (E₁ × P) × W → E₁ × WithLp 2 (P × W) := fun z ↦ (z.1.1, WithLp.toLp 2 (z.1.2, z.2))
  have hφ : MeasurePreserving φ (((volume : Measure E₁).prod (volume : Measure P)).prod
      (volume : Measure W)) ((volume : Measure E₁).prod (volume : Measure (WithLp 2 (P × W)))) := by
    have h1 := measurePreserving_prodAssoc (volume : Measure E₁) (volume : Measure P)
      (volume : Measure W)
    have h2 := (MeasurePreserving.id (volume : Measure E₁)).prod
      (WithLp.volume_preserving_toLp (U := P) (V := W))
    convert h2.comp h1 using 1
    funext z; rfl
  have hsub : radBall E₁ P r₁ ×ˢ closedBall (0 : W) (ε * b) ⊆
      φ ⁻¹' radBall E₁ (WithLp 2 (P × W)) b := by
    rintro ⟨⟨s, t⟩, w⟩ ⟨h1, h2⟩
    simp only [radBall, mem_setOf_eq, mem_closedBall, dist_zero_right] at h1 h2
    simp only [mem_preimage, radBall, mem_setOf_eq, φ]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have hw : ‖w‖ ^ 2 ≤ (ε * b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have : r₁ ^ 2 = (1 - ε ^ 2) * b ^ 2 := by rw [mul_pow, hsq]
    nlinarith
  have hlow : ((volume : Measure E₁).prod (volume : Measure P)) (radBall E₁ P r₁) *
      volume (closedBall (0 : W) (ε * b)) ≤
      ((volume : Measure E₁).prod (volume : Measure (WithLp 2 (P × W))))
        (radBall E₁ (WithLp 2 (P × W)) b) := by
    rw [← Measure.prod_prod]
    calc _ ≤ _ := measure_mono hsub
      _ = _ := hφ.measure_preimage (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
  rw [radBall_volume hr₁, Measure.addHaar_closedBall _ _ (by positivity)] at hlow
  rw [radBall_volume ha, Measure.addHaar_closedBall _ _ hb.le]
  set Γ := (a / b) ^ dVP / (√(1 - ε ^ 2) ^ dVP * ε ^ dW)
  have hΓ0 : 0 ≤ Γ := by positivity
  have hkey : b ^ dW * a ^ dVP = Γ * (r₁ ^ dVP * (ε * b) ^ dW) := by
    have hs1 : 0 < √(1 - ε ^ 2) := Real.sqrt_pos.2 hs0
    simp only [Γ, r₁, mul_pow, div_pow]
    field_simp
  have hk' : ENNReal.ofReal (b ^ dW) * ENNReal.ofReal (a ^ dVP) =
      ENNReal.ofReal Γ * (ENNReal.ofReal (r₁ ^ dVP) * ENNReal.ofReal ((ε * b) ^ dW)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hΓ0, hkey]
  calc ENNReal.ofReal (b ^ dW) * ωW * (ENNReal.ofReal (a ^ dVP) * U)
      = (ENNReal.ofReal (b ^ dW) * ENNReal.ofReal (a ^ dVP)) * (U * ωW) := by ring
    _ = ENNReal.ofReal Γ * (ENNReal.ofReal (r₁ ^ dVP) * U * (ENNReal.ofReal ((ε * b) ^ dW) * ωW)) := by
        rw [hk']; ring
    _ ≤ _ := by gcongr

/-- **The normalised fibred cost**. -/
theorem smoothNodeSep_cost_fibre' {ι : Type} [Fintype ι] [DecidableEq ι] (m : Measure X) [SFinite m]
    {b a ε : ℝ} (hb : 0 < b) (ha : 0 < a) (hε0 : 0 < ε) (hε1 : ε < 1) {v : X → E₁}
    (hv : Measurable v) {Sx : X → E₁ × WithLp 2 (P × W) → ι → ℝ}
    (hSx : Measurable fun w : X × (E₁ × WithLp 2 (P × W)) ↦ Sx w.1 w.2) {R Rs : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x, ‖v x‖ ≤ R) (hRs : ∀ x r q, |Sx x r q| ≤ Rs)
    {Q : (E₁ × WithLp 2 (P × W)) × (ι → ℝ) → ℝ≥0∞} (hQm : Measurable Q)
    {g : WithLp 2 (P × W) → ℝ≥0∞} (hgm : Measurable g) (hQ : ∀ ξ, Q ξ ≤ g ξ.1.2)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) {c : P}
    (hg2 : ∀ t : WithLp 2 (P × W), g t ^ 2 ≤ M * (closedBall c a).indicator
      (fun tP ↦ ENNReal.ofReal (fibreRad a (tP - c) ^ Module.finrank ℝ E₁)) t.fst) :
    (((volume : Measure E₁).prod (volume : Measure (WithLp 2 (P × W))))
        (radBall E₁ (WithLp 2 (P × W)) b))⁻¹ * supCost m volume (smoothPF b v Sx) Q ≤
      (ENNReal.ofReal ((b + R) ^ Module.finrank ℝ E₁) *
          ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι * m univ * M *
          ENNReal.ofReal ((a / b) ^ (Module.finrank ℝ E₁ + Module.finrank ℝ P) /
            (√(1 - ε ^ 2) ^ (Module.finrank ℝ E₁ + Module.finrank ℝ P) *
              ε ^ Module.finrank ℝ W))) ^ (1 / 2 : ℝ) := by
  set d := Module.finrank ℝ E₁
  set VN := ((volume : Measure E₁).prod (volume : Measure (WithLp 2 (P × W))))
    (radBall E₁ (WithLp 2 (P × W)) b)
  set VP := ((volume : Measure E₁).prod (volume : Measure P)) (radBall E₁ P a)
  set VW := volume (closedBall (0 : W) b)
  set ω := (volume : Measure E₁) (ball 0 1)
  set Γ := ENNReal.ofReal ((a / b) ^ (Module.finrank ℝ E₁ + Module.finrank ℝ P) /
    (√(1 - ε ^ 2) ^ (Module.finrank ℝ E₁ + Module.finrank ℝ P) * ε ^ Module.finrank ℝ W))
  set K' := ENNReal.ofReal ((b + R) ^ d) * ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι * m univ
  set A := ∫⁻ t, (closedBall (0 : WithLp 2 (P × W)) b).indicator (fun t ↦ g t ^ 2) t
  set B := ∫⁻ t, (closedBall (0 : WithLp 2 (P × W)) b).indicator
    (fun t ↦ ENNReal.ofReal (fibreRad b t ^ d)) t
  have hsq : ∀ y : ℝ≥0∞, y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y := fun y ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have h1 := (smoothNodeSep_cost_fibre m hb.le hv hSx hR hRs hQm hQ).trans
    (fibre_cost_CS (ι := ι) m hb.le hR0 hgm)
  have hB : ω * B = VN := fibre_volume hb.le
  have hVP : ω * ∫⁻ tP, (closedBall (0 : P) a).indicator
      (fun tP ↦ ENNReal.ofReal (fibreRad a tP ^ d)) tP = VP := fibre_volume ha.le
  have hA : ω * A ≤ M * VW * VP := by
    calc ω * A ≤ ω * (M * (VW * ∫⁻ tP, (closedBall (0 : P) a).indicator
          (fun tP ↦ ENNReal.ofReal (fibreRad a tP ^ d)) tP)) := by
          gcongr; exact qInt_le hM hg2
      _ = M * VW * VP := by rw [← hVP]; ring
  have hratio : VW * VP ≤ Γ * VN := radBall_ratio ha hb hε0 hε1
  have hVN0 : VN ≠ 0 := by
    have hsub : ball (0 : E₁ × WithLp 2 (P × W)) (b / 2) ⊆ radBall E₁ (WithLp 2 (P × W)) b := by
      intro z hz
      rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hz
      simp only [radBall, mem_setOf_eq]
      have h1 := hz.1; have h2 := hz.2
      have := norm_nonneg z.1; have := norm_nonneg z.2
      nlinarith
    exact (measure_ball_pos _ _ (by positivity)).ne' ∘ fun h ↦ le_antisymm
      ((measure_mono hsub).trans h.le) zero_le
  have hVNt : VN ≠ ⊤ := by
    have hsub : radBall E₁ (WithLp 2 (P × W)) b ⊆ closedBall (0 : E₁ × WithLp 2 (P × W)) b := by
      intro z hz
      simp only [radBall, mem_setOf_eq] at hz
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      have := norm_nonneg z.1; have := norm_nonneg z.2
      constructor <;> nlinarith
    exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  -- `ω·A^{1/2}·B^{1/2} = (ωA)^{1/2}(ωB)^{1/2}`
  have hω : ω * (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) = (ω * A) ^ (1 / 2 : ℝ) * (ω * B) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    conv_lhs => rw [← hsq ω]
    ring
  have hX : (ω * A) ^ (1 / 2 : ℝ) * (ω * B) ^ (1 / 2 : ℝ) ≤ (M * Γ) ^ (1 / 2 : ℝ) * VN := by
    rw [hB]
    calc (ω * A) ^ (1 / 2 : ℝ) * VN ^ (1 / 2 : ℝ)
        ≤ (M * VW * VP) ^ (1 / 2 : ℝ) * VN ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ (M * (Γ * VN)) ^ (1 / 2 : ℝ) * VN ^ (1 / 2 : ℝ) := by
          rw [mul_assoc]; gcongr
      _ = (M * Γ) ^ (1 / 2 : ℝ) * VN := by
          rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
            mul_assoc, hsq]
  have h2 : supCost m volume (smoothPF b v Sx) Q ≤
      K' ^ (1 / 2 : ℝ) * ((M * Γ) ^ (1 / 2 : ℝ) * VN) := by
    refine h1.trans ?_
    rw [mul_assoc, hω]
    gcongr
  calc VN⁻¹ * supCost m volume (smoothPF b v Sx) Q
      ≤ VN⁻¹ * (K' ^ (1 / 2 : ℝ) * ((M * Γ) ^ (1 / 2 : ℝ) * VN)) := by gcongr
    _ = K' ^ (1 / 2 : ℝ) * (M * Γ) ^ (1 / 2 : ℝ) * (VN⁻¹ * VN) := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel hVN0 hVNt, mul_one,
          ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        simp only [K']; ring_nf

end New.Strip34.Cover
