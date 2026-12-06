module

public import Strip.New.Strip.Cover.SepSmoothNode

set_option autoImplicit false

/-! # The fibred radial node cost

The radial flat-top node on `𝔸 = E₁ × E₂` (`E₁ = E_V` carries the fixer offset, `E₂ = E_P ⊕ E_W`
does not), with `p (s, t, w; x) = 1[|s + v x|² + |t|² ≤ b²]·1_𝔠(w + S_x(x, (s, t)))`.

* `smoothPF`: the fibred `p` side; `smoothPF_eq_smoothP`: on the fibre over `t` (`|t| ≤ b`) it is
  `smoothP` on `E₁` at radius `β(t) = (b² − |t|²)^{1/2}`.
* **`smoothNodeSep_cost_fibre`**: if `Q ξ ≤ g(t)` (the majorant may depend on the `E₂`-coordinate)
  then the Følner cost is at most
  `∫_{|t| ≤ b} g(t)·(|B_{β(t)+R}|(2R_s+1)^{#ι})^{1/2}·(m(univ)|B_{β(t)}|)^{1/2} dt`
  (step 2), by Tonelli over `t` and `smoothNodeSep_cost` on each fibre.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

open scoped Classical

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type*} [MeasurableSpace X]

/-- The fibred `p` side of the radial node. -/
def smoothPF (b : ℝ) (v : X → E₁) (Sx : X → E₁ × E₂ → ι → ℝ) (ξ : (E₁ × E₂) × (ι → ℝ))
    (x : X) : ℂ :=
  if ‖ξ.1.1 + v x‖ ^ 2 + ‖ξ.1.2‖ ^ 2 ≤ b ^ 2 ∧ ξ.2 + Sx x ξ.1 ∈ cell01 then 1 else 0

/-- The fibre radius `β(t) = (b² − |t|²)^{1/2}`. -/
def fibreRad (b : ℝ) (t : E₂) : ℝ := √(b ^ 2 - ‖t‖ ^ 2)

lemma smoothPF_eq_smoothP {b : ℝ} (v : X → E₁) (Sx : X → E₁ × E₂ → ι → ℝ) {t : E₂}
    (ht : ‖t‖ ≤ b) (s : E₁) (w : ι → ℝ) (x : X) :
    smoothPF b v Sx ((s, t), w) x =
      smoothP (fibreRad b t) v (fun x s ↦ Sx x (s, t)) (s, w) x := by
  have h0 : 0 ≤ b ^ 2 - ‖t‖ ^ 2 := by
    have := norm_nonneg t; nlinarith
  have key : ‖s + v x‖ ^ 2 + ‖t‖ ^ 2 ≤ b ^ 2 ↔ ‖s + v x‖ ≤ fibreRad b t := by
    rw [fibreRad, Real.le_sqrt (norm_nonneg _) h0]; constructor <;> intro h <;> linarith
  simp only [smoothPF, smoothP, key]

lemma smoothPF_eq_zero {b : ℝ} (v : X → E₁) (Sx : X → E₁ × E₂ → ι → ℝ) {t : E₂}
    (ht : ¬ ‖t‖ ≤ b) (hb : 0 ≤ b) (s : E₁) (w : ι → ℝ) (x : X) :
    smoothPF b v Sx ((s, t), w) x = 0 := by
  have : ¬ (‖s + v x‖ ^ 2 + ‖t‖ ^ 2 ≤ b ^ 2) := by
    push Not at ht ⊢
    have : b ^ 2 < ‖t‖ ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖s + v x‖]
  simp [smoothPF, this]

lemma measurable_smoothPF (b : ℝ) {v : X → E₁} (hv : Measurable v) {Sx : X → E₁ × E₂ → ι → ℝ}
    (hS : Measurable fun w : X × (E₁ × E₂) ↦ Sx w.1 w.2) : Measurable ↿(smoothPF b v Sx) := by
  have hs : MeasurableSet {w : ((E₁ × E₂) × (ι → ℝ)) × X |
      ‖w.1.1.1 + v w.2‖ ^ 2 + ‖w.1.1.2‖ ^ 2 ≤ b ^ 2 ∧ w.1.2 + Sx w.2 w.1.1 ∈ cell01} :=
    (measurableSet_le (((continuous_norm.measurable.comp
      (measurable_fst.fst.fst.add (hv.comp measurable_snd))).pow_const 2).add
      ((continuous_norm.measurable.comp measurable_fst.fst.snd).pow_const 2)) measurable_const).inter
      ((measurable_fst.snd.add (hS.comp (measurable_snd.prodMk measurable_fst.fst)))
        (measurableSet_cell01 (ι := ι)))
  exact Measurable.ite hs measurable_const measurable_const

/-- The rearrangement `(t, (s, w)) ↦ ((s, t), w)` is measure preserving. -/
lemma measurePreserving_fibreRearr :
    MeasurePreserving (fun z : E₂ × (E₁ × (ι → ℝ)) ↦ ((z.2.1, z.1), z.2.2))
      ((volume : Measure E₂).prod ((volume : Measure E₁).prod (volume : Measure (ι → ℝ))))
      (((volume : Measure E₁).prod (volume : Measure E₂)).prod (volume : Measure (ι → ℝ))) := by
  have h1 := (measurePreserving_prodAssoc (volume : Measure E₂) (volume : Measure E₁)
    (volume : Measure (ι → ℝ))).symm
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure E₂))
    (ν := (volume : Measure E₁))).prod (MeasurePreserving.id (volume : Measure (ι → ℝ)))
  convert h2.comp h1 using 1
  funext z; rfl

/-- **The fibred node cost**. -/
theorem smoothNodeSep_cost_fibre (m : Measure X) [SFinite m] {b : ℝ} (hb : 0 ≤ b) {v : X → E₁}
    (hv : Measurable v) {Sx : X → E₁ × E₂ → ι → ℝ}
    (hSx : Measurable fun w : X × (E₁ × E₂) ↦ Sx w.1 w.2) {R Rs : ℝ}
    (hR : ∀ x, ‖v x‖ ≤ R) (hRs : ∀ x r q, |Sx x r q| ≤ Rs) {Q : (E₁ × E₂) × (ι → ℝ) → ℝ≥0∞}
    (hQm : Measurable Q) {g : E₂ → ℝ≥0∞} (hQ : ∀ ξ, Q ξ ≤ g ξ.1.2) :
    supCost m volume (smoothPF b v Sx) Q ≤
      ∫⁻ t, (closedBall (0 : E₂) b).indicator (fun t ↦ g t *
        ((volume (closedBall (0 : E₁) (fibreRad b t + R)) *
          ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι) ^ (1 / 2 : ℝ) *
          (m univ * volume (closedBall (0 : E₁) (fibreRad b t))) ^ (1 / 2 : ℝ))) t := by
  set p := smoothPF b v Sx
  have hpm : Measurable ↿p := measurable_smoothPF b hv hSx
  set f : (E₁ × E₂) × (ι → ℝ) → ℝ≥0∞ := fun ξ ↦ (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * Q ξ
  have hf : Measurable f := (measurable_l2 m hpm).mul hQm
  have he := measurePreserving_fibreRearr (E₁ := E₁) (E₂ := E₂) (ι := ι)
  unfold supCost
  change ∫⁻ ξ, f ξ ∂(((volume : Measure E₁).prod (volume : Measure E₂)).prod volume) ≤ _
  rw [← he.lintegral_comp hf, lintegral_prod (fun z : E₂ × (E₁ × (ι → ℝ)) ↦ f ((z.2.1, z.1), z.2.2))
    (hf.comp he.measurable).aemeasurable]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : ‖t‖ ≤ b
  · rw [indicator_of_mem (by simpa using ht)]
    have hfib : ∀ z : E₁ × (ι → ℝ), f ((z.1, t), z.2) =
        (∫⁻ x, ‖smoothP (fibreRad b t) v (fun x s ↦ Sx x (s, t)) z x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) *
          Q ((z.1, t), z.2) := by
      intro z
      simp only [f, p, smoothPF_eq_smoothP v Sx ht]
    simp_rw [hfib]
    exact smoothNodeSep_cost m (fibreRad b t) hv
      (hSx.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) hR
      (fun x r q ↦ hRs x (r, t) q) (Q := fun z ↦ Q ((z.1, t), z.2)) (fun z ↦ hQ _)
  · rw [indicator_of_notMem (by simpa using ht)]
    have : ∀ z : E₁ × (ι → ℝ), f ((z.1, t), z.2) = 0 := by
      intro z
      simp [f, p, smoothPF_eq_zero v Sx ht hb]
    simp [this]

end New.Strip34.Cover
