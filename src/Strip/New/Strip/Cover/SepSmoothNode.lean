module

public import Strip.New.Strip.Cover.SepClassNode
public import Strip.New.Strip.Cover.ClassSmooth

set_option autoImplicit false

/-! # Step 5 (generic part): one smoothed node with its S′-cube factor, separated

The separation of one node **with the S′-cube factor**: on
`Ξ = E × ℝ^ι` (`E = 𝔸`, `ι` the `ϱ²` real coordinates of `S′`), with Lebesgue `λ`,

  `p (ρ̂, w; x) = 1[|ρ̂ + v x| ≤ b] · 1_𝔠(w + S_x(x, ρ̂))`,
  `q (ρ̂, w; y) = 1[|u y − ρ̂| ≤ a] · 1_𝔠(w − S_y y + ω y ρ̂)`,

the kernel `∫ p q dλ` is `∫ 1[|ρ̂ + v x| ≤ b]·1[|u y − ρ̂| ≤ a]·ϑ(S_x(x, ρ̂) + S_y y − ω y ρ̂) dρ̂`
(`smoothKernel_eq_integral`; the `w`-integral is `theta_eq_volume` after `w ↦ w + S_x(x, ρ̂)`).
the x-phase `S_x` may depend on `ρ̂` (it carries the `t × r` term `ω′(v_t, r)`).
The fixer's S′-shift `S_x` sits in `φ₁` with the offset `v`, as in xi; the phase `ω` (the
`Y′`-bilinear term) may depend on `ρ̂` and `y` (it is on the `φ₂` side).

* `smoothNodeSep`: the `SepPresentation`; the caller supplies the `L²`-ratio majorant `Q`.
* `smoothNodeSep_cost`: if `|v| ≤ R` and `|S_x|_∞ ≤ R_s`, the Følner cost is at most
  `Q₀ · (|B_{b+R}|(2R_s + 1)^{#ι})^{1/2} · (m(univ)|B_b|)^{1/2}` (the cube has volume `1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma measurableSet_cell01 : MeasurableSet (cell01 (ι := ι)) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma volume_cell01 : volume (cell01 (ι := ι)) = 1 := by
  rw [cell01, volume_pi_pi]; simp [Real.volume_Ico]

/-- The `p` side: `1[|ρ̂ + v x| ≤ b]·1_𝔠(w + S_x(x, ρ̂))`. -/
def smoothP (b : ℝ) (v : X → E) (Sx : X → E → ι → ℝ) (ξ : E × (ι → ℝ)) (x : X) : ℂ :=
  if ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01 then 1 else 0

/-- The `q` side: `1[|u y − ρ̂| ≤ a]·1_𝔠(w − S_y y + ω y ρ̂)`. -/
def smoothQ (a : ℝ) (u : Y → E) (Sy : Y → ι → ℝ) (ω : Y → E → ι → ℝ) (ξ : E × (ι → ℝ))
    (y : Y) : ℂ :=
  if ‖u y - ξ.1‖ ≤ a ∧ ξ.2 - Sy y + ω y ξ.1 ∈ cell01 then 1 else 0

/-- **The smoothed node kernel** `∫ 1[|ρ̂ + v x| ≤ b]·1[|u y − ρ̂| ≤ a]·ϑ(S_x(x, ρ̂) + S_y y − ω y ρ̂) dρ̂`. -/
def smoothKernel (b a : ℝ) (u : Y → E) (v : X → E) (Sy : Y → ι → ℝ) (Sx : X → E → ι → ℝ)
    (ω : Y → E → ι → ℝ) (x : X) (y : Y) : ℂ :=
  ((∫⁻ r, ({r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a}).indicator
    (fun r ↦ ENNReal.ofReal (theta (Sx x r + Sy y - ω y r))) r).toReal : ℂ)

lemma smoothP_mul_smoothQ (b a : ℝ) (u : Y → E) (v : X → E) (Sy : Y → ι → ℝ) (Sx : X → E → ι → ℝ)
    (ω : Y → E → ι → ℝ) (ξ : E × (ι → ℝ)) (x : X) (y : Y) :
    smoothP b v Sx ξ x * smoothQ a u Sy ω ξ y =
      {ξ : E × (ι → ℝ) | (‖ξ.1 + v x‖ ≤ b ∧ ‖u y - ξ.1‖ ≤ a) ∧
        (ξ.2 + Sx x ξ.1 ∈ cell01 ∧ ξ.2 - Sy y + ω y ξ.1 ∈ cell01)}.indicator 1 ξ := by
  unfold smoothP smoothQ
  by_cases h1 : ‖ξ.1 + v x‖ ≤ b <;> by_cases h2 : ξ.2 + Sx x ξ.1 ∈ cell01 <;>
    by_cases h3 : ‖u y - ξ.1‖ ≤ a <;> by_cases h4 : ξ.2 - Sy y + ω y ξ.1 ∈ cell01 <;>
    simp [h1, h2, h3, h4]

/-- The `w`-slice: `|{w : w + S_x ∈ 𝔠, w − S_y + ω ∈ 𝔠}| = ϑ(S_x + S_y − ω)`. -/
lemma volume_wslice (sx sy om : ι → ℝ) :
    volume {w : ι → ℝ | w + sx ∈ cell01 ∧ w - sy + om ∈ cell01} =
      ENNReal.ofReal (theta (sx + sy - om)) := by
  have e : {w : ι → ℝ | w + sx ∈ cell01 ∧ w - sy + om ∈ cell01} =
      (· + sx) ⁻¹' (cell01 ∩ {w' | w' - (sx + sy - om) ∈ cell01}) := by
    ext w; simp only [mem_setOf_eq, mem_preimage, mem_inter_iff]
    rw [show w + sx - (sx + sy - om) = w - sy + om by abel]
  rw [e, measure_preimage_add_right, theta_eq_volume, ofReal_toReal]
  exact (lt_of_le_of_lt (measure_mono inter_subset_left)
    (by rw [volume_cell01]; exact one_lt_top)).ne

variable (ω : Y → E → ι → ℝ)

theorem smoothKernel_eq_integral (b a : ℝ) (u : Y → E) (v : X → E) (Sy : Y → ι → ℝ)
    (Sx : X → E → ι → ℝ) (hSx : ∀ x, Measurable (Sx x)) (hω : ∀ y, Measurable (ω y)) (x : X)
    (y : Y) :
    smoothKernel b a u v Sy Sx ω x y =
      ∫ ξ, smoothP b v Sx ξ x * smoothQ a u Sy ω ξ y ∂(volume.prod volume) := by
  simp_rw [smoothP_mul_smoothQ]
  set S := {ξ : E × (ι → ℝ) | (‖ξ.1 + v x‖ ≤ b ∧ ‖u y - ξ.1‖ ≤ a) ∧
        (ξ.2 + Sx x ξ.1 ∈ cell01 ∧ ξ.2 - Sy y + ω y ξ.1 ∈ cell01)} with hS
  have hSm : MeasurableSet S := by
    rw [hS]
    simp only [Set.setOf_and]
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact (measurable_snd.add ((hSx x).comp measurable_fst))
        (measurableSet_cell01 (ι := ι))
    · exact ((by fun_prop : Measurable fun ξ : E × (ι → ℝ) ↦ ξ.2 - Sy y).add
        ((hω y).comp measurable_fst)) (measurableSet_cell01 (ι := ι))
  rw [integral_indicator hSm]
  simp only [Pi.one_apply, setIntegral_const, Measure.real, Complex.real_smul, mul_one]
  rw [Measure.prod_apply hSm, smoothKernel]
  congr 2
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ {r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a}
  · rw [indicator_of_mem hr, ← volume_wslice (Sx x r)]
    congr 1
    ext w; simp only [hS, mem_preimage, mem_setOf_eq]
    exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
  · rw [indicator_of_notMem hr]
    symm
    convert measure_empty (μ := (volume : Measure (ι → ℝ)))
    ext w; simp only [hS, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
    exact fun h ↦ hr h.1

lemma measurable_smoothP (b : ℝ) {v : X → E} (hv : Measurable v) {Sx : X → E → ι → ℝ}
    (hS : Measurable fun w : X × E ↦ Sx w.1 w.2) : Measurable ↿(smoothP b v Sx) := by
  have hs : MeasurableSet {w : (E × (ι → ℝ)) × X | ‖w.1.1 + v w.2‖ ≤ b ∧ w.1.2 + Sx w.2 w.1.1 ∈ cell01} :=
    (measurableSet_le (continuous_norm.measurable.comp
      (measurable_fst.fst.add (hv.comp measurable_snd))) measurable_const).inter
      ((measurable_fst.snd.add (hS.comp (measurable_snd.prodMk measurable_fst.fst)))
        (measurableSet_cell01 (ι := ι)))
  exact Measurable.ite hs measurable_const measurable_const

/-- The `p`-support is measurable. -/
lemma measurableSet_smoothP_supp (b : ℝ) (v : X → E) (Sx : X → E → ι → ℝ) (x : X)
    (hSx : Measurable (Sx x)) :
    MeasurableSet {ξ : E × (ι → ℝ) | ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01} := by
  simp only [Set.setOf_and]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurable_snd.add (hSx.comp measurable_fst)) (measurableSet_cell01 (ι := ι)))

/-- The `p`-support of a node has volume `|B_b|·|𝔠| = |B_b|` for every `x` (the cube is
translated by `S_x x ρ̂`, which may depend on `ρ̂`: slice-wise in `ρ̂`). -/
lemma volume_smoothP_supp (b : ℝ) (v : X → E) (Sx : X → E → ι → ℝ) (x : X)
    (hSx : Measurable (Sx x)) :
    (volume.prod volume) {ξ : E × (ι → ℝ) | ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01} =
      volume (closedBall (0 : E) b) := by
  rw [Measure.prod_apply (measurableSet_smoothP_supp b v Sx x hSx)]
  have hsl : ∀ r : E, volume (Prod.mk r ⁻¹'
      {ξ : E × (ι → ℝ) | ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01}) =
      {r : E | ‖r + v x‖ ≤ b}.indicator 1 r := by
    intro r
    by_cases h : ‖r + v x‖ ≤ b
    · rw [indicator_of_mem (show r ∈ {r : E | ‖r + v x‖ ≤ b} from h)]
      have e : Prod.mk r ⁻¹' {ξ : E × (ι → ℝ) | ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01} =
          (· + Sx x r) ⁻¹' cell01 := by
        ext w; simp [h]
      rw [e, measure_preimage_add_right, volume_cell01]; rfl
    · rw [indicator_of_notMem (show r ∉ {r : E | ‖r + v x‖ ≤ b} from h)]
      have e : Prod.mk r ⁻¹' {ξ : E × (ι → ℝ) | ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01} =
          ∅ := by
        ext w; simp [h]
      rw [e, measure_empty]
  simp_rw [hsl]
  rw [lintegral_indicator_one (measurableSet_le (by fun_prop) measurable_const),
    volume_nodeP_eq]

/-- **The Følner cost of a smoothed node**: with `|v x| ≤ R`,
`|S_x x ρ̂ q| ≤ R_s` and `Q ≤ Q₀`, the cost is at most
`Q₀·(|B_{b+R}|·(2R_s + 1)^{#ι})^{1/2}·(m(univ)·|B_b|)^{1/2}`. -/
theorem smoothNodeSep_cost (m : Measure X) [SFinite m] (b : ℝ) {v : X → E} (hv : Measurable v)
    {Sx : X → E → ι → ℝ} (hSx : Measurable fun w : X × E ↦ Sx w.1 w.2) {R Rs : ℝ}
    (hR : ∀ x, ‖v x‖ ≤ R) (hRs : ∀ x r q, |Sx x r q| ≤ Rs) {Q : E × (ι → ℝ) → ℝ≥0∞} {Q₀ : ℝ≥0∞} (hQ : ∀ ξ, Q ξ ≤ Q₀) :
    supCost m (volume.prod volume) (smoothP b v Sx) Q ≤
      Q₀ * ((volume (closedBall (0 : E) (b + R)) *
          ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι) ^ (1 / 2 : ℝ) *
        (m univ * volume (closedBall (0 : E) b)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨B, hBdef⟩ : ∃ B : Set (ι → ℝ), B = univ.pi fun _ ↦ Icc (-Rs) (Rs + 1) := ⟨_, rfl⟩
  have hpm : Measurable ↿(smoothP b v Sx) := measurable_smoothP b hv hSx
  refine (supCost_le_of_support (p := smoothP b v Sx) (Q := Q) (Q₀ := Q₀) m (volume.prod volume)
    hpm hQ (S := closedBall (0 : E) (b + R) ×ˢ B) fun ξ hξ x ↦ ?_).trans (le_of_eq ?_)
  · unfold smoothP
    split_ifs with h
    swap; · rfl
    exfalso
    apply hξ
    rw [hBdef]
    refine ⟨?_, fun q _ ↦ ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      calc ‖ξ.1‖ = ‖(ξ.1 + v x) - v x‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖ξ.1 + v x‖ + ‖v x‖ := norm_sub_le _ _
        _ ≤ b + R := add_le_add h.1 (hR x)
    · have h2 := h.2 q (mem_univ q)
      simp only [Pi.add_apply, mem_Ico] at h2
      have := abs_le.1 (hRs x ξ.1 q)
      exact ⟨by linarith, by linarith⟩
  · have hvolB : volume B = ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι := by
      simp only [hBdef, volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ]
      congr 2; ring
    rw [Measure.prod_prod, hvolB]
    congr 3
    have hsq : ∀ ξ x, ‖smoothP b v Sx ξ x‖ₑ ^ 2 = {w : (E × (ι → ℝ)) × X |
        ‖w.1.1 + v w.2‖ ≤ b ∧ w.1.2 + Sx w.2 w.1.1 ∈ cell01}.indicator 1 (ξ, x) := by
      intro ξ x; unfold smoothP; split_ifs with h <;> simp [h]
    have hs : MeasurableSet {w : (E × (ι → ℝ)) × X |
        ‖w.1.1 + v w.2‖ ≤ b ∧ w.1.2 + Sx w.2 w.1.1 ∈ cell01} :=
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.fst.add (hv.comp measurable_snd))) measurable_const).inter
        ((measurable_fst.snd.add (hSx.comp (measurable_snd.prodMk measurable_fst.fst)))
          (measurableSet_cell01 (ι := ι)))
    simp_rw [hsq]
    rw [lintegral_lintegral_swap (by exact (measurable_one.indicator hs).aemeasurable)]
    have hin : ∀ x, ∫⁻ ξ, {w : (E × (ι → ℝ)) × X |
        ‖w.1.1 + v w.2‖ ≤ b ∧ w.1.2 + Sx w.2 w.1.1 ∈ cell01}.indicator 1 (ξ, x) ∂(volume.prod volume) =
        volume (closedBall (0 : E) b) := by
      intro x
      have e : (fun ξ ↦ {w : (E × (ι → ℝ)) × X | ‖w.1.1 + v w.2‖ ≤ b ∧
          w.1.2 + Sx w.2 w.1.1 ∈ cell01}.indicator (1 : (E × (ι → ℝ)) × X → ℝ≥0∞) (ξ, x)) =
          {ξ : E × (ι → ℝ) | ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01}.indicator 1 := by
        funext ξ; by_cases h : ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01 <;> simp [h]
      rw [e, lintegral_indicator_one (measurableSet_smoothP_supp b v Sx x
        (hSx.comp measurable_prodMk_left)), volume_smoothP_supp b v Sx x
        (hSx.comp measurable_prodMk_left)]
    simp_rw [hin]
    rw [lintegral_const, mul_comm]

end New.Strip34.Cover
