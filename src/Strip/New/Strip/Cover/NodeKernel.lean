module

public import Strip.New.Strip.Cover.SepSmoothNode
public import Strip.New.Strip.Cover.ClassSmooth

set_option autoImplicit false

/-! # (analytic core): a smoothed node integral is a `smoothKernel`

The separation of a smoothed class, after the substitution `ρ̂`: if on the tube the node point splits as
`X = u(y) + v(x)` (Lemma 4.0 (2): the fixer translates the 𝔸-point by an offset depending on the
fixer only) and the cube argument is `S_x x + S_y y − ω(y, ρ̂ − v x)` (Lemma 4.0 (1): the chart shift
plus the bilinear phase), then the node integral
`∫ 1[|ρ̂| ≤ b]·1[|X − ρ̂| ≤ a]·ϑ(F ρ̂) dρ̂` equals `smoothKernel(b, a, u, v, S_y, S_x, ω)(x, y)`
(translation `ρ̂ ↦ ρ̂ + v x`, Lebesgue-invariant). This is the per-node, per-`Λ` content of the
field `tube_eq` of `SmoothTubeData`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : Type}

/-- **The node integral in kernel form.** -/
theorem integral_node_eq_smoothKernel (b a : ℝ) (u : Y → E) (v : X → E) (Sy : Y → ι → ℝ)
    (Sx : X → E → ι → ℝ) (ω : Y → E → ι → ℝ) (hSx : ∀ x, Measurable (Sx x))
    (hω : ∀ y, Measurable (ω y)) (x : X) (y : Y)
    (F : E → ι → ℝ) (hF : ∀ r, F (r + v x) = Sx x r + Sy y - ω y r) :
    ((∫ r, (closedBall (0 : E) b).indicator 1 r * (closedBall (u y + v x) a).indicator 1 r *
        theta (F r) : ℝ) : ℂ) = smoothKernel b a u v Sy Sx ω x y := by
  rw [smoothKernel]
  congr 1
  rw [← integral_add_right_eq_self _ (v x)]
  have hpt : ∀ r : E, (closedBall (0 : E) b).indicator (1 : E → ℝ) (r + v x) *
      (closedBall (u y + v x) a).indicator 1 (r + v x) * theta (F (r + v x)) =
      (({r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a}).indicator
        (fun r ↦ theta (Sx x r + Sy y - ω y r)) r) := by
    intro r
    rw [hF]
    have e1 : (r + v x ∈ closedBall (0 : E) b) ↔ ‖r + v x‖ ≤ b := by
      simp [mem_closedBall, dist_zero_right]
    have e2 : (r + v x ∈ closedBall (u y + v x) a) ↔ ‖u y - r‖ ≤ a := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev,
        show u y + v x - (r + v x) = u y - r by abel]
    by_cases h1 : ‖r + v x‖ ≤ b <;> by_cases h2 : ‖u y - r‖ ≤ a
    · rw [indicator_of_mem (e1.2 h1), indicator_of_mem (e2.2 h2),
        indicator_of_mem (show r ∈ {r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a} from ⟨h1, h2⟩)]
      simp
    · rw [indicator_of_notMem (fun h ↦ h2 (e2.1 h)), indicator_of_notMem (fun h : r ∈ {r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a} ↦ h2 h.2)]
      simp
    · rw [indicator_of_notMem (fun h ↦ h1 (e1.1 h)), indicator_of_notMem (fun h : r ∈ {r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a} ↦ h1 h.1)]
      simp
    · rw [indicator_of_notMem (fun h ↦ h1 (e1.1 h)), indicator_of_notMem (fun h : r ∈ {r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a} ↦ h1 h.1)]
      simp
  simp_rw [hpt]
  have hS : MeasurableSet ({r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a}) :=
    (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hm : AEStronglyMeasurable (({r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a}).indicator
      (fun r ↦ theta (Sx x r + Sy y - ω y r))) volume :=
    ((continuous_theta.measurable.comp (((hSx x).add measurable_const).sub (hω y))).indicator hS).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun r ↦
    indicator_nonneg (fun _ _ ↦ theta_nonneg _) r) hm]
  congr 1
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ {r : E | ‖r + v x‖ ≤ b} ∩ {r | ‖u y - r‖ ≤ a}
  · rw [indicator_of_mem hr, indicator_of_mem hr]
  · rw [indicator_of_notMem hr, indicator_of_notMem hr, ofReal_zero]

end New.Strip34.Cover
