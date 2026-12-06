module

public import Strip.New.Strip.Cover.SepCore

set_option autoImplicit false

/-! # Glue: a separable presentation times a `z`-indicator

`P.mulIndicator E`: from a presentation of `F` to one of `(x, z) ↦ 1_E(z)·F(x, z)` with the same
`Ξ, λ, p, Q` and `q′ = 1_E·q` (so `‖q′‖ ≤ ‖q‖` and the same cost). Used for the slice cut
(`cutSlice_χ_fixer_mul`) and for the fixer-invariant pieces `W_j`. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace New.Strip34.Cover

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {n : Measure Y} {F : X → Y → ℂ} {S : Set Y} {bound : ℝ≥0∞}

/-- **The indicator transfer.** -/
def SepPresentation.mulIndicator (P : SepPresentation m n F S bound) {E : Set Y}
    (hE : MeasurableSet E) :
    SepPresentation m n (fun x z ↦ E.indicator (fun _ ↦ (1 : ℂ)) z * F x z) S bound where
  Ξ := P.Ξ
  lam := P.lam
  p := P.p
  q ξ z := E.indicator (fun _ ↦ (1 : ℂ)) z * P.q ξ z
  Q := P.Q
  measurable_p := P.measurable_p
  measurable_q := ((measurable_const.indicator hE).comp measurable_snd).mul P.measurable_q
  measurable_Q := P.measurable_Q
  bounded_q := by
    obtain ⟨C, hC⟩ := P.bounded_q
    refine ⟨C, fun ξ z ↦ ?_⟩
    by_cases hz : z ∈ E
    · simpa [Set.indicator_of_mem hz] using hC ξ z
    · simp [Set.indicator_of_notMem hz]; exact (norm_nonneg _).trans (hC ξ z)
  integrable_p := P.integrable_p
  sep := by
    filter_upwards [P.sep] with x hx z hz
    rw [hx z hz, ← integral_const_mul]
    congr 1; ext ξ; ring
  q_l2 ξ := by
    refine le_trans (lintegral_mono fun y ↦ ?_) (P.q_l2 ξ)
    by_cases hy : y ∈ E
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  cost_le := P.cost_le

end New.Strip34.Cover
