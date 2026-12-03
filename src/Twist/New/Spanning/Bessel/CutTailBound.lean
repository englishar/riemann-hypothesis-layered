module

public import Strip.New.Spanning.Bessel.LargeFunction
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
public import Strip.New.Spanning.Bessel.CutTailBound
import all Strip.New.Spanning.Bessel.CutTailBound

/-! # `Strip.New.Spanning.Bessel.CutTailBound`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Bessel.CutTailBound`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.New.Spanning.Bessel.CutTailBound` for the overview. -/

@[expose] public section

namespace New

open Matrix MeasureTheory ENNReal Norms.L2Operator Fintype CStarRing Set DiscreteSeries

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [p : UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {l : HCParam ε}
  {A L : ℕ}

section DecayBounds

variable (h_gap : l.HasLargeGap A) (hL : ∀ a : 𝔰.BesselIndex, |l a| ≤ L) {b : ℝ}
  (hb_large : 2000 ≤ b) (hL_le : 𝔰.r + L + 1 ≤ b ^ 4)
include h_gap hL hb_large hL_le

/-- Let `G₁` be the unitary group of `r × r` matrices of the shape `𝔰`, and `l` a discrete series
parameter of gap `500 r ^ 3 + A`, with entries bounded by `L` and formal degree `deg`. If
`b ≥ 2000`, `r + L + 1 ≤ b ^ 4` and `T ≥ 1`, the set of `g` in `G₁` of operator norm at most `T` has
volume at most `T ^ (9 r ^ 2) * b ^ (99 r ^ 2) / deg`. -/
lemma formalDegree_mul_volume_ball_le {T : ℝ} (hT : 1 ≤ T) :
    ENNReal.ofReal l.formalDegree * volume {g : 𝔰.G₁ | ‖g.val.val‖ ≤ T} ≤
      ENNReal.ofReal (T ^ (9 * 𝔰.r ^ 2) * b ^ (99 * 𝔰.r ^ 2)) := by
  -- Chebyshev's inequality with `M = 9 r ^ 2`: on the ball `deg ≤ (T / 2) ^ M * φ g` for
  -- `φ g = deg * (2 / ‖g‖) ^ M`.
  have hb1 : 1 ≤ b := by linarith
  have hr : 0 < 𝔰.r ^ 2 := pow_pos Fintype.card_pos 2
  have h_deg : 0 < l.formalDegree := formalDegree_pos h_gap
  have hT2 : 0 ≤ (T / 2) ^ (9 * 𝔰.r ^ 2) :=
    pow_nonneg (div_nonneg (zero_le_one.trans hT) zero_le_two) _
  let M : ℕ := 9 * 𝔰.r ^ 2
  let φ (g : 𝔰.G₁) : ℝ≥0∞ := .ofReal (l.formalDegree * (2 / ‖g.val.val‖) ^ M)
  have h_meas : Measurable fun g : 𝔰.G₁ ↦ .ofReal ((T / 2) ^ M) * φ g :=
    measurable_const.mul
      (measurable_const.mul ((measurable_const.div measurable_norm_U).pow_const M)).ennreal_ofReal
  have h_tail : ∫⁻ g : 𝔰.G₁, φ g ≤ .ofReal (b ^ (99 * 𝔰.r ^ 2) * 2 ^ M) :=
    (lintegral_formalDegree_mul_decay_le h_gap hL hb_large hL_le (by omega)).trans
      (ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hb1 (by omega)) (pow_nonneg zero_le_two M)))
  have h_point (g : 𝔰.G₁) (hg_mem : g ∈ {g : 𝔰.G₁ | ‖g.val.val‖ ≤ T}) :
      .ofReal l.formalDegree ≤ .ofReal ((T / 2) ^ M) * φ g := by
    rw [← ofReal_mul hT2]
    refine ofReal_le_ofReal ?_
    rw [mul_left_comm, ← mul_pow, div_mul_div_cancel₀ two_ne_zero]
    exact le_mul_of_one_le_right h_deg.le
      (one_le_pow₀ ((one_le_div (one_pos.trans_le (U.one_le_norm g))).2 hg_mem))
  calc _ ≤ ∫⁻ g : 𝔰.G₁, .ofReal ((T / 2) ^ M) * φ g :=
        (mul_le_mul_right (measure_mono fun g hg ↦ h_point g hg) _).trans
          (mul_meas_ge_le_lintegral h_meas _)
    _ ≤ .ofReal ((T / 2) ^ M) * .ofReal (b ^ (99 * 𝔰.r ^ 2) * 2 ^ M) := by
        rw [lintegral_const_mul' _ _ ofReal_ne_top]
        exact mul_le_mul' le_rfl h_tail
    _ = ENNReal.ofReal (T ^ M * b ^ (99 * 𝔰.r ^ 2)) := by
        rw [← ofReal_mul hT2, mul_left_comm, ← mul_pow,
          div_mul_cancel₀ _ two_ne_zero, mul_comm]

end DecayBounds

end New
