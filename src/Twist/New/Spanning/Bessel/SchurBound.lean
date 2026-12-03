module

public import Strip.New.Spanning.Bessel.LargeFunction
public import Strip.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
public import Strip.New.Spanning.Bessel.SchurBound

/-! # `Strip.New.Spanning.Bessel.SchurBound`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Bessel.SchurBound`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.New.Spanning.Bessel.SchurBound` for the overview. -/

@[expose] public section

namespace New

open Matrix MeasureTheory ENNReal Norms.L2Operator Fintype CStarRing Set DiscreteSeries
  InnerProductSpace

variable {𝔰 : Shape} {I : Type} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I]
  [p : UnitarySignFrame 𝔰 ε]

variable [DecidableEq I]

namespace IsBesselFunction

variable {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-- Let `l = 2λ` satisfy `l.HasLargeGap A` (gap `500 r³ + A`), with coefficient `c_λ` on `G₁` and
formal degree `deg`. Let `rep` be a unitary representation of `U(κ)` on `ℂ^I`. Let `F` be a Bessel
function for `rep`, integrable over `𝖴 ∖ G₁` (`besselQuotMeasure`) and fixed by convolution with
`deg · c_λ`. The squared norm in `L²(G₁)` of the matrix coefficient `g ↦ ∫ ⟪F y, F (y g)⟫` is
`‖F‖₂ ^ 4 / deg`, as this coefficient is `c_λ` times `‖F‖₂ ^ 2`. The integral in `y` and the norm
`‖F‖₂` are taken over `𝖴 ∖ G₁`. -/
theorem lintegral_enorm_sq_integral_inner_translate
    {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A) {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (F_int : Integrable F besselQuotMeasure)
    (F_conv : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F) :
    ∫⁻ g : 𝔰.G₁, ‖∫ y : 𝔰.G₁, ⟪F y, F (y * g)⟫_ℂ ∂besselQuotMeasure‖ₑ ^ 2 =
      ENNReal.ofReal l.formalDegree⁻¹ *
        (∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure) ^ 2 := by
  have h_deg : 0 < l.formalDegree := formalDegree_pos h_gap
  -- The matrix coefficient of `F` is `c_λ` times its squared norm.
  have h_coeff (g : 𝔰.G₁) : ∫ y, ⟪F y, F (y * g)⟫_ℂ ∂besselQuotMeasure =
      l.dsCoeffInFrame g * (∫ y, ‖F y‖ ^ 2 ∂besselQuotMeasure : ℝ) := by
    have h_inner : ∫ y, ⟪F (y * 1), F (y * g)⟫_ℂ ∂besselQuotMeasure =
        l.formalDegree * l.dsCoeffInFrame (1⁻¹ * g) / l.formalDegree *
          (∫ y, ‖F y‖ ^ 2 ∂besselQuotMeasure : ℝ) :=
      hF.integral_inner_translate rfl (by simp) hF.map_unipotent_mul F_int
        (isIdempotentKernel_dsCoeffInFrame h_gap) (by simp [HCParam.dsCoeffInFrame]) F_conv 1 g
    simpa [h_deg.ne'] using h_inner
  have h_norm : ∫⁻ g : 𝔰.G₁, ‖l.dsCoeffInFrame g‖ₑ ^ 2 = .ofReal l.formalDegree⁻¹ := by
    have h_int : Integrable (l.dsCoeffInFrame : 𝔰.G₁ → ℂ) := (integrable_const_mul_iff
      (by simp [h_deg.ne']) _).1 (isIdempotentKernel_dsCoeffInFrame h_gap).integrable
    rw [lintegral_enorm_sq h_int
      (IsBoundedMeasurable.of_continuous ⟨1, fun _ ↦ norm_dsCoeff_le_one h_gap _⟩).memLp_top,
      HCParam.formalDegree, inv_inv, ← integral_comp_frameEquiv (J := 𝔰.J₁)]
    -- `formalDegree` is the inverse of the integral of `‖dsCoeff‖ ^ 2`.
    rfl
  simp_rw [h_coeff, eNorm_mul, mul_pow, lintegral_mul_const' _ _ (pow_ne_top eNorm_ne_top)]
  rw [h_norm, lintegral_enorm_sq F_int hF.memLp_top, ← ofReal_norm,
    Complex.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

end IsBesselFunction

end New
