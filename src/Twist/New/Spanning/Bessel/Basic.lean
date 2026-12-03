module

public import Strip.New.Exponents
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Separation.CompletelyRegular
public import Strip.Lib.DiscreteSeries.Bessel.Basic
import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Twist.New.Spanning.MainTerm.SieveSystem
public import Strip.New.Spanning.Bessel.Basic
public import Twist.Lib.General.Measure.IntegralOperators
public import Twist.New.Exponents

/-! # `Strip.New.Spanning.Bessel.Basic`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Bessel.Basic`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.New.Spanning.Bessel.Basic` for the overview. -/

@[expose] public section

noncomputable section

namespace New

section BesselSystem

open MeasureTheory Matrix ComplexConjugate Real Fintype Set Norms.L2Operator Floors.FloorGroups
  RealPlace

variable (𝔰 : Shape)

variable {𝔰} (y : 𝔰.G₁) {I : Type} [Fintype I] [DecidableEq I] (W : 𝔰.G₁ → EuclideanSpace ℂ I)

/-! ### The scaled length and the bounds at a real place -/

/-- The tensor J(γ) = ∫ W(y) ⊗ W(γ⁻¹y)^* dμ(y), with coordinates ∫ W_i(y) conj(W_j(γ⁻¹y)) dμ(y),
for a vector-valued function W on a group G. -/
def besselOrbitalIntegral {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (W : G → EuclideanSpace ℂ I) (γ : G) :
    EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 fun x ↦ ∫ y : G, W y x.1 * conj (W (γ⁻¹ * y) x.2) ∂μ

/-- The tensor J(w_p y) of `New.besselOrbitalIntegral` for W, times
√c_G · (|p_ϱ|² − 1)^((k−1)/2) · |I|⁻¹ · ∏_{a<ϱ} |p_a|^(k+1+2(ϱ−a−1)), where k = |κ| and
c_G = `New.Shape.openCellConst`. The Weyl element w_p = `weylElem ϱ p` maps e_a to p_a e*_a and e*_a
to e_a/p̄_a for a < ϱ, and fixes the other basis vectors. -/
def normalizedOrbitalIntegral (p : ℕ → ℂˣ) : EuclideanSpace ℂ (I × I) :=
  (√𝔰.openCellConst * √(‖(p 𝔰.ϱ).val‖ ^ 2 - 1) ^ (𝔰.k - 1) / card I *
      ∏ a ∈ Finset.range 𝔰.ϱ, ‖(p a).val‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) •
    besselOrbitalIntegral volume W (weylElem 𝔰.ϱ p * y)

/-- Local bounds for given forms J_i(p, q) on tuples of nonzero complex numbers, with n = ϱ + 1 and
k = |κ|: (a) J is a system `New.SieveSystem`, in which each J_i (i < n) is the integral of J_(i+1)
over a common entry and the integrals twisted by the character e^(c − c̄) are bounded, with
|J_0| ≤ (1 + b^(−10))/deg, weights `New.headWeight` with exponent hexp₆ that vanish unless the
products of the first entries have modulus at most b^(60n²), and decay Θ b^(2000 uexp₆) ℓ_{k -
dexp}(1/|ξ|), where Θ = `New.Shape.scaledVolumeRatio` and ℓ_j(r) = r^j min(1, r)⁶
(`New.dampedPower`); (b) if σ fixes the hyperbolic basis vectors (σ in `floorGroup ϱ`) and the last
entries p_ϱ, q_ϱ both equal h(z, σz), then J_n(p, q) is the inner product of the tensors
`New.normalizedOrbitalIntegral` of W and σ at p and at q. -/
def HasLocalBounds (b : ℝ) (W : 𝔰.G₁ → EuclideanSpace ℂ I) (deg : ℝ)
    (J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ) : Prop :=
  -- (a) `J` is a system over `ℂ` with the character `wave` and these bounds
  SieveSystem unitOrOne (fun z ↦ z⁻¹.val) 𝔰.ϱ J wave ((1 + b⁻¹ ^ 10) / deg)
    (headWeight (b ^ (60 * 𝔰.n ^ 2)) (𝔰.hexp₆))
    (fun ξ ↦ 𝔰.scaledVolumeRatio * b ^ (2000 * 𝔰.uexp₆) * dampedPower (𝔰.k - 𝔰.dexp) ‖ξ‖⁻¹) ∧
  -- (b) its top form is an inner product of values of `normalizedOrbitalIntegral σ`, if both last
  -- entries are `h(z, σ z)`
  ∀ σ ∈ floorGroup 𝔰.ϱ, ∀ p q : ℕ → ℂˣ,
    realFrameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ →
    q 𝔰.ϱ = p 𝔰.ϱ →
    J 𝔰.n p q = inner ℂ (normalizedOrbitalIntegral σ W p) (normalizedOrbitalIntegral σ W q)

end BesselSystem

/-! ### Local bounds of a Bessel system

The local bounds are kept out of `New.BesselSystem` (in the Strip library), which the zero-free
strip uses without them. Only the main term of the RH proof reads them: there the Bessel systems of
the filling data carry the instance `New.Data.localBounds_filling_besselSystem`.
-/

section LocalBounds

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- The cut W♭ of the Bessel system `B` has local bounds (`New.HasLocalBounds`) for some forms. -/
class BesselSystem.LocalBounds (B : BesselSystem 𝔰 b f) : Prop where
  /-- There are forms J for which W♭ has local bounds. -/
  exists_hasLocalBounds :
    ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ, HasLocalBounds b (B.besselFn .cut) B.deg J

/-- The forms J of the local bounds of W♭. -/
def BesselSystem.bandLimit (B : BesselSystem 𝔰 b f) [h : B.LocalBounds] :
    ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ :=
  h.exists_hasLocalBounds.choose

/-- W♭ has local bounds, with the forms `New.BesselSystem.bandLimit`. -/
theorem BesselSystem.hasLocalBounds (B : BesselSystem 𝔰 b f) [h : B.LocalBounds] :
    HasLocalBounds b (B.besselFn .cut) B.deg B.bandLimit :=
  h.exists_hasLocalBounds.choose_spec

end LocalBounds

end New

end
