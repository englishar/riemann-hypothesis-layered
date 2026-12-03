module

import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform -- shake: keep (needed public by an exposed definition)
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral -- shake: keep (needed public by an exposed definition)
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Strip.Lib.DiscreteSeries.Bessel.Basic
public import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
import Strip.Lib.Adelic.Adeles.AdditiveCharacter
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.Haar.GramPolar
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.General.Analysis.GaussianIntegral
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# The place ℂ: polar coordinates, Cartan decomposition and the measure of the hyperboloid

The archimedean instance of the local theory: the place `ℂ` and the top floor `ϱ` of the group
`New.Shape.G₁`, the unitary group of `ϱ` hyperbolic planes plus `V_ϱ = X₀ ⊕ ℂ z`, where `X₀ = ℂ^κ`
is standard and `h(z, z) = -1`. `New.RealPlace.embedH` embeds `U(X₀)` (written `U 1`) in it.
`floorGroup l` is the subgroup that fixes the basis vectors of the floors below `l`.

* `New.Floors.complexPlace`, `New.Floors.complexBasis`: `ℂ` is a place (`New.Floors.Place`); a
  hyperbolic basis of `V_ϱ`.
* `New.Floors.lintegral_eq_polar`: polar coordinates on `ℂ^κ` by the unitary group.
* `New.Floors.cellChart`, `New.Floors.cellDensity`, `New.Floors.cellLaw`: for each floor a chart
  `ℂ → G₁` (a boost at the top for `c ≠ 0`, a Weyl element otherwise), its density, and the law of
  its inverse.
* `New.Floors.cartan_decomposition`: the Cartan decomposition `U(X₀) · boost · U(X₀)` of an element
  of the top floor group whose corner entry `h(z, σ z)` has absolute value above 1.
* `New.Floors.map_orbitPoint_cellLaw_top`: polar coordinates for the measure of the hyperboloid
  `h(v, v) = -1`.

Notions from other files:
* `New.Shape.middleGram`: for a scalar N, the diagonal matrix on κ plus one point, with entries 1 on
  κ and −N at the extra point.
* `New.Floors.FloorGroups.orbitPoint`: for b ≤ ϱ and an isometry g, the vector g⁻¹f_b, where
  f = (e_0, …, e_{ϱ-1}, z) is the frame; `𝔰.top` is the position ϱ of z.
* `New.Floors.HyperbolicBasis.floorQuadricMeasure`: the measure on a quadric in V_b, a level set of
  v ↦ h(v, v) (by default h(f_b, f_b)): the image of `New.Floors.Place.quadricMeasure` under the
  basis `F.floorBasis b`.
* `New.realFrameGram`: for y in G₁, the (ϱ+1)×(ϱ+1) complex matrix Z(y) of products h(f_j, y f_l) of
  the frame with its translate.

## Relation to the literature

Known results: polar coordinates on ℂ^κ, the Cartan decomposition of a unitary group of rank one,
and the invariant measure of the hyperboloid h(v, v) = −1, here written in the coordinates of the
top floor. Source: Knapp, Lie Groups Beyond an Introduction; Helgason, Groups and Geometric
Analysis, Ch. I §5.
-/

@[expose] public section

noncomputable section

namespace New.Floors

open MeasureTheory Measure Matrix Real Fintype Set Complex ComplexConjugate RealPlace Sum
  FloorGroups GaussianFourier ComplexOrder Function

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure under `r ↦ r i`,
modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant `c = π ^ 2`. -/
@[simps]
instance complexPlace : Place ℂ := by
  -- The kernel is the Gaussian `exp (-‖x‖²)`, and `gauss` says that its integral is `π`.
  have gauss := HasGaussianIntegral.integral_exp_eq (V := ℂ) one_pos
  have integrable := Integrable.of_integral_ne_zero (gauss.trans_ne (by simp))
  -- its Fourier transform, and the mass of `π exp (-‖x‖²)` as a Lebesgue integral
  have fourier (z : ℂ) := integral_cexp_neg_mul_sq_norm_add (b := 1) one_pos (2 * I) (z / I)
  have mass := ofReal_integral_norm_eq_lintegral_eNorm (integrable.const_mul π)
  refine .mk (toTraceOne := ⟨2⁻¹, by norm_num⟩) (skewUnit := .mk0 (I / 2) (by norm_num))
    (skewMeasure := volume.map fun r : ℝ ↦ ⟨r * I, by simp [skewAdjoint.mem_iff]⟩)
    (modulus := ⟨⟨(‖·‖ₑ ^ 2), by norm_num⟩, by norm_num [mul_pow]⟩)
    (ψ := ⟨wave, by norm_num [wave], by simp [← Complex.exp_add, sub_add_sub_comm, wave]⟩)
    (kernelBound := .ofReal (π ^ 2))
    (haar := ?haar) (continuous_psi := show Continuous wave by fun_prop [wave])
    (measurable_modulus := show Measurable fun x : ℂ ↦ ‖x‖ₑ ^ 2 by fun_prop)
    (star_skewUnit := by norm_num [neg_div]) (measurePreserving_split := ⟨by fun_prop, ?split⟩)
    (modulus_star_and_neg := by norm_num)
    (map_mulVec_volume := by norm_num +contextual
                               [TauCeti.map_mulVec_addHaar_eq_smul, ENNReal.inv_pow])
    (ae_isUnit := by simpa using ae_ne volume 0)
    (exists_locallyIntegrable_bound := ⟨(‖·‖⁻¹), ?int, by norm_num [ENNReal.inv_pow]⟩)
    (norm_psi := by norm_num)
    (exists_plancherel_kernel :=
      ⟨_, by fun_prop, integrable, fun _ ↦ (exp_pos _).le, by norm_num, ?ker⟩)
  case haar =>
    -- `r ↦ r * I` is a bicontinuous additive isomorphism onto the skew elements
    refine AddEquiv.isAddHaarMeasure_map _ ⟨⟨_, (·.val.im), by
      norm_num [LeftInverse], by
      simp_all [RightInverse, Complex.ext_iff, self_eq_neg, LeftInverse, skewAdjoint.mem_iff]⟩,
      by norm_num [add_mul]⟩ ?_ ?_
    all_goals
      norm_num
      fun_prop
  case split =>
    -- with `τ = 1 / 2` and `δ = I / 2` the splitting sends `(r I, s I)` to `r + s I`
    rw [map_prod_map, Measure.map_map, ← volume_preserving_equiv_real_prod.symm.2] <;> try fun_prop
    congr 1
    simp [Complex.ext_iff, funext_iff]
  -- the bound `‖x‖⁻¹` is locally integrable, ℂ having real dimension 2
  case int =>
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ (by fun_prop) <;>
      norm_num [rpow_neg_one]
  case ker =>
    -- by `fourier` the inner integral is `π exp (-‖z‖²)`, whose integral is `π ^ 2`
    simp_all [← Complex.exp_add, ↓sub_conj, mul_right_comm _ _ I, ← sub_eq_add_neg, sq,
      ← ofReal_norm, abs_of_pos pi_pos, neg_add_eq_sub, integral_const_mul, wave, norm_exp]
    grind

/-- Polar coordinates on `ℂ^κ`, with `m = |κ|`: for an index `k` in `κ` and measurable
`g : ℂ^κ → [0, ∞]`, `∫ g(ω) dω = ∫₀^∞ π^m r^(m-1) / (m-1)! ∫_{U(m)} g(h (√r x)) dh dr`, where `x` is
the basis vector of index `k`, `r` is the squared norm and `dh` is the Haar probability measure. -/
lemma lintegral_eq_polar (k : κ) {g : (κ → ℂ) → ENNReal} (hg : Measurable g) :
    ∫⁻ ω : κ → ℂ, g ω =
      ∫⁻ r : ℝ in Ioi 0,
        ENNReal.ofReal (sphereDensity (card κ) r / 2) *
          ∫⁻ h : U 1, g (h.val.val *ᵥ √r • Pi.single k 1) := by
  -- Average `g` over the unitary group, which preserves the volume; the average depends only on
  -- `r = |ω|²`, whose law is given by `measurePreserving_normSq_sphereDensity`.
  have : Nonempty κ := ⟨k⟩
  have rot (h : U 1) : ∫⁻ ω : κ → ℂ, g (h.val.val *ᵥ ω) = ∫⁻ ω : κ → ℂ, g ω :=
    (complexPlace.measurePreserving_mulVec _ (U.det (by simp) h).property.1).lintegral_comp hg
  calc ∫⁻ ω, g ω = ∫⁻ h : U 1, ∫⁻ ω, g (h.val.val *ᵥ ω) := by simp [rot]
    _ = ∫⁻ ω, ∫⁻ h : U 1, g (h.val.val *ᵥ ω) := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ ω : κ → ℂ, ∫⁻ h : U 1, g (h.val.val *ᵥ √‖star ω ⬝ᵥ ω‖ • Pi.single k 1) := by
      -- a unitary `u` takes `ω` to the multiple of the basis vector with the same norm
      refine lintegral_congr fun ω ↦ ?_
      obtain ⟨u, hu⟩ := exists_unitary_mulVec_eq ω (v := √‖star ω ⬝ᵥ ω‖ • Pi.single k 1)
        (by simp (disch :=
          positivity) [← ofReal_mul, norm_of_nonneg', dotProduct, conj_mul', Pi.single_apply])
      rw [← lintegral_mul_right_eq_self _ u]
      simp [← mulVec_mulVec, hu]
    _ = _ := by
      -- pass from `ω` to `r = |ω|²`
      refine ((measurePreserving_normSq_sphereDensity (κ := κ)).lintegral_comp
        (f := fun r : ℝ ↦ ∫⁻ h : U 1, g (h.val.val *ᵥ √r • Pi.single k 1)) (by fun_prop)).trans ?_
      exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)

/-- In the squared radius r = 2t + a, the Jacobian of the dilation cancels the half in
the radial density. For k > 1 its positive-part extension vanishes off the positive half-line. -/
lemma lintegral_sphereDensity_affine {k : ℕ} (hk : 1 < k) (a : ℝ) (F : ℝ → ENNReal) :
    (∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (sphereDensity k r / 2) * F r) =
      ∫⁻ t : ℝ, ENNReal.ofReal (sphereDensity k (2 * t + a)⁺) * F (2 * t + a) := by
  let G (r : ℝ) := ENNReal.ofReal (sphereDensity k r⁺) * F r
  have scale : ENNReal.ofReal |((2 : ℝ) ^ Module.finrank ℝ ℝ)⁻¹| = 2⁻¹ := by
    simp [ENNReal.ofReal_inv_of_pos two_pos]
  change _ = ∫⁻ t : ℝ, (fun s : ℝ ↦ G (s + a)) ((2 : ℝ) • t)
  rw [Measure.lintegral_comp_smul volume (fun s : ℝ ↦ G (s + a)) two_ne_zero,
    lintegral_add_right_eq_self, scale,
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.2 hr)]
    dsimp only [G]
    rw [posPart_eq_self.2 hr.le, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
      div_eq_mul_inv]
    ac_rfl
  · -- For k > 1 the density vanishes at the truncated radius zero.
    simp [G, hr, posPart_eq_zero.2 (le_of_not_gt hr), sphereDensity,
      show k - 1 ≠ 0 by omega]

end New.Floors

end
