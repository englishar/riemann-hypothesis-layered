module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.MeasureTheory.Group.Prod
public import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Strip.Lib.SiegelWeil.Mass
import Strip.Lib.General.LinearAlgebra.HermiteForm
import Strip.Lib.General.Measure.HaarNormalisation
public import Strip.Lib.SiegelWeil.OneVector.FinitePlaceDensity

/-! # `Strip.Lib.SiegelWeil.OneVector.FinitePlaceDensity`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.SiegelWeil.OneVector.FinitePlaceDensity`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.SiegelWeil.OneVector.FinitePlaceDensity` for the overview. -/

@[expose] public section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Ring Fintype FloorGroups Place Set Function
  SemilocalField

namespace IntegralPlace

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {𝔰 : Shape}

/-! ### Eichler maps to the last frame vector -/

variable {T : 𝔰.Form A} {e : 𝔰.BesselIndex → A} [H : IsHermitianUnit T.splitGram]

section Eichler

variable {u : 𝔰.BesselIndex → A}
  (hu_dual : star u ᵥ* T.splitGram = Pi.single (𝔰.besselFrame 𝔰.top) 1)
  (hu_last : u (𝔰.besselFrame 𝔰.top) = 0)

include hu_dual hu_last

/-- The scaled Eichler map attached to the last frame vector `z` itself is the identity. -/
lemma topEichler_single : topEichler hu_dual hu_last (Pi.single (𝔰.besselFrame 𝔰.top) 1) = 1 := by
  ext
  simp [coe_topEichler, topEichlerMatrix]

/-- The scaled Eichler map along `u` depends continuously on `e` at every point `e` such that
inversion is continuous at its entry at the last frame vector `z`. -/
lemma continuousAt_topEichler (h_inv : ContinuousAt inverse (e (𝔰.besselFrame 𝔰.top))) :
    ContinuousAt (topEichler hu_dual hu_last) e := by
  rw [(Matrix.unitaryGroupOf.isClosedEmbedding_val H.isUnit).continuousAt_iff]
  simp only [comp_def, coe_topEichler, topEichlerMatrix]
  exact continuousAt_const.add
    ((h_inv.comp_of_eq (continuousAt_apply _ e) rfl).smul (Continuous.continuousAt (by fun_prop)))

end Eichler

end IntegralPlace

/-! ### Fourier inversion for local densities -/

section Inversion

open Filter Topology NNReal
variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]
  {J : Matrix κ κ A} {l : skewAdjoint A → Measure (κ → A)}

/-- Duality on the skew elements. Let `u` be a hermitian unit, `y` hermitian, and `ψ` trivial on
traces. Then `b ↦ ψ (e b y)` is trivial on the skew `b` with `u b` integral if and only if `u⁻¹ δ y`
is integral, that is, lies in the ring of integers `O` of the place. Here `e = P.element`,
`e + ē = 1` and `δ = P.skewUnit`. -/
lemma IntegralPlace.psi_skew_eq_one_iff {u : Aˣ} (hu : star u.val = u) {y : A} (hy : star y = y)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) :
    (∀ b : skewAdjoint A, u * b.val ∈ O → P.ψ (P.element * b * y) = 1) ↔
      u⁻¹.val * (P.skewUnit * y) ∈ O := by
  have hu' : star u⁻¹.val = u⁻¹.val := by simp [← Units.coe_star_inv, (Units.ext hu : star u = u)]
  set v : A := u⁻¹.val * (P.skewUnit * y) with hv
  have v_skew : star v = -v := by simp [hv, hu', hy, P.star_skewUnit, mul_comm, mul_left_comm]
  refine ⟨fun h ↦ (P.self_dual v).1 fun r hr ↦ ?_, fun hv_int b hb ↦ ?_⟩
  · -- Take `b = u⁻¹ δ (r + r̄)`; then `r v` is `e b y` plus a trace.
    let b : skewAdjoint A := skewPart (u⁻¹.val * (r * P.skewUnit))
    have hb : b.val = u⁻¹.val * ((r + star r) * P.skewUnit) := by
      simp only [b, star_mul', hu', P.star_skewUnit]
      ring
    have b_int : u * b.val ∈ O := by
      rw [hb, u.mul_inv_cancel_left]
      exact mul_mem (add_mem hr (P.isAdelic.star_mem hr)) P.skewUnit_mem
    have h_split : r * v = P.element * b * y +
      (star P.element * r * v + star (star P.element * r * v)) := by
      rw [hb, star_mul', star_mul', star_star, v_skew, hv]
      linear_combination (-r * (u⁻¹.val * (P.skewUnit * y))) * P.element_add_star
    rw [h_split, P.ψ.map_add_eq_mul, h b b_int, hψ, mul_one]
  · -- `e b y` is the integral element `e δ⁻¹ (u b)` times `v`.
    have h_split : P.element * b * y = P.element * P.skewUnit⁻¹.val * (u * b.val) * v := by
      rw [hv]
      linear_combination (-P.element * b * y * (u * u⁻¹.val)) * P.skewUnit.inv_mul -
        P.element * b * y * u.mul_inv
    rw [h_split]
    exact (P.self_dual v).2 hv_int _ (mul_mem (mul_mem P.element_mem P.skewUnit_inv_mem) hb)

/-- Orthogonality of characters. Integrate `∫ f(x) ψ(e b (x* J x − α)) dx` over the skew elements
`b` with `u b` integral, with respect to `P.skewMeasure`. The result is the `P.skewMeasure`-measure
of these `b` times the mass of `f` on the slab where `u⁻¹ δ (x* J x − α)` is integral. Here `f ≥ 0`
is continuous of compact support, `J`, `u` and `α` are hermitian, `ψ` is trivial on traces,
`δ = P.skewUnit` is the skew unit of the place, `e = P.element` with `e + ē = 1`, and integral means
in the ring of integers `O` of the place. -/
lemma IntegralPlace.setIntegral_eq_slab (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (h_supp : HasCompactSupport f) {u : Aˣ}
    (hu : star u.val = u) {α : A} (hα : star α = α) :
    ∫ b : skewAdjoint A in {b : skewAdjoint A | u * b.val ∈ O},
        ∫ x : κ → A, f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - α)) ∂volume ∂P.skewMeasure =
      (P.skewMeasure {b : skewAdjoint A | u * b.val ∈ O} *
        ∫⁻ x : κ → A in {x : κ → A | u⁻¹.val * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - α)) ∈ O},
          f x).toReal := by
  classical
  let M : AddSubgroup (skewAdjoint A) :=
    P.integers.toAddSubgroup.comap ((AddMonoidHom.mulLeft u.val).comp (skewAdjoint A).subtype)
  have M_open : IsOpen (M : Set (skewAdjoint A)) :=
    isOpen_O.preimage (continuous_subtypeVal.const_mul _)
  have coe_M : (M : Set (skewAdjoint A)) = {b : skewAdjoint A | u.val * b.val ∈ O} := rfl
  have M_fin : P.skewMeasure M ≠ ∞ := by simp [coe_M, P.skewMeasure_setOf_mul_mem u hu]
  have : IsFiniteMeasure (P.skewMeasure.restrict M) := isFiniteMeasure_restrict.2 M_fin
  let slab : Set (κ → A) := {x | u⁻¹.val * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - α)) ∈ O}
  have slab_meas : MeasurableSet slab := isOpen_O.measurableSet.preimage (by fun_prop)
  have f_int : Integrable fun x ↦ (f x : ℝ) :=
    (NNReal.continuous_coe.comp hf).integrable_of_hasCompactSupport (h_supp.comp_left rfl)
  have h_int : Integrable (uncurry fun (b : skewAdjoint A) (x : κ → A) ↦
      f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - α)))
        ((P.skewMeasure.restrict M).prod volume) :=
    (f_int.comp_snd _).mono' (by fun_prop) (by simp [uncurry])
  -- For fixed `x` the character of `M` is trivial exactly on the slab.
  have inner (x : κ → A) :
      ∫ b in M, f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - α)) ∂P.skewMeasure =
      (P.skewMeasure.real M * slab.indicator (fun x ↦ (f x : ℝ)) x : ℝ) := by
    have hy : star (star x ⬝ᵥ J *ᵥ x - α) = star x ⬝ᵥ J *ᵥ x - α := by
      simp [IsHermitian.star_dotProduct_mulVec_comm hJ, hα]
    have h_char (b b' : skewAdjoint A) :
        P.ψ (P.element * ↑(b + b') * (star x ⬝ᵥ J *ᵥ x - α)) =
          P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - α)) *
            P.ψ (P.element * b'.val * (star x ⬝ᵥ J *ᵥ x - α)) := by
      rw [AddSubgroup.coe_add, mul_add, add_mul, P.ψ.map_add_eq_mul]
    rw [integral_const_mul, setIntegral_char M_open h_char]
    have h_triv : (∀ b ∈ M, P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - α)) = 1) ↔ x ∈ slab :=
      psi_skew_eq_one_iff hu hy hψ
    simp only [h_triv]
    by_cases hx : x ∈ slab <;> simp [hx, mul_comm (f x : ℂ)]
  calc
    _ = ∫ x, ∫ b in M, f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - α)) ∂P.skewMeasure :=
      integral_integral_swap h_int
    _ = (P.skewMeasure.real M * ∫ x in slab, (f x : ℝ) : ℝ) := by
      simp only [inner, integral_complex_ofReal, integral_const_mul, integral_indicator slab_meas]
    _ = _ := by
      change _ = ((P.skewMeasure M * ∫⁻ x in slab, (f x : ℝ≥0∞)).toReal : ℂ)
      rw [toReal_mul, lintegral_coe_eq_integral _ f_int.restrict,
        toReal_ofReal (integral_nonneg fun x ↦ (f x).coe_nonneg), Measure.real]

/-- Let the family `l` of measures on the quadrics, indexed by skew elements, disintegrate Haar
measure along `x ↦ x* J x`, let `δ = P.skewUnit` and let `t` be skew. For continuous `f ≥ 0`, the
mass of `f` on the slab where `c δ (x* J x - δ⁻¹ t)` is integral is the integral of the masses of
`f` on the quadrics with index `t + b`, over the skew `b` with `c b` integral. -/
lemma Place.IsDisintegration.setLIntegral_slab (h : P.IsDisintegration volume J l)
    {f : (κ → A) → ℝ≥0} (hf : Continuous f) (c : A) (t : skewAdjoint A) :
    ∫⁻ x : κ → A in {x : κ → A | c * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t)) ∈ O},
      f x =
      ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | c * b.val ∈ O},
        ∫⁻ x : κ → A, f x ∂l (b + t) ∂P.skewMeasure := by
  let W : Set A := {a | c * (P.skewUnit * (a - P.skewUnit⁻¹.val * t)) ∈ O}
  have W_meas : MeasurableSet W := isOpen_O.measurableSet.preimage (by fun_prop)
  have mem_W (b : skewAdjoint A) : P.skewUnit⁻¹.val * (b.val + t.val) ∈ W ↔ c * b.val ∈ O := by
    simp [W, ← mul_sub]
  -- Write both restrictions as indicators; both sets are preimages of the open set `O`.
  have slab_meas : MeasurableSet
      {x : κ → A | c * (P.skewUnit * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t)) ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  have cut_meas : MeasurableSet {b : skewAdjoint A | c * b.val ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  rw [← lintegral_indicator slab_meas, ← lintegral_indicator cut_meas]
  calc
    _ = ∫⁻ x, W.indicator 1 (star x ⬝ᵥ J *ᵥ x) * f x := by simp [W, indicator]
    _ = ∫⁻ b, ∫⁻ x, W.indicator 1 (P.skewUnit⁻¹.val * b.val) * f x ∂l b ∂P.skewMeasure :=
      h.lintegral_eq (fun p ↦ W.indicator 1 p.1 * f p.2) (by fun_prop (disch := exact W_meas))
    _ = ∫⁻ b, ∫⁻ x, W.indicator 1 (P.skewUnit⁻¹.1 * (b + t).1) * f x ∂l (b + t) ∂P.skewMeasure :=
      (lintegral_add_right_eq_self _ t).symm
    _ = _ := lintegral_congr fun b ↦ by
      by_cases hb : c * b.val ∈ O <;> simp [indicator, mem_W, hb]

/-- Let `g` be continuous on the skew elements and `V` a neighbourhood of `g t`. For every unit `y`
close to zero, `g (b + t)` lies in `V` for all skew `b` in `y ȳ O`, that is, with
`(y ȳ)⁻¹ b ∈ O`. -/
private lemma eventually_forall_apply_add_mem {g : skewAdjoint A → ℝ≥0∞} (hg : Continuous g)
    (t : skewAdjoint A) {V : Set ℝ≥0∞} (hV : V ∈ 𝓝 (g t)) :
    ∀ᶠ y : Aˣ in comap Units.val (𝓝 0),
      ∀ b : skewAdjoint A, (y * star y)⁻¹.val * b.val ∈ O → g (b + t) ∈ V := by
  have h_cont : Continuous fun z : A × A ↦
      g (skewPart (P.element * (z.1 * star z.1) * z.2) + t) := by fun_prop
  have small : ∀ᶠ y in 𝓝 (0 : A), ∀ r ∈ (P.integers : Set A),
      g (skewPart (P.element * (y * star y) * r) + t) ∈ V := by
    refine isCompact_O.eventually_forall_of_forall_eventually fun r _ ↦ ?_
    -- At `y = 0` the argument of `g` is `t`.
    exact h_cont.tendsto' (0, r) (g t) (congrArg g (by ext; simp)) hV
  filter_upwards [tendsto_comap small] with y hy b hb
  have b_eq : skewPart (P.element * (y * star y).val * ((y * star y)⁻¹.val * b.val)) = b := by
    ext
    rw [mul_assoc, Units.mul_inv_cancel_left]
    simp [skewAdjoint.star_val_eq, ← add_mul]
  rw [← b_eq]
  exact hy _ hb

/-- The mean of a continuous function over the skew elements `t + b` with `b ∈ y ȳ O` tends to its
value at `t` as the unit `y` tends to zero. The factor, the measure of the `b` with `y ȳ b ∈ O`, is
the inverse of the measure of the skew elements of `y ȳ O`. -/
lemma IntegralPlace.tendsto_average_skew {g : skewAdjoint A → ℝ≥0∞} (hg : Continuous g)
    (t : skewAdjoint A) :
    Tendsto (fun y : Aˣ ↦ P.skewMeasure {b : skewAdjoint A | (y * star y).val * b.val ∈ O} *
        ∫⁻ b : skewAdjoint A in {b : skewAdjoint A | (y * star y)⁻¹.val * b.val ∈ O},
          g (b + t) ∂P.skewMeasure)
      (comap Units.val (𝓝 0)) (𝓝 (g t)) := by
  have u_star (y : Aˣ) : star (y * star y).val = (y * star y).val := by simp [mul_comm]
  have u_inv_star (y : Aˣ) : star (y * star y)⁻¹.val = (y * star y)⁻¹.val := by
    simp [← Units.coe_star_inv, mul_comm]
  -- The two sets have reciprocal measures, so the mean of a constant is that constant.
  have mean_const (y : Aˣ) (a : ℝ≥0∞) : P.skewMeasure {b | (y * star y).val * b.val ∈ O} *
      ∫⁻ _ in {b : skewAdjoint A | (y * star y)⁻¹.val * b.val ∈ O}, a ∂P.skewMeasure = a := by
    rw [setLIntegral_const, P.skewMeasure_setOf_mul_mem _ (u_star y),
      P.skewMeasure_setOf_mul_mem _ (u_inv_star y), P.modulus_inv, ENNReal.inv_rpow, inv_inv]
    -- The goal is `r⁻¹ * (a * r) = a` with `r = modulus (y * star y) ^ (1 / 2)`.
    rw [mul_left_comm, ENNReal.inv_mul_cancel (by simp) (by simp [mul_eq_top]), mul_one]
  -- The values of `g` on these elements lie in any given neighbourhood of `g t` if `y` is small.
  have near {V : Set ℝ≥0∞} (hV : V ∈ 𝓝 (g t)) : ∀ᶠ y : Aˣ in comap Units.val (𝓝 0),
      ∀ b : skewAdjoint A, (y * star y)⁻¹.val * b.val ∈ O → g (b + t) ∈ V :=
    eventually_forall_apply_add_mem hg t hV
  have ball_meas (y : Aˣ) : MeasurableSet {b : skewAdjoint A | (y * star y)⁻¹.val * b.val ∈ O} :=
    isOpen_O.measurableSet.preimage (by fun_prop)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨a', ha_lt, ha'_lt⟩ : ∃ a' : ℝ≥0∞, a < a' ∧ a' < g t := exists_between ha
    filter_upwards [near (Ioi_mem_nhds ha'_lt)] with y hy
    refine ha_lt.trans_le ?_
    rw [← mean_const y a']
    exact mul_le_mul_right (setLIntegral_mono' (ball_meas y) fun b hb ↦ (hy b hb).le) _
  · obtain ⟨a', ha'_lt, ha_lt⟩ : ∃ a' : ℝ≥0∞, g t < a' ∧ a' < a := exists_between ha
    filter_upwards [near (Iio_mem_nhds ha'_lt)] with y hy
    refine lt_of_le_of_lt ?_ ha_lt
    rw [← mean_const y a']
    exact mul_le_mul_right (setLIntegral_mono' (ball_meas y) fun b hb ↦ (hy b hb).le) _

/-- Fourier inversion for local densities. Let the measures `l b`, indexed by skew `b`, disintegrate
Haar measure along `x ↦ x* J x` for a hermitian `J`, let `ψ` be trivial on traces, and let `f ≥ 0`
be continuous of compact support. Put `δ = P.skewUnit` and let `t` be skew. If the function
`b ↦ ∫ f(x) ψ(e b (x* J x - δ⁻¹ t)) dx` is integrable on the skew elements, its integral, the
density of `f` at `δ⁻¹ t`, is the integral of `f` against `l t`. Here `e = P.element` and
`e + ē = 1`. -/
theorem IntegralPlace.integral_skewMeasure_eq_toReal_lintegral (h : P.IsDisintegration volume J l)
    (hJ : Jᴴ = J) (hψ : ∀ x : A, P.ψ (x + star x) = 1) {f : (κ → A) → ℝ≥0} (hf : Continuous f)
    (h_supp : HasCompactSupport f) (t : skewAdjoint A)
    (h_int : Integrable (fun b : skewAdjoint A ↦ ∫ x : κ → A,
      f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t))) P.skewMeasure) :
    ∫ b : skewAdjoint A, ∫ x : κ → A,
      f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t))
      ∂volume ∂P.skewMeasure = (∫⁻ x : κ → A, f x ∂l t).toReal := by
  -- Cut the frequency to `y ȳ b ∈ O`. The cut integral is the mean of the masses of the quadrics
  -- with index in `t + y ȳ O`. Let the unit `y` tend to zero.
  obtain ⟨(mass_cont : Continuous fun b : skewAdjoint A ↦ ∫⁻ x, f x ∂l b),
      (mass_fin : ∀ b : skewAdjoint A, ∫⁻ x, f x ∂l b < ∞)⟩ := h.continuous_and_lt_top hf h_supp
  -- Units are dense, so they can tend to zero.
  have units_neBot : (comap Units.val (𝓝 (0 : A))).NeBot := comap_neBot fun s hs ↦ by
    simpa [Set.Nonempty, IsUnit, and_comm] using
      (dense_of_ae P.ae_isUnit).inter_nhds_nonempty hs
  let cut (y : Aˣ) : Set (skewAdjoint A) := {b | (y * star y).val * b.val ∈ O}
  have cover : AECover P.skewMeasure (comap Units.val (𝓝 0)) cut := by
    refine ⟨.of_forall fun b ↦ ?_, fun _ ↦ isOpen_O.measurableSet.preimage (by fun_prop)⟩
    have h_small : Tendsto (fun y : A ↦ y * star y * b.val) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact tendsto_comap.eventually (h_small.eventually (isOpen_O.mem_nhds (zero_mem O)))
  have h_cut (y : Aˣ) :
      ∫ b in cut y, ∫ x, f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t))
          ∂volume ∂P.skewMeasure =
        (P.skewMeasure (cut y) * ∫⁻ b in {b : skewAdjoint A | (y * star y)⁻¹.val * b.val ∈ O},
          ∫⁻ x, f x ∂l (b + t) ∂P.skewMeasure).toReal := by
    rw [← h.setLIntegral_slab hf]
    exact setIntegral_eq_slab hJ hψ hf h_supp (by simp [mul_comm])
      (by simp [skewAdjoint.star_val_eq])
  have h_mean : Tendsto (fun y : Aˣ ↦ (P.skewMeasure (cut y) *
      ∫⁻ b in {b : skewAdjoint A | (y * star y)⁻¹.val * b.val ∈ O}, ∫⁻ x, f x ∂l (b + t)
        ∂P.skewMeasure).toReal) (comap Units.val (𝓝 0)) (𝓝 (∫⁻ x, f x ∂l t).toReal) :=
    (tendsto_toReal (mass_fin t).ne).comp (tendsto_average_skew mass_cont t)
  -- The cut integrals tend both to the full integral and to the mass of the quadric.
  refine tendsto_nhds_unique (cover.integral_tendsto_of_countably_generated h_int) ?_
  simp only [h_cut]
  exact (Complex.continuous_ofReal.tendsto _).comp h_mean

/-- The density of `f ≥ 0` has norm at most the integral of `f` over the quadric. If the outer
integrand is not integrable, the left side is zero by convention.

This is a one-sided form of Fourier inversion for the fiber integrals of a hermitian form at finite
places: an upper bound in norm, for continuous `f ≥ 0` of compact support, rather than an
equality. -/
lemma IntegralPlace.enorm_localDensity_le (h : P.IsDisintegration volume J l) (hJ : Jᴴ = J)
    (hψ : ∀ x : A, P.ψ (x + star x) = 1) {f : (κ → A) → ℝ≥0} (hf : Continuous f)
    (h_supp : HasCompactSupport f) (t : skewAdjoint A) :
    ‖∫ b : skewAdjoint A, ∫ x : κ → A,
      f x * P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t))
      ∂volume ∂P.skewMeasure‖ₑ ≤ ∫⁻ x : κ → A, f x ∂l t := by
  by_cases h_int : Integrable (fun b : skewAdjoint A ↦ ∫ x, f x *
      P.ψ (P.element * b.val * (star x ⬝ᵥ J *ᵥ x - P.skewUnit⁻¹.val * t))) P.skewMeasure
  · simp [integral_skewMeasure_eq_toReal_lintegral h hJ hψ hf h_supp t h_int, ← ofReal_norm,
    ofReal_toReal_le]
  · simp [integral_undef h_int]

end Inversion

/-- Let `μ` on `X` and `ν` on `Y` be s-finite translation-invariant measures on additive groups,
with `ν` also invariant under negation, and let `ι : Y → X` and `p : X → Y` be measurable maps
with `p (ι y + x) = y + p x` for all `x : X` and `y : Y`. Then the map
`(x, y) ↦ (ι (y - p x) + x, p x)` preserves `μ.prod ν`. -/
private lemma measurePreserving_section_shear {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableAdd₂ X] [MeasurableAdd₂ Y]
    [MeasurableNeg Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {ι : Y → X} {p : X → Y}
    (hι : Measurable ι) (hp : Measurable p) (h_sec : ∀ (y : Y) (x : X), p (ι y + x) = y + p x) :
    MeasurePreserving (fun q : X × Y ↦ (ι (q.2 - p q.1) + q.1, p q.1))
      (μ.prod ν) (μ.prod ν) := by
  -- The map is a composite of three shears and two swaps of the factors.
  have shear₁ : MeasurePreserving (fun q : X × Y ↦ (q.1, q.2 - p q.1)) (μ.prod ν) (μ.prod ν) := by
    simpa [sub_eq_add_neg] using TauCeti.measurePreserving_skew_add_right μ ν (0 : X) hp.neg
  have shear₂ : MeasurePreserving (fun q : Y × X ↦ (q.1, ι q.1 + q.2)) (ν.prod μ) (ν.prod μ) := by
    simpa [add_comm] using TauCeti.measurePreserving_skew_add_right ν μ (0 : Y) hι
  have shear₃ : MeasurePreserving (fun q : X × Y ↦ (q.1, p q.1 - q.2)) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).skew_product (g := fun x y ↦ p x - y) (by fun_prop)
      (.of_forall fun x ↦ ν.map_sub_left_eq_self (p x))
  have h_eq : (fun q : X × Y ↦ (ι (q.2 - p q.1) + q.1, p q.1)) =
      (fun q ↦ (q.1, p q.1 - q.2)) ∘ Prod.swap ∘ (fun q ↦ (q.1, ι q.1 + q.2)) ∘
        Prod.swap ∘ fun q ↦ (q.1, q.2 - p q.1) := by
    ext q <;> simp [h_sec]
  rw [h_eq]
  exact shear₃.comp (measurePreserving_swap.comp
    (shear₂.comp (measurePreserving_swap.comp shear₁)))

/-- For s-finite, translation-invariant measures `μ` on `X` and `ν` on `Y` (additive groups, with
`ν` also invariant under negation), let measurable maps `ι : Y → X` and `p : X → Y` satisfy
`p (ι y + x) = y + p x`, and let `K` be a measurable set with `ν K = 1`. If
`f (ι y + x) = c x * a (y + p x)` whenever `p x ∈ K`, then `∫ f ∂μ` equals the product of `∫ c ∂μ`
over `p ⁻¹' K` and `∫ a ∂ν`. -/
lemma integral_eq_mul_of_section {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableAdd₂ X] [MeasurableNeg X]
    [MeasurableAdd₂ Y] [MeasurableNeg Y] {μ : Measure X} (ν : Measure Y) [SFinite μ] [SFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {ι : Y → X} {p : X → Y}
    (hι : Measurable ι) (hp : Measurable p) (h_sec : ∀ (y : Y) (x : X), p (ι y + x) = y + p x)
    {K : Set Y} (hK : MeasurableSet K) (K_one : ν K = 1) {f c : X → ℂ} {a : Y → ℂ}
    (hf : ∀ (y : Y) (x : X), p x ∈ K → f (ι y + x) = c x * a (y + p x)) :
    ∫ x : X, f x ∂μ = (∫ x : X in p ⁻¹' K, c x ∂μ) * ∫ y : Y, a y ∂ν := by
  -- The map `e (x, y) = (ι (y - p x) + x, p x)` preserves `μ × ν` and carries
  -- `f (x) * 𝟙_K (y)` back to `𝟙_(p ⁻¹' K) (x) * c x * a (y)`.
  have h_sub (x : X) (y : Y) : p (x - ι y) = p x - y := by
    simpa [eq_sub_iff_add_eq'] using (h_sec y (x - ι y)).symm
  let e : X × Y ≃ᵐ X × Y :=
    { toFun q := (ι (q.2 - p q.1) + q.1, p q.1)
      invFun q := (q.1 - ι (p q.1 - q.2), p q.1)
      left_inv _ := by simp [h_sec]
      right_inv _ := by simp [h_sub]
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  have he : MeasurePreserving e (μ.prod ν) (μ.prod ν) :=
    measurePreserving_section_shear hι hp h_sec
  calc
    _ = ∫ q : X × Y, f q.1 * K.indicator 1 q.2 ∂μ.prod ν := by
      simp [integral_prod_mul f, integral_indicator hK, K_one, Measure.real, Set.univ_inter]
    _ = ∫ q : X × Y, (p ⁻¹' K).indicator c q.1 * a q.2 ∂μ.prod ν := by
      rw [← he.integral_comp']
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      by_cases hq : p q.1 ∈ K <;> simp [e, hf, hq]
    _ = _ := by rw [integral_prod_mul, integral_indicator (hp hK)]

end New.Floors
