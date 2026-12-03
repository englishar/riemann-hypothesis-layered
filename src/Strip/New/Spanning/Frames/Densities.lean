module

import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Strip.New.Spanning.Bessel.Basic
public import Strip.New.Spanning.Frames.Depth
import Strip.New.Spanning.Frames.QuadricPlancherel
import Strip.New.Spanning.Frames.TwoGauges

/-!
# The densities as integrals over pairs of frames

For a cut Bessel function `W` and two heads (sequences of units `p`, `q`), the form of floor `j` is
a density times an integral, over a position `x` and two frames, of a weighted product of two
correlations. The file defines these forms and their majorants, and proves the descent from one
floor to the next.

Notions from other files:
* `F : PlaceData ι T m` is the data of a place: the measures of the floors, the level `F.levelUnit`
  and the compact set `F.boxSet` (the box) of the unitary group `T.G`; a `Gauge F` is a notion of
  size with a number Λ = `Γ.loss` whose powers bound moduli and volumes.
* G^(l) = `floorGroup l` and R^(l) = `partialUnitriangularGroup l` are the subgroups described in
  `Strip.New.Spanning.Frames.Lengths`, and 𝖴 = `T.besselU` is the Bessel unipotent group. A point `g` is
  near at `j` (`F.IsNear j g`) if R^(j) g meets the box.
* θ_j = `F.floorMeasure j` is the measure of floor `j`, 𝗆_j = `F.partialGroupMeasure 0 j` the
  convolution of the Heisenberg and floor measures of the floors below `j`, and 𝖬 = `F.groupMeasure`
  that of all floors.
* `F.partialCorrelation j k g y` is the correlation from floor `j` on, the integral of
  `k (σ g) (σ y)` against `F.quotientMeasureFrom j`, the convolution of the θ_l with l ≥ j.
* w_p = `weylElem j p` is the Weyl element of the first `j` hyperbolic pairs with the entries `p a`,
  and `weylRatio j p q` is the diagonal element w_q⁻¹ w_p.

## Main definitions and results

* `New.Floors.PlaceData.IsCut`, `New.Floors.PlaceData.floorForm`,
  `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the forms and
  their majorants.
* `New.Floors.Gauge.inner_besselOrbitalIntegral`: the product of two orbital integrals as a double
  integral.
* `New.Floors.Gauge.isPairingKernel_frameCorrelation`: the rules for correlations.
* `New.Floors.PlaceData.floorForm_zero_eq_integral`: the mass: the form of floor 0 is the integral
  of a square.
* `New.Floors.Gauge.integral_weight_mul_floorForm_succ`,
  `New.Floors.Gauge.integral_psi_mul_floorForm_succ`: descent from one floor to the next.

## Relation to the literature

See `Twist.New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups ComplexConjugate InnerProductSpace
  PlaceData Finset Function RCLike Place

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {𝔰 : Shape} (j : ℕ)
  {T : 𝔰.Form A} [H : IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

section

/-- The density κ_j of two sequences of units `p`, `q`: the product over `a < j` of
`modulus (p a * q a) ^ (d a / 2)` with `d a = 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))`. The power `d a / 2` is
written as the `d a`-th power of a square root. -/
def PlaceData.headDensity (_ : PlaceData ι T m) : ℝ≥0∞ :=
  ∏ a ∈ .range j, (P.modulus (p a * q a) ^ (2⁻¹ : ℝ)) ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))

/-- The correlation `⟨W x, W (d y)⟩` of two points, the second translated by `d`. -/
@[simp] abbrev frameCorrelation (d x y : T.G) : ℂ := ⟪W x, W (d * y)⟫_ℂ

/-- W is a Bessel function of frequency η: bounded, measurable, with W(ux) = ψ(η σ(u))W(x) for u in
𝖴 = `T.besselU`, where σ(u) = `simpleRootSum u` is the superdiagonal sum of the frame block. -/
structure Place.IsBessel (η : Aˣ) : Prop extends IsBoundedMeasurable W where
  /-- Left translation by u in the Bessel unipotent group multiplies W by
  ψ(η · `simpleRootSum u`). -/
  map_unipotent_mul : ∀ u ∈ T.besselU, ∀ x : T.G, W (u * x) = ψ (η * simpleRootSum u) • W x

namespace PlaceData

/-- W is a cut Bessel function for the place datum: Bessel of frequency `F.levelUnit⁻¹`, and zero at
x unless ux lies in the box `F.boxSet` for some u in 𝖴 = `T.besselU`. -/
structure IsCut : Prop extends P.IsBessel W F.levelUnit⁻¹ where
  /-- W vanishes off the translates of the box `F.boxSet` by the Bessel unipotent group. -/
  exists_mul_mem_box : ∀ {x : T.G}, W x ≠ 0 → ∃ u ∈ T.besselU, u * x ∈ F.boxSet

/-- The squared L² norm of the correlation ⟪W x, W y⟫ for the measure `F.quotientMeasureFrom 0` in
both variables, which stands for integration over 𝖴∖G. -/
def pairingNormSq : ℝ≥0∞ :=
  ∫⁻ x : T.G, ∫⁻ y : T.G, ‖⟪W x, W y⟫_ℂ‖ₑ ^ 2 ∂F.quotientMeasureFrom 0 ∂F.quotientMeasureFrom 0

/-- The majorant of the form at the position `x`: the integral against
𝗆_j = `F.partialGroupMeasure 0 j` of the product of two factors `F.pivotL1Norm j`, one for each
kernel, each the integral over floor j of the modulus of the partial correlation from floor j + 1
on. -/
def formMajorant : ℝ≥0∞ :=
  ∫⁻ g : T.G, F.pivotL1Norm j (frameCorrelation W 1) g (g * x) *
    F.pivotL1Norm j (frameCorrelation W (weylRatio j p q)) ((weylElem j p)⁻¹ * g)
      ((weylElem j p)⁻¹ * g * x) ∂F.partialGroupMeasure 0 j

end PlaceData

/-- The product of the second moments `F.weightedSquareIntegral` of the two correlations at `x`,
times the constant made of the squared product of `F.floorModulus a (p a)⁻¹` over a < j and of the
cube of `Γ.floorsConst`. A number has the gain `ς` at `x` if its square is at most `ς ^ 2` times
this product; the density `F.headDensity` is not included. -/
def Gauge.weightedSquareProduct : ℝ≥0∞ :=
  (∏ a ∈ .range j, F.floorModulus a (p a)⁻¹) ^ 2 * Γ.floorsConst ^ 3 *
    F.weightedSquareIntegral 0 (frameCorrelation W 1) x * F.weightedSquareIntegral j
      (frameCorrelation W (weylRatio j p q)) x

namespace PlaceData

/-- At the position `x`, the point `y` is active for the heads `p`, `q`: the correlation of `y` and
`y x` is not zero, and both points are near at `j` after the Weyl elements are undone. -/
structure IsActive (y : T.G) : Prop where
  /-- The correlation of the two points is not zero. -/
  inner_ne_zero : ⟪W y, W (y * x)⟫_ℂ ≠ 0
  /-- The point `w_p⁻¹ y` is near at `j`. -/
  isNear_left : F.IsNear j ((weylElem j p)⁻¹ * y)
  /-- The point `w_q⁻¹ y x` is near at `j`. -/
  isNear_right : F.IsNear j ((weylElem j q)⁻¹ * (y * x))

/-- At the position `x`, every active point `y` has a frame vector e_a with `j ≤ a` whose depth
`F.depth a y x` is at least `D`. -/
def HasDeepVector (D : ℝ≥0∞) : Prop :=
  ∀ y : T.G, F.IsActive j p q W x y → ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ D ≤ F.depth a y x

variable {j p q W x}

/-- Every active point `y` at the position `x` has a frame vector e_a with `j ≤ a` of depth at least
`σ⁻¹` if and only if it has such a vector whose set of products `F.stableProducts a y x` has volume
at most `σ`. -/
lemma hasDeepVector_inv_iff {σ : ℝ≥0∞} : F.HasDeepVector j p q W x σ⁻¹ ↔
    ∀ y : T.G, F.IsActive j p q W x y →
      ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ volume (F.stableProducts a y x) ≤ σ := by
  simp only [HasDeepVector, le_depth_iff, inv_inv]

end PlaceData

end

variable {j p q W x}

/-- A cut Bessel function `W` vanishes off the points near at `j`, for every `j`: if `W x ≠ 0`, then
`u x` lies in the box `F.boxSet` for some `u` in `partialUnitriangularGroup j`. -/
theorem PlaceData.IsCut.isNear_of_ne_zero (hk : F.IsCut W) (h : W x ≠ 0) : F.IsNear j x := by
  obtain ⟨u, hu, hu_box⟩ : ∃ u ∈ T.besselU, u * x ∈ F.boxSet := hk.exists_mul_mem_box h
  exact ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu, hu_box⟩

/-- Let `W` be a cut Bessel function for the place datum `F`, which has a gauge, and `p`, `q` two
sequences of units. The kernel `⟪W g, W (w y)⟫`, with `w` = `weylRatio j p q`, satisfies the rules
of `New.Floors.PlaceData.IsPairingKernel`: it is measurable, transforms by a character under the
unipotent groups, its `w` commutes with the group of floor `j`, it has bounded mass, and its partial
correlations vanish unless the first point is near. -/
lemma Gauge.isPairingKernel_frameCorrelation (Γ : Gauge F) (hW : F.IsCut W) (j : ℕ) (p q : ℕ → Aˣ) :
    F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) := by
  have hW_meas : StronglyMeasurable W := hW.stronglyMeasurable
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : T.G, ‖W y‖ ≤ C := hW.bounded
  refine
    { measurable := by fun_prop
      equivariance := fun {l u v} hu hv g y ↦ ?_
      conj_eq_self := fun σ hσ ↦ ?_
      exists_lintegral_le := fun l ↦ ?_
      isNear_of_partialCorrelation_ne_zero := fun {l g y} h_ne ↦ ?_ }
  · -- The law holds under the integral. Move `u` and `v` to the left by conjugation; they stay in
    -- the Bessel group `besselU`, where `W` transforms by the character
    -- `ψ (simpleRootSum · / F.levelUnit)`.
    simp only [partialCorrelation, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_descConv_mem ae_floorMeasure_mem] with σ hσ
    have hσ' : σ ∈ floorGroup l := floorGroup_anti l.le_succ hσ
    have h_left : W (σ * (u * g)) = ψ (F.levelUnit⁻¹.val * simpleRootSum (σ * u * σ⁻¹)) • W
      (σ * g) := by
      rw [show σ * (u * g) = σ * u * σ⁻¹ * (σ * g) by group]
      exact hW.map_unipotent_mul _ (unipotentBelow_le_besselU (conj_mem_unipotentBelow hσ' hu))
        (σ * g)
    let v' : T.G := (weylRatio j q p)⁻¹ * (σ * v * σ⁻¹) * weylRatio j q p
    have hv' : v' ∈ T.besselU :=
      conj_mem_unitriangular (by simp [coe_weylRatio, blockTriangular_diagonal])
        (unipotentBelow_le_besselU (conj_mem_unipotentBelow hσ' hv))
    have h_right : W (weylRatio j p q * (σ * (v * y))) =
        ψ (F.levelUnit⁻¹.val * simpleRootSum v') • W (weylRatio j p q * (σ * y)) := by
      have h_point : weylRatio j p q * (σ * (v * y)) = v' * (weylRatio j p q * (σ * y)) := by
        simp [v', weylRatio, mul_assoc]
      rw [h_point, hW.map_unipotent_mul v' hv']
    -- Conjugation by `σ` keeps the entries summed by `simpleRootSum`, and `weylRatio` is diagonal.
    have h_sum_left : simpleRootSum (σ * u * σ⁻¹) = simpleRootSum u :=
      sum_congr rfl fun a _ ↦ superdiag_conj_eq hu hσ
    have h_sum_right :
        simpleRootSum v' = simpleRootSum (weylRatio j p q * v * (weylRatio j p q)⁻¹) := by
      -- `besselFrame_castSucc` would rewrite the indices that `superdiag_conj_eq` has to match.
      simp [v', simpleRootSum, ← superdiag_conj_eq hv hσ, -besselFrame_castSucc, weylRatio_inv,
        coe_weylRatio]
    simp only [frameCorrelation, h_left, h_right]
    -- The first scalar leaves the inner product conjugated, that is inverted.
    rw [h_sum_left, h_sum_right, inner_smul_left, inner_smul_right, mul_sub, P.ψ.map_sub_eq_div,
      ← inv_eq_conj (P.norm_psi _), div_eq_mul_inv]
    ring
  · exact (commute_weylRatio hσ).mul_inv_cancel
  · -- The kernel is bounded and lives on near points, whose mass on each floor is at most the
    -- finite number `V` given by `floorMassLe_one`.
    obtain ⟨V, hV_ne, hV⟩ : ∃ V : ℝ≥0∞, V ≠ ∞ ∧ ∀ a : Fin 𝔰.n, F.FloorMassLe a V 1 := by
      refine ⟨_, ne_of_lt ?_, Γ.floorMassLe_one⟩
      grw [Γ.volume_ofSize_le]
      finiteness [Γ.loss_ne_top]
    refine ⟨.ofReal (|C| * C) * V ^ (𝔰.n - l), by finiteness, fun g y ↦ ?_⟩
    let near : Set T.G := {σ : T.G | F.IsNear (𝔰.ϱ + 2) (σ * g)}
    let modulus (σ : T.G) : ℝ≥0∞ := ‖⟪W (σ * g), W (weylRatio j p q * (σ * y))⟫_ℂ‖ₑ
    have h_supp : support modulus ⊆ near := fun σ hσ ↦
      hW.isNear_of_ne_zero fun h_zero ↦ hσ (by simp [modulus, h_zero])
    have h_bound (σ : T.G) : modulus σ ≤ .ofReal (|C| * C) := by
      unfold modulus
      grw [← ofReal_norm, norm_inner_le_norm, hC, le_abs_self C, hC]
    calc ∫⁻ σ : T.G, modulus σ ∂F.quotientMeasureFrom l
      _ = ∫⁻ σ : T.G in near, modulus σ ∂F.quotientMeasureFrom l :=
        (setLIntegral_eq_of_support_subset h_supp).symm
      _ ≤ ∫⁻ _ : T.G in near, .ofReal (|C| * C) ∂F.quotientMeasureFrom l := lintegral_mono h_bound
      _ = .ofReal (|C| * C) * F.quotientMeasureFrom l near := setLIntegral_const _ _
      _ ≤ .ofReal (|C| * C) * V ^ (𝔰.n - l) := by
        gcongr
        exact quotientMeasureFrom_isNear_le hV l g
  · -- If `g` is not near, the first factor `W (σ * g)` vanishes for all `σ` in `floorGroup l`.
    by_contra h_far
    refine h_ne (integral_eq_zero_of_ae ?_)
    filter_upwards [ae_descConv_mem ae_floorMeasure_mem] with σ hσ
    have h_zero : W (σ * g) = 0 := by
      by_contra hσg
      exact h_far ((hW.isNear_of_ne_zero hσg).of_floorGroup_mul hσ)
    simp [h_zero]

/-- For a place datum F with a gauge and a cut Bessel function W, the function (x, y) ↦ ⟨W(x), W(y)⟩
is a kernel in the sense of `New.Floors.PlaceData.IsPairingKernel` at floor j, with twisting element
1. -/
theorem Gauge.isPairingKernel_frameCorrelation_one {W : T.G → EuclideanSpace ℂ I} (Γ : Gauge F)
    (hk : F.IsCut W) (j : ℕ) : F.IsPairingKernel j (frameCorrelation W 1) 1 := by
  simpa [weylRatio] using Γ.isPairingKernel_frameCorrelation hk j 1 1

end New.Floors

end
