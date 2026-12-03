module

import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
public import Strip.Lib.DiscreteSeries.Bessel.Basic
public import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
import Strip.Lib.Adelic.Adeles.AdditiveCharacter
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.Haar.GramPolar
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.General.Analysis.GaussianIntegral
public import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
public import Twist.Lib.DiscreteSeries.Bessel.Basic
public import Twist.Lib.DiscreteSeries.Bruhat.FloorGroups
public import Twist.Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Twist.Lib.General.Measure.QuadricDisintegration

/-! # `Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors

open MeasureTheory Measure Matrix Real Fintype Set Complex ComplexConjugate RealPlace Sum
  FloorGroups GaussianFourier ComplexOrder Function

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- For the fixed index k₀ of κ (`𝔰.k₀`), the basis of V_ϱ = X₀ ⊕ ℂz made of the hyperbolic pair
(1+i)/2·(x_{k₀} ± z) and the orthonormal vectors x_i, i ≠ k₀. -/
def complexBasis (𝔰 : Shape) : HyperbolicBasis {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 :=
  { basisMatrix :=
      of fun i ↦
        (fun a ↦
          (1 + I) / 2 *
            (Pi.single 𝔰.k₀ 1 ⊕ᵥ ![1, -1] a) i) ⊕ᵥ (0 ⊕ᵥ (inclMatrix ℂ (inl ·.val) i ⊕ᵥ 0))
    gram_eq := by
      -- entry by entry, the products of the columns are those of a plane and an orthonormal family
      simp [← ext_iff, middleGram, map_ofNat, inclMatrix, Matrix.mul_apply, Pi.single_apply,
        Matrix.one_apply]
      grind [I_sq]
    card_eq := by
      simp
      grind [card_pos_iff.2 ⟨𝔰.k₀⟩]
    modulus_det := by simp [middleGram] }

/-- The boost in the plane of k₀ and z with parameter a, for 1 ≤ |a|. With s = √(|a|² - 1) it acts
on that plane by the matrix with rows (conj a, s) and (-s, -a), and it fixes the other basis
vectors. -/
def cellBoost (𝔰 : Shape) (a : ℂ) (ha : 1 ≤ ‖a‖) : 𝔰.G₁ :=
  let s : 𝔰.κ → ℂ := √(‖a‖ ^ 2 - 1) • Pi.single 𝔰.k₀ 1
  let boost : Matrix (𝔰.κ ⊕ Unit) (𝔰.κ ⊕ Unit) ℂ :=
    fromBlocks (diagonal (update 1 𝔰.k₀ (conj a))) (replicateCol Unit s) (-replicateRow Unit s)
      (of fun _ _ ↦ -a)
  U.of IsHermitianUnit.isUnit (fromBlocks 1 0 0 (fromBlocks boost 0 0 1)) <| by
    simp [boost, s, splitGram, middleGram, ← ext_iff, diagonal_apply, update_apply, apply_ite conj,
      ← ofReal_mul, RCLike.star_def, ha, fromBlocks_conjTranspose, fromBlocks_multiply,
      Matrix.one_apply, Matrix.mul_apply, Pi.single_apply, conj_mul']
    grind [conj_mul']

/-- The boost depends continuously on its parameter. -/
@[fun_prop]
lemma continuous_cellBoost (𝔰 : Shape) {X : Type*} [TopologicalSpace X] {a : X → ℂ}
    (ha : Continuous a) (ha_norm : ∀ x : X, 1 ≤ ‖a x‖) :
    Continuous fun x : X ↦ cellBoost 𝔰 (a x) (ha_norm x) := by
  refine continuous_U_iff_matrix.2 ?_
  simp only [cellBoost, U.of, IsUnit.unit_spec]
  fun_prop

/-- For a ≠ 0 the point a / min(1, |a|) lies outside the open unit disc. -/
lemma one_le_norm_div_min {a : ℂ} (ha : a ≠ 0) : 1 ≤ ‖a / (min 1 ‖a‖ : ℝ)‖ := by
  have h_pos : 0 < min 1 ‖a‖ := lt_min one_pos (norm_pos_iff.2 ha)
  simp [abs_of_pos h_pos, one_le_div h_pos]

/-- The chart of the big cell of floor l. On the top floor and for c ≠ 0 it is the boost at
c / min(1, |c|), which is c if 1 ≤ |c| and c / |c| otherwise. In all other cases it is
`floorWeyl l c`. -/
def cellChart (𝔰 : Shape) (l : ℕ) (c : ℂ) : 𝔰.G₁ :=
  if h : l = 𝔰.ϱ ∧ c ≠ 0 then cellBoost 𝔰 (c / (min 1 ‖c‖ : ℝ)) (one_le_norm_div_min h.2)
  else floorWeyl l c

/-- The density of floor l at c: |c|^{2(k−1)+4(ϱ−l)} for l < ϱ; otherwise
2π^k((|c|²−1)⁺)^{k−1}/(k−1)!; k = |κ|. For l ≥ ϱ and |c| ≤ 1 this is 0 if and only if k > 1. -/
def cellDensity (𝔰 : Shape) (l : ℕ) (c : ℂ) : ENNReal :=
  if l < 𝔰.ϱ then
    ‖c‖ₑ ^ (2 * (𝔰.k - 1) + 4 * (𝔰.ϱ - l))
  else
    ENNReal.ofReal (sphereDensity 𝔰.k (‖c‖ ^ 2 - 1)⁺)

variable {𝔰 : Shape}

/-- The measure on G₁ that is the image of the density `New.Floors.cellDensity` of floor l times dc
on ℂ under c ↦ w_l(c)⁻¹ (`New.Floors.cellChart`). -/
abbrev cellLaw (l : ℕ) : Measure 𝔰.G₁ :=
  (volume.withDensity (cellDensity 𝔰 l)).map fun c ↦ (cellChart 𝔰 l c)⁻¹

section CellBoost

variable {c : ℂ} (hc : 1 ≤ ‖c‖)

/-- On the top floor and for 1 ≤ |c|, the chart is the boost at c. -/
lemma cellChart_top_of_one_le :
    cellChart 𝔰 𝔰.ϱ c = cellBoost 𝔰 c hc := by
  simp [cellChart, norm_pos_iff.1 (one_pos.trans_le hc), min_eq_left hc]

/-- For 1 ≤ |c| the boost at c fixes the basis vectors of the floors below the top, that is, it
lies in `floorGroup ϱ`. -/
lemma cellBoost_mem_floorGroup : cellBoost 𝔰 c hc ∈ floorGroup 𝔰.ϱ := by
  simp +contextual [cellBoost, mem_floorGroup, Matrix.one_apply]

end CellBoost

/-- The chart of floor l takes its values in the group of floor l, which fixes the basis vectors
of the floors below l. -/
lemma cellChart_mem_floorGroup {l : ℕ} {c : ℂ} : cellChart 𝔰 l c ∈ floorGroup l := by
  unfold cellChart
  split_ifs with h
  · obtain ⟨rfl, hc⟩ := h
    exact cellBoost_mem_floorGroup (one_le_norm_div_min hc)
  · exact floorWeyl_mem_floorGroup

/-- The embedding of U(X₀) in G₁ takes its values in the group of the top floor, which fixes the
basis vectors of all floors below ϱ. -/
lemma embedH_mem_floorGroup (k : U 1) : embedH (𝔰 := 𝔰) k ∈ floorGroup 𝔰.ϱ := by
  simp [mem_floorGroup, val_toBesselH_apply_coe, Matrix.one_apply]

/-- The chart of floor l is a measurable function of its parameter. -/
@[fun_prop]
lemma measurable_cellChart {l : ℕ} : Measurable (cellChart 𝔰 l) := by
  refine measurable_unitary_of_coe ?_
  simp -iota only [cellChart, cellBoost, apply_dite, U.val_of_coe, dite_eq_ite]
  apply Measurable.ite <;> measurability

/-- The density of floor l is a measurable function on ℂ. -/
@[fun_prop]
lemma measurable_cellDensity {l : ℕ} : Measurable (cellDensity 𝔰 l) := by
  delta cellDensity
  measurability

/-- For `1 ≤ ‖c‖` the boost `w = cellChart 𝔰 ϱ c` has `h(z, w z) = c`: this is the entry at
(`top`, `top`) of the matrix `realFrameGram` of products of the frame with its translate by `w`,
`top` being the position of `z`. -/
lemma realFrameGram_cellChart {c : ℂ} (hc : 1 ≤ ‖c‖) :
    realFrameGram (cellChart 𝔰 𝔰.ϱ c) 𝔰.top 𝔰.top = c := by
  simp [cellChart_top_of_one_le hc, cellBoost, U.of, middleGram, splitGram, frameGram,
    Matrix.mul_apply]

/-! ### The top floor: Cartan decomposition and the hyperboloid -/

/-- Cartan decomposition of `U(V_ϱ)`, the isometry group of the form `middleGram 1` (diagonal: 1 on
X₀, indexed by κ, and −1 at z). Let `σ` fix the basis vectors of the floors below the top
(`σ ∈ floorGroup ϱ`) and let `c = h(z, σ z)`, the last diagonal entry of `realFrameGram σ`, have
`|c| > 1`. Then `σ = k w_ϱ(c) k'` for some `k`, `k'` in `U(X₀)`, embedded by `embedH` (identity off
X₀), where `w_ϱ(c)` is the boost `cellChart 𝔰 ϱ c`. -/
lemma cartan_decomposition {c : ℂ} {σ : (𝔰.middleGram (1 : ℂ)).G} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hZ : realFrameGram σ 𝔰.top 𝔰.top = c) (hc : 1 < ‖c‖) :
    ∃ k k' : U 1, σ = embedH k * cellChart 𝔰 𝔰.ϱ c * embedH k' := by
  -- The column of `σ` at `z` has `h(·,·) = -1` and entry `-c` at `z`, so its part `v` in `X₀` has
  -- `‖v‖² = ‖c‖² - 1`.
  let v (i : 𝔰.κ) : ℂ := σ.val.val (inr (inl (inl i))) 𝔰.z
  have h_entry : σ.val.val 𝔰.z 𝔰.z = -c := by
    simp [apply_eq_one_apply_of_mem_floorGroup hσ, ← hZ, middleGram, frameGram, splitGram,
      Matrix.mul_apply]
  have h_col : ∑ i : 𝔰.κ, (‖v i‖ : ℂ) ^ 2 = ‖c‖ ^ 2 - 1 := by
    simpa [v, h_entry, dotProduct, conj_mul', sub_eq_iff_eq_add, neg_add_eq_sub] using
      lastColumn_norm_of_mem_floorGroup hσ
  obtain ⟨u, hu⟩ : ∃ u : U 1, u.val.val *ᵥ (√(‖c‖ ^ 2 - 1) • Pi.single 𝔰.k₀ 1) = v :=
    exists_unitary_mulVec_eq _
      (by simp [← ofReal_mul, hc, h_col, dotProduct, Pi.single_apply, le_of_lt, conj_mul'])
  -- `embedH u * cellChart 𝔰 ϱ c` and `σ` take `z` to the same vector
  have h_eq : orbitPoint 𝔰.top (embedH u * cellChart 𝔰 𝔰.ϱ c)⁻¹ = orbitPoint 𝔰.top σ⁻¹ := by
    simpa [cellChart_top_of_one_le hc.le, cellBoost, h_entry,
      apply_eq_one_apply_of_mem_floorGroup hσ, orbitPoint, val_toBesselH_apply_coe,
        fromBlocks_multiply, funext_iff,
      Matrix.mul_apply, Pi.single_apply, mulVec_smul] using hu
  -- both lie in `floorGroup ϱ` and their quotient fixes `z`, so it comes from `U(X₀)`
  have h_mem := inv_mul_mem_of_orbitPoint_eq
    (mul_mem (embedH_mem_floorGroup u) cellChart_mem_floorGroup) hσ h_eq
  obtain ⟨k', hk' : (embedH u * cellChart 𝔰 𝔰.ϱ c)⁻¹ * σ = embedH k'⟩ :=
    exists_eq_toBesselH (partialUnitriangularGroup_inf_floorGroup_last.le h_mem) isUnit_one
  exact ⟨u, k', eq_mul_of_inv_mul_eq hk'⟩

/-- The point √(Γ + |c|²) h x + c z of X₀ ⊕ ℂz, in the coordinates `BesselIndex` of the whole space
(`definiteCols` puts X₀ into them), for a real level Γ and a pair (c, h), x being the basis vector
at k₀. For Γ + |c|² ≥ 0 it lies on the hyperboloid h(v, v) = Γ. -/
abbrev hyperboloidPoint (Γ : ℝ) (p : ℂ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : 𝔰.BesselIndex → ℂ :=
  update (𝔰.definiteCols *ᵥ (√(Γ + ‖p.1‖ ^ 2) * p.2.val.val · 𝔰.k₀)) 𝔰.z p.1

/-- The image of S((Γ + |c|²)⁺) dc dh under `hyperboloidPoint Γ`, where S is `sphereDensity k`,
S(r) = 2π^k r^(k−1)/(k−1)! with k = |κ|, and dh is the Haar probability measure of U(X₀). For k > 1
it is a measure on the hyperboloid h(v, v) = Γ of V_ϱ, written in polar coordinates. -/
abbrev hyperboloidMeasure (Γ : ℝ) : Measure (𝔰.BesselIndex → ℂ) :=
  map (hyperboloidPoint Γ)
    (volume.withDensity fun p : ℂ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦
      .ofReal (sphereDensity 𝔰.k (Γ + ‖p.1‖ ^ 2)⁺))

/-- An integral against `hyperboloidMeasure Γ` is the iterated integral over c and h of the
integrand at `hyperboloidPoint Γ (c, h)`, with the density S((Γ + |c|²)⁺). -/
lemma lintegral_hyperboloidMeasure (Γ : ℝ) {g : (𝔰.BesselIndex → ℂ) → ENNReal} (hg : Measurable g) :
    ∫⁻ v : 𝔰.BesselIndex → ℂ, g v ∂hyperboloidMeasure Γ =
      ∫⁻ c : ℂ, .ofReal (sphereDensity 𝔰.k (Γ + ‖c‖ ^ 2)⁺) *
        ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), g (hyperboloidPoint Γ (c, h)) := by
  simp (disch := fun_prop) only [lintegral_map, volume_eq_prod, lintegral_prod,
    lintegral_const_mul, lintegral_withDensity_eq_lintegral_mul, Pi.mul_apply]

/-- For Γ + |c|² ≥ 0 the point `hyperboloidPoint Γ (c, u)` has h(v, v) = Γ. -/
lemma star_dotProduct_hyperboloidPoint {Γ : ℝ} {c : ℂ} (hΓ : 0 ≤ Γ + ‖c‖ ^ 2)
    (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    star (hyperboloidPoint Γ (c, u)) ⬝ᵥ
      (𝔰.middleGram (1 : ℂ)).splitGram *ᵥ hyperboloidPoint Γ (c, u) = Γ := by
  -- the column of `u` at `k₀` has norm one
  have h_col : ∑ i, (‖u.val.val i 𝔰.k₀‖ : ℂ) ^ 2 = 1 := by
    simpa [Matrix.mul_apply,
      conj_mul'] using congr_fun₂ (mem_unitaryGroupOf_iff.1 u.property) 𝔰.k₀ 𝔰.k₀
  -- the part in X₀ has squared norm `Γ + ‖c‖²` and the entry at z contributes `-‖c‖²`
  suffices ((√(Γ + ‖c‖ ^ 2) ^ 2 : ℝ) : ℂ) + -(‖c‖ : ℂ) ^ 2 = Γ by
    simpa [apply_ite conj, -map_mul, ← Finset.sum_mul, ← Finset.mul_sum, h_col,
      abs_of_nonneg (sqrt_nonneg _), dotProduct, mulVec, splitGram, middleGram,
      Matrix.one_apply, Pi.single_apply, conj_mul', mul_pow, inclMatrix] using this
  simp [sq_sqrt hΓ]

section HyperboloidPolar

variable (hk : 1 < 𝔰.k)
include hk

/-- Polar coordinates on the slice of X₀ ⊕ ℂz with coordinate c at z, for |κ| > 1: with r the
squared norm of the part in X₀ and r = 2t + |c|², the integral over x ∈ X₀ of f(h(v, v), v) is,
where v is (x, c) in the indices `MiddleIndex` of X₀ ⊕ ℂz, put by `inclMatrix` into the coordinates
`BesselIndex` of the whole space, ∫ S((2t + |c|²)⁺) ∫ f(2t, `hyperboloidPoint (2t) (c, u)`) du dt, S
being `sphereDensity k`. -/
lemma lintegral_slice_eq_hyperboloid (c : ℂ)
    {f : ℂ × (𝔰.BesselIndex → ℂ) → ENNReal} (hf : Measurable f) :
    (∫⁻ x : 𝔰.κ → ℂ,
        let v : 𝔰.BesselIndex → ℂ :=
          inclMatrix ℂ (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ (x ⊕ᵥ fun _ : Unit ↦ c)
        f (star v ⬝ᵥ (𝔰.middleGram (1 : ℂ)).splitGram *ᵥ v, v)) =
      ∫⁻ t : ℝ, .ofReal (sphereDensity 𝔰.k (2 * t + ‖c‖ ^ 2)⁺) *
        ∫⁻ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          f ((2 * t : ℝ), hyperboloidPoint (2 * t) (c, u)) := by
  let F (r : ℝ) : ENNReal :=
    ∫⁻ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      f ((r - ‖c‖ ^ 2 : ℝ), hyperboloidPoint (r - ‖c‖ ^ 2) (c, u))
  have h_point {r : ℝ} (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      inclMatrix ℂ (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ
          ((u.val.val *ᵥ √r • Pi.single 𝔰.k₀ 1) ⊕ᵥ fun _ ↦ c) =
        hyperboloidPoint (r - ‖c‖ ^ 2) (c, u) := by
    simp [mul_comm, inclMatrix, funext_iff, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply]
  calc _ = ∫⁻ r in Ioi 0, .ofReal (sphereDensity 𝔰.k r / 2) * F r := by
        rw [lintegral_eq_polar 𝔰.k₀ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        simp [F, h_point, star_dotProduct_hyperboloidPoint, hr.le]
    _ = ∫⁻ t : ℝ, .ofReal (sphereDensity 𝔰.k (2 * t + ‖c‖ ^ 2)⁺) * F (2 * t + ‖c‖ ^ 2) :=
      lintegral_sphereDensity_affine hk _ F
    _ = _ := by simp [F]

/-- For k = |κ| > 1, let h be standard on X₀ = ℂ^κ with h(z, z) = −1. The measures
`hyperboloidMeasure (2 Im β)` on the level sets h(v, v) = 2 Im β, β skew, disintegrate the volume of
V_ϱ = X₀ ⊕ ℂz along h(v, v). The volume is extended by zero to the whole space, and integrating
f(δ⁻¹β, v) against them and then over β = ri (Lebesgue in r) gives the integral of f(h(v, v), v);
here δ = i/2, so δ⁻¹β = 2 Im β. -/
lemma isDisintegration_hyperboloidMeasure :
    complexPlace.IsDisintegration
      (volume.map (inclMatrix ℂ (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ ·))
      (𝔰.middleGram (1 : ℂ)).splitGram
      fun β : skewAdjoint ℂ ↦ hyperboloidMeasure (2 * im (β : ℂ)) := by
  refine ⟨fun {g} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) ↦ ?_, fun f hf ↦ ?_⟩
  · -- the integrands vanish off one compact set of `(c, h)`, as `c` is the coordinate at `z`
    simp (disch := fun_prop) only [lintegral_map,
      lintegral_withDensity_eq_lintegral_mul, Pi.mul_apply]
    have h_compact : IsCompact
        (((· 𝔰.z) '' tsupport g) ×ˢ (univ : Set (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)))) :=
      (hg_supp.image_of_continuous (· 𝔰.z)).prod isCompact_univ
    -- the first coordinate of a point where the integrand is nonzero is the value at `z`
    exact continuous_lintegral_and_lt_top h_compact (by fun_prop) fun _ _ h_ne ↦
      ⟨⟨_, subset_closure (right_ne_zero_of_mul h_ne), by simp⟩, trivial⟩
  -- split off the coordinate `c` at `z`
  have h_split (g : (𝔰.MiddleIndex → ℂ) → ENNReal) (hg : Measurable g) :
      ∫⁻ a, g a = ∫⁻ c : ℂ, ∫⁻ x : 𝔰.κ → ℂ, g (x ⊕ᵥ fun _ ↦ c) := by
    rw [← (measurePreserving_sumElim (A := ℂ) (ι := 𝔰.κ) (κ := Unit)).lintegral_comp hg,
      volume_eq_prod, lintegral_prod_symm _ (by fun_prop),
      ← (volume_preserving_funUnique Unit ℂ).symm.lintegral_comp (by fun_prop)]
    rfl
  simp (disch := fun_prop) only [lintegral_hyperboloidMeasure]
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_lintegral_swap (by fun_prop),
    h_split _ (by fun_prop)]
  refine lintegral_congr fun c ↦ ?_
  -- the skew elements are `t * I`, and `δ⁻¹ (t * I) = 2 t`
  rw [lintegral_slice_eq_hyperboloid hk c hf, complexPlace_skewMeasure,
    lintegral_map (by fun_prop) (by fun_prop)]
  simp [mul_comm, mul_left_comm, ← mul_assoc I, I_mul_I]

/-- Polar coordinates on the hyperboloid h(v, v) = −1 of V_ϱ = X₀ ⊕ ℂz, where X₀ has an orthonormal
basis indexed by κ and h(z, z) = −1, assuming `1 < 𝔰.k` (i.e. |κ| > 1). Let c have the law
`cellDensity`(c) dc, let w_ϱ(c) be the boost `cellChart 𝔰 ϱ c`, and let h ∈ U(X₀), embedded in G₁ by
`embedH`, have the Haar probability law. Then the map σ ↦ σ⁻¹z (`orbitPoint` at the top position)
carries the law of w_ϱ(c)⁻¹h to `floorQuadricMeasure`, the image of `quadricMeasure` of that
hyperboloid under the basis `complexBasis 𝔰`. -/
lemma map_orbitPoint_cellLaw_top :
    (cellLaw 𝔰.ϱ ∗ₘ volume.map embedH).map (orbitPoint 𝔰.top) =
    (complexBasis 𝔰).floorQuadricMeasure 𝔰.top := by
  -- By uniqueness of disintegrations the right side is `hyperboloidMeasure (-1)`; the left side
  -- becomes this measure on substituting `-c` for `c` and `h⁻¹` for `h`.
  have h_quadric : (complexBasis 𝔰).floorQuadricMeasure 𝔰.top = hyperboloidMeasure (-1) := by
    rw [((complexBasis 𝔰).isDisintegration_floorVolume 𝔰.top
      map_inclMatrix_middle_eq_floorVolume).unique (isDisintegration_hyperboloidMeasure hk)]
    simp [splitGram, middleGram]
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [h_quadric, lintegral_hyperboloidMeasure _ hf]
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_mconv (by fun_prop),
    cellLaw, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp (disch := fun_prop) only [lintegral_map, Pi.mul_apply]
  change ∫⁻ c : ℂ, cellDensity 𝔰 𝔰.ϱ c *
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (orbitPoint 𝔰.top ((cellChart 𝔰 𝔰.ϱ c)⁻¹ * embedH h)) =
    ∫⁻ c : ℂ, .ofReal (sphereDensity 𝔰.k (-1 + ‖c‖ ^ 2)⁺) *
      ∫⁻ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (hyperboloidPoint (-1) (c, h))
  rw [← lintegral_neg_eq_self]
  refine lintegral_congr fun c ↦ ?_
  rw [← lintegral_inv_eq_self]
  by_cases hc : 1 < ‖c‖
  · have hc_neg : 1 ≤ ‖-c‖ := by simpa using hc.le
    -- `h` times the boost at `-c` takes `z` to `√(‖c‖² - 1) h x + c z`
    have h_point (h : U 1) : orbitPoint 𝔰.top ((cellBoost 𝔰 (-c) hc_neg)⁻¹ * embedH h⁻¹) =
        hyperboloidPoint (-1) (c, h) := by
      simp [cellBoost, hyperboloidPoint, mul_comm, orbitPoint,
        val_toBesselH_apply_coe, inclMatrix, neg_add_eq_sub, funext_iff, mulVec, dotProduct,
        Matrix.mul_apply, Pi.single_apply, Matrix.one_apply]
    simp only [cellChart_top_of_one_le hc_neg, h_point]
    simp [cellDensity, neg_add_eq_sub]
  · -- for `‖c‖ ≤ 1` both densities vanish, as `k > 1`
    have h_pos : (‖c‖ ^ 2 - 1)⁺ = 0 :=
      posPart_eq_zero.2 (sub_nonpos.2 (pow_le_one₀ (norm_nonneg c) (not_lt.1 hc)))
    simp [cellDensity, neg_add_eq_sub, h_pos, show 𝔰.k - 1 ≠ 0 by omega]

end HyperboloidPolar

instance instIsProbabilityMeasureSubtypeGeneralLinearGroupBesselIndexComplexMemSubgroupGMiddleGramOfNatMapκUMatrixEmbedHVolume : IsProbabilityMeasure (volume.map (embedH (𝔰 := 𝔰))) :=
  (isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

end New.Floors

end
