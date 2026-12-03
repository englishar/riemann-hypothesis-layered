module

import Mathlib.Algebra.Order.Star.Int
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Strip.New.Spanning.Frames.Densities
public import Strip.New.Spanning.Frames.QuadricVolumes
import Strip.New.Spanning.Frames.OneFrame
import Strip.New.Spanning.Frames.QuadricPlancherel
import Strip.New.Spanning.Frames.TwoGauges

/-!
# Two frames: separation and the gains at one position

A weight made of depths separates the two frames. At a fixed position the form then gains from a
frequency, from two different heads, or from a deep vector. Throughout, θ_l is `F.floorMeasure l`,
and w_p is the Weyl element `weylElem j p` of a head `p` of length `j`.

Notions from other files:
* `PlaceData.IsNear`: `g` is near at `j` if `partialUnitriangularGroup j` moves it into the box
  `F.boxSet`.
* `PlaceData.partialCorrelation`, `PlaceData.pivotL1Norm`: the correlation of a kernel from floor
  `j` on, and the integral over floor `j` (the pivot) of the modulus of the correlation from floor
  `j + 1` on.
* `PlaceData.depthWeight`, `PlaceData.weightedSquareSum`: the product of the powers depth^(-s) over
  the first `j` vectors, and the sum over the floors from `j` on of the weighted squared
  correlations.
* `Gauge.weightedSquareProduct`: the product of the second moments `F.weightedSquareIntegral` of the
  two correlations, times a constant that depends on the gauge and on the head `p`.

## Main definitions and results

* `New.Floors.Gauge.sq_lintegral_le_mul_lintegral`,
  `New.Floors.Gauge.sq_lintegral_mul_comp_weylElem_inv_le_of_section`: separating the frames, also
  with a pivot on a section.
* `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_char`: the gain from a frequency.
* `New.Floors.Gauge.partialCorrelation_mul_eq_integral_sectionPoint`,
  `New.Floors.Gauge.formIntegrandL1Norm_sq_le_of_heads`: the phase of the lifts and the gain from
  two heads.
* `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus`: the cut at the first deep
  vector.
* `New.Floors.Gauge.pivotL1Norm_sq_le_of_deep`,
  `New.Floors.Gauge.formMajorant_sq_le_of_hasDeepVector`,
  `New.Floors.Gauge.formMajorant_zero_sq_le_of_hasDeepVector`: the gains from a deep vector.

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
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
  {F : PlaceData ι T m} (p q : ℕ → Aˣ) {ξ : Aˣ} {I : Type} [Fintype I]
  (W : T.G → EuclideanSpace ℂ I) (x : T.G) (Γ : Gauge F)

variable {j p q W x}

/-- **Separating the frames.** Let `p` be a head of length j ≤ ϱ with Weyl element
w_p = `weylElem j p`, let `x` be a position and `F.groupMeasure` a Haar measure. Let `B`, `B'` be
measurable, left invariant under `partialUnitriangularGroup j` and zero off the points near at `j`.
Suppose `f(g)² ≤ K · B(g) / wgt(g) · B'(w_p⁻¹ g) / wgt(w_p⁻¹ g)` where `f(g) ≠ 0`, for the weight
`wgt = F.depthWeight j · x`. Then the square of the integral of `f` against
`F.partialGroupMeasure 0 j` is at most `K · D² · ∫ B · ∫ B'`, with `B`, `B'` integrated against the
convolution of the measures of the floors below `j`. Here `D` is the product of the
`F.floorModulus a (p a)⁻¹` over a < j, times `Γ.floorsConst`. -/
theorem Gauge.sq_lintegral_le_mul_lintegral (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p)
    (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure] {f B B' : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hB : (partialUnitriangularGroup j).FixesLeft B ∧ ∀ g : T.G, ¬F.IsNear j g → B g = 0)
    (hB' : (partialUnitriangularGroup j).FixesLeft B' ∧ ∀ g : T.G, ¬F.IsNear j g → B' g = 0)
    (hB_meas : Measurable B) (hB'_meas : Measurable B')
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * (B g / F.depthWeight j g x) *
      (B' ((weylElem j p)⁻¹ * g) / F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤
      K * ((∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst) ^ 2 *
        (∫⁻ g : T.G, B g ∂descConv F.floorMeasure 0 j) *
        ∫⁻ g : T.G, B' g ∂descConv F.floorMeasure 0 j := by
  -- Cauchy–Schwarz with the weights crossed: `B` at `g` is paired with the inverse weight at
  -- `w_p⁻¹ g`, and conversely. Then integrate each inverse weight over the unipotent group.
  let D : ℝ≥0∞ := (∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst
  have h_weight {Φ : T.G → ℝ≥0∞} (hΦ : ∀ g : T.G, ¬F.IsNear j g → Φ g = 0) (g : T.G) :
      Φ g / F.depthWeight j g x = Φ g * F.invDepthWeight j x g := by
    by_cases h_near : F.IsNear j g
    · simp [invDepthWeight, h_near, div_eq_mul_inv]
    · simp [hΦ g h_near]
  have h_cross (g : T.G) : f g ^ 2 ≤ B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g *
      (K * (B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g))) := by
    by_cases h_zero : f g = 0
    · simp [h_zero]
    refine (hf g h_zero).trans_eq ?_
    rw [h_weight hB.2, h_weight hB'.2]
    ring
  -- In the first integral put `w_p g` for `g`.
  have h_first : ∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j
    ≤
      D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j := by
    let Φ (g : T.G) : ℝ≥0∞ := B' g * F.invDepthWeight j x (weylElem j p * g)
    have hΦ_inv : (floorGroup j).FixesLeft Φ := by
      simp +contextual [Φ, weylElem_mul_left_comm, hB'.1]
    calc ∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j
        = ∫⁻ g, Φ ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j := by simp [Φ]
      _ = ∫⁻ g, Φ g ∂F.partialGroupMeasure 0 j :=
          lintegral_partialGroupMeasure_weylElem_inv_mul p (by fun_prop) hΦ_inv
      _ ≤ D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j := by
          rw [partialGroupMeasure_zero_eq]
          exact Γ.lintegral_mul_invDepthWeight_le hj hp hx .refl hB' hB'_meas
  -- In the second, `w_p⁻¹` is the Weyl element of the head `star p`.
  have h_second : ∫⁻ g, B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g) ∂F.partialGroupMeasure 0 j
    ≤
      D * ∫⁻ g, B g ∂descConv F.floorMeasure 0 j := by
    grw [← weylElem_star, partialGroupMeasure_zero_eq,
      Γ.lintegral_mul_invDepthWeight_le hj hp.star_head hx .refl hB hB_meas]
    simp [D, floorModulus]
  calc (∫⁻ g, f g ∂F.partialGroupMeasure 0 j) ^ 2
      ≤ (∫⁻ g, B' ((weylElem j p)⁻¹ * g) * F.invDepthWeight j x g ∂F.partialGroupMeasure 0 j) *
          ∫⁻ g, K * (B g * F.invDepthWeight j x ((weylElem j p)⁻¹ * g)) ∂F.partialGroupMeasure 0
            j :=
        sq_lintegral_le (by fun_prop) (by fun_prop) h_cross
    _ ≤ (D * ∫⁻ g, B' g ∂descConv F.floorMeasure 0 j) *
          (K * (D * ∫⁻ g, B g ∂descConv F.floorMeasure 0 j)) := by
        grw [lintegral_const_mul _ (by fun_prop), h_first, h_second]
    _ = _ := by ring

/-- The separation of the frames for the weighted squares of the two correlations ⟨W g, W y⟩ and ⟨W
g, W (w_q⁻¹ w_p y)⟩. Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `x` a position
and `F.groupMeasure` a Haar measure. Suppose that, where `f(g) ≠ 0`, the square f(g)² is at most
`K * Γ.floorsConst` times the two sums of weighted squares, at g and at w_p⁻¹ g, each divided by its
weight. Then the square of the integral of `f` against `F.partialGroupMeasure 0 j` is at most `K`
times `Γ.weightedSquareProduct j p q W x`, the product of the second moments
`F.weightedSquareIntegral` of the two correlations and of a constant that depends on `Γ` and `p`. -/
theorem Gauge.sq_lintegral_le_weightedSquareProduct (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ)
    (hp : Γ.IsHead j p) (hx : x ∈ F.positions) [F.groupMeasure.IsHaarMeasure]
    {f : T.G → ℝ≥0∞} {K : ℝ≥0∞}
    (hf : ∀ g : T.G, f g ≠ 0 → f g ^ 2 ≤ K * Γ.floorsConst *
      (F.weightedSquareSum (frameCorrelation W 1) x j g / F.depthWeight j g x) *
      (F.weightedSquareSum (frameCorrelation W (weylRatio j p q)) x j ((weylElem j p)⁻¹ * g) /
        F.depthWeight j ((weylElem j p)⁻¹ * g) x)) :
    (∫⁻ g : T.G, f g ∂F.partialGroupMeasure 0 j) ^ 2 ≤ K * Γ.weightedSquareProduct j p q W x := by
  let k₁ : T.G → T.G → ℂ := frameCorrelation W 1
  let k₂ : T.G → T.G → ℂ := frameCorrelation W (weylRatio j p q)
  have ker₁ : F.IsPairingKernel j k₁ 1 := Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j k₂ (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  have h_norm : F.weightedSquareIntegral j k₁ x ≤ F.weightedSquareIntegral 0 k₁ x :=
    ker₁.weightedSquareIntegral_le_weightedSquareIntegral_zero hj.step
  calc (∫⁻ g, f g ∂F.partialGroupMeasure 0 j) ^ 2
      ≤ K * Γ.floorsConst * ((∏ a ∈ range j, F.floorModulus a (p a)⁻¹) * Γ.floorsConst) ^ 2 *
          F.weightedSquareIntegral j k₁ x * F.weightedSquareIntegral j k₂ x :=
        Γ.sq_lintegral_le_mul_lintegral hj hp hx (ker₁.fixesLeft_weightedSquareSum_and_eq_zero x)
          (ker₂.fixesLeft_weightedSquareSum_and_eq_zero x) (by fun_prop) (by fun_prop) hf
    _ ≤ K * Γ.weightedSquareProduct j p q W x := by
        grw [h_norm, weightedSquareProduct]
        exact le_of_eq (by ring)

/-- The modulus of the correlation of the kernel `k` above floor `a` at the points `y`, `y x`, cut
to the `y` at which the vector of floor `a` has depth at least `D`. -/
def PlaceData.deepModulus (F : PlaceData ι T m) (x : T.G) (D : ℝ≥0∞) (k : T.G → T.G → ℂ)
    (a : Fin 𝔰.ϱ) :
    T.G → ℝ≥0∞ :=
  {y : T.G | D ≤ F.depth a y x}.indicator fun y : T.G ↦ ‖F.partialCorrelation (a + 1) k y (y * x)‖ₑ

/-- For a pairing kernel `k`, the cut modulus `F.deepModulus x D k a` is measurable. -/
@[fun_prop]
lemma PlaceData.IsPairingKernel.measurable_deepModulus {k : T.G → T.G → ℂ} {d : T.G}
    (hK : F.IsPairingKernel j k d) (D : ℝ≥0∞) (a : Fin 𝔰.ϱ) :
    Measurable (F.deepModulus x D k a) := by
  have h_deep : MeasurableSet {y : T.G | D ≤ F.depth a y x} :=
    measurableSet_le measurable_const (by fun_prop)
  exact Measurable.indicator (by fun_prop) h_deep

/-- **The cut at the first deep vector.** Let `k` be a pairing kernel (`F.IsPairingKernel`), and
suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some vector from floor `l` on has
depth at least `D` at `σ g`. Then `F.pivotL1Norm l k g (g * x)`, the integral over floor `l` of the
modulus of the correlation from floor `l + 1` on, is at most a sum of pieces, one for each floor `a`
with `l ≤ a < ϱ`: the integral of `F.deepModulus x D k a` over the floors from `l` to `a`. -/
theorem PlaceData.IsPairingKernel.pivotL1Norm_le_sum_deepModulus {k : T.G → T.G → ℂ} {d g : T.G}
    {D : ℝ≥0∞} {l : ℕ} (hK : F.IsPairingKernel j k d)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ D ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val,
      ∫⁻ σ : T.G, F.deepModulus x D k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) := by
  -- Downward induction on `l`: a frame is deep on floor `l`, or its first deep vector comes later.
  induction h_gap : 𝔰.ϱ - l generalizing l g with
  | zero =>
    -- No floor `a` has `l ≤ a`, so the kernel vanishes along the orbit.
    have h_vanish : ¬∃ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 := by
      rintro ⟨σ, hσ, h_ne⟩
      obtain ⟨a, hla, -⟩ : ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ D ≤ F.depth a (σ * g) x := h_deep σ hσ h_ne
      lia
    have h_zero : F.pivotL1Norm l k g (g * x) = 0 := by
      by_contra h_ne
      exact h_vanish (exists_ne_zero_of_pivotL1Norm_ne_zero h_ne)
    simp [h_zero]
  | succ i ih =>
    lift l to Fin 𝔰.ϱ using (by lia)
    -- Each piece is an integral over floor `l` of an integral over the floors from `l + 1` to `a`.
    have h_piece (a : Fin 𝔰.ϱ) :
        ∫⁻ σ, F.deepModulus x D k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) =
          ∫⁻ σ, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
            ∂descConv F.floorMeasure (l + 1) (a - l) ∂F.floorMeasure l := by
      have h_meas : Measurable fun σ : T.G ↦ F.deepModulus x D k a (σ * g) := by fun_prop
      simp only [descConv, lintegral_mconv_symm h_meas, mul_assoc]
    rw [Finset.sum_congr rfl fun a _ ↦ h_piece a, ← lintegral_finsetSum _ (by fun_prop)]
    rw [pivotL1Norm]
    refine lintegral_mono_ae (ae_floorMeasure_mem.mono fun σ hσ ↦ ?_)
    by_cases h_first : D ≤ F.depth l (σ * g) x
    · -- The integrand is the term `a = l` of the sum.
      refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ ↦ zero_le) (a := l) (by simp))
      simp [descConv, deepModulus, h_first, mul_assoc]
    · -- The depth on floor `l` is the same at all `τ * (σ * g)`, so a later vector is deep.
      have h_later : ∀ τ ∈ floorGroup (l + 1), k (τ * (σ * g)) (τ * (σ * g * x)) ≠ 0 →
          ∃ a : Fin 𝔰.ϱ, l.val + 1 ≤ a ∧ D ≤ F.depth a (τ * (σ * g)) x := by
        intro τ hτ h_ne
        have h_mem : τ * σ ∈ floorGroup l.val := mul_mem (floorGroup_anti l.val.le_succ hτ) hσ
        have h_same : F.depth l (τ * (σ * g)) x = F.depth l (σ * g) x :=
          depth_mul_left (mem_partialUnitriangularGroup_of_mem_floorGroup hτ)
        obtain ⟨a, hla, h_depth⟩ : ∃ a : Fin 𝔰.ϱ, l.val ≤ a ∧ D ≤ F.depth a (τ * (σ * g)) x := by
          simpa only [mul_assoc] using h_deep (τ * σ) h_mem (by simpa only [mul_assoc] using h_ne)
        refine ⟨a, Nat.lt_of_le_of_ne hla fun h_eq ↦ h_first ?_, h_depth⟩
        rwa [← Fin.ext h_eq, h_same] at h_depth
      have h_len (a : Fin 𝔰.ϱ) (ha : l.val + 1 ≤ a) : a.val - (l + 1) + 1 = a - l := by lia
      calc ‖F.partialCorrelation (l + 1) k (σ * g) (σ * (g * x))‖ₑ
          ≤ F.pivotL1Norm (l + 1) k (σ * g) (σ * g * x) := by
            grw [hK.enorm_partialCorrelation_le, mul_assoc]
        _ ≤ ∑ a : Fin 𝔰.ϱ with l.val + 1 ≤ a.val, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
              ∂descConv F.floorMeasure (l + 1) (a - l) :=
            (ih h_later (by lia)).trans_eq
              (Finset.sum_congr rfl fun a ha ↦ by rw [h_len a (mem_filter.1 ha).2])
        _ ≤ ∑ a : Fin 𝔰.ϱ with l.val ≤ a.val, ∫⁻ τ, F.deepModulus x D k a (τ * (σ * g))
              ∂descConv F.floorMeasure (l + 1) (a - l) :=
            sum_le_sum_of_subset (monotone_filter_right _ fun a _ ↦ Nat.le_of_succ_le)

/-- One piece of the cut. Let `Γ` be a gauge with constant Λ = `Γ.loss`, `k` a pairing kernel for
`j` and `d`, `x` a position, `l ≤ a` and `g` a point. The piece is the integral of
`F.deepModulus x ε⁻¹ k a (σ g)` in σ over the floors from `l` to `a`. Its square is at most ε^s
Λ^(10⁴ n ϱ) times the sum `F.weightedSquareSum k x l g` of the weighted squares from floor `l` on,
divided by the weight of length `l` at `g`. Here n = `𝔰.n`, and s = `F.volumeExponent` is the power
of the inverse depths in the weight `F.depthWeight`. -/
lemma Gauge.lintegral_deepModulus_sq_le {x : T.G} (Γ : Gauge F) {k : T.G → T.G → ℂ} {d : T.G}
    {l : ℕ} {a : Fin 𝔰.ϱ} (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions) (hla : l ≤ a)
    (ε : ℝ≥0∞) (g : T.G) :
    (∫⁻ σ : T.G, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1)) ^ 2 ≤
      ε ^ F.volumeExponent * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ *
        (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
  -- Cauchy–Schwarz against the inverse weight of length `a + 1`, whose integral is bounded by a
  -- power of Λ times `(F.depthWeight l g x)⁻¹`. The gain ε^s comes from `1 ≤ ε * F.depth a y x`,
  -- which holds where the deep modulus is not zero.
  have h_point (y : T.G) : F.deepModulus x ε⁻¹ k a y ^ 2 ≤
      ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x y * F.weightedSquare a k x y := by
    by_cases h_zero : F.deepModulus x ε⁻¹ k a y = 0
    · simp [h_zero]
    obtain ⟨h_depth, h_ne⟩ : ε⁻¹ ≤ F.depth a y x ∧ F.partialCorrelation (a + 1) k y (y * x) ≠
      0 := by
      simpa [deepModulus] using h_zero
    have h_inv : F.invDepthWeight (a + 1) x y = (F.depthWeight (a + 1) y x)⁻¹ := by
      simp [invDepthWeight, hK.isNear_of_partialCorrelation_ne_zero h_ne]
    have h_gain : 1 ≤ ε * F.depth a y x := by
      rwa [ENNReal.inv_le_iff_le_mul (by simp [depth_ne_top]) (by simp [depth_ne_zero])] at h_depth
    calc F.deepModulus x ε⁻¹ k a y ^ 2
        ≤ (ε * F.depth a y x) ^ F.volumeExponent * ‖F.partialCorrelation (a + 1) k y (y * x)‖ₑ ^
          2 := by
          grw [← h_gain]
          simp [deepModulus, h_depth]
      _ = ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x y * F.weightedSquare a k x y := by
          rw [h_inv, mul_pow, ← depthWeight_div_succ, div_eq_mul_inv]
          ring
  -- Write `a = l + i`, so that the integrals run over `i + 1` floors.
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a.val = l + i := Nat.exists_eq_add_of_le hla
  have h_len : a.val - l = i := by lia
  have h_weight : ∫⁻ σ, F.invDepthWeight (a + 1) x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ * (F.depthWeight l g x)⁻¹ := by
    have h_pow : (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ (i + 1) ≤ (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ :=
      pow_le_pow_right₀ (one_le_pow₀ Γ.one_le_loss) (by lia)
    have h_inv : F.invDepthWeight l x g ≤ (F.depthWeight l g x)⁻¹ := Set.indicator_le_self _ _ g
    grw [hi, add_assoc, Γ.lintegral_invDepthWeight_descConv_le hx (by lia), h_pow, h_inv]
  have h_square : ∫⁻ σ, F.weightedSquare a k x (σ * g) ∂descConv F.floorMeasure l (i + 1) ≤
      F.weightedSquareSum k x l g := by
    grw [hi, hK.lintegral_weightedSquare_le_weightedSquareSum (by lia)]
  calc (∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1)) ^ 2
      ≤ (∫⁻ σ, ε ^ F.volumeExponent * F.invDepthWeight (a + 1) x (σ * g)
            ∂descConv F.floorMeasure l (i + 1)) *
          ∫⁻ σ, F.weightedSquare a k x (σ * g) ∂descConv F.floorMeasure l (i + 1) := by
        rw [h_len]
        exact sq_lintegral_le (by fun_prop) (by fun_prop) fun σ ↦ h_point (σ * g)
    _ ≤ ε ^ F.volumeExponent * ((Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ * (F.depthWeight l g x)⁻¹) *
          F.weightedSquareSum k x l g := by
        grw [lintegral_const_mul _ (by fun_prop), h_weight, h_square]
    _ = _ := by
        rw [div_eq_mul_inv]
        ring

/-- **Gain from a deep vector.** Let `x` be a position and `k` a pairing kernel
(`F.IsPairingKernel`), and suppose that for each `σ` in `floorGroup l` with k(σ g, σ g x) ≠ 0 some
vector from floor `l` on has depth at least `ε⁻¹` at `σ g`. Then the square of `F.pivotL1Norm`, the
integral over floor `l` of the modulus of the correlation from floor `l + 1` on, is at most
`ε ^ F.volumeExponent` times `Γ.floorsConst` times the sum of the weighted squared correlations from
floor `l` on, divided by the weight `F.depthWeight` of length `l`. -/
theorem Gauge.pivotL1Norm_sq_le_of_deep {k : T.G → T.G → ℂ} {d g : T.G} {ε : ℝ≥0∞} {l : ℕ}
    (hK : F.IsPairingKernel j k d) (hx : x ∈ F.positions)
    (h_deep : ∀ σ ∈ floorGroup l, k (σ * g) (σ * (g * x)) ≠ 0 →
      ∃ a : Fin 𝔰.ϱ, l ≤ a ∧ ε⁻¹ ≤ F.depth a (σ * g) x) :
    F.pivotL1Norm l k g (g * x) ^ 2 ≤ ε ^ F.volumeExponent * Γ.floorsConst *
      (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
  -- Cut into at most `𝔰.ϱ` pieces, each at most the square root of `B`.
  let B : ℝ≥0∞ := ε ^ F.volumeExponent * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ *
    (F.weightedSquareSum k x l g / F.depthWeight l g x)
  have h_piece (a : Fin 𝔰.ϱ) (hla : l ≤ a) :
      ∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) ≤
        B ^ (2 : ℝ)⁻¹ :=
    (le_rpow_inv_iff two_pos).2 (mod_cast Γ.lintegral_deepModulus_sq_le hK hx hla ε g)
  have h_sum : F.pivotL1Norm l k g (g * x) ≤ 𝔰.ϱ * B ^ (2 : ℝ)⁻¹ := by
    calc F.pivotL1Norm l k g (g * x)
        ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val,
            ∫⁻ σ, F.deepModulus x ε⁻¹ k a (σ * g) ∂descConv F.floorMeasure l (a - l + 1) :=
          hK.pivotL1Norm_le_sum_deepModulus h_deep
      _ ≤ ∑ a : Fin 𝔰.ϱ with l ≤ a.val, B ^ (2 : ℝ)⁻¹ :=
          sum_le_sum fun a ha ↦ h_piece a (mem_filter.1 ha).2
      _ ≤ 𝔰.ϱ * B ^ (2 : ℝ)⁻¹ := by grw [sum_const, nsmul_eq_mul, card_finset_fin_le]
  have h_count : (𝔰.ϱ : ℝ≥0∞) ≤ Γ.loss ^ 𝔰.ϱ := by
    grw [← Γ.two_le_loss]
    exact_mod_cast 𝔰.ϱ.lt_two_pow_self.le
  have h_const : (Γ.loss ^ 𝔰.ϱ) ^ 2 * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ ≤ Γ.floorsConst := by
    have h_exp : 𝔰.ϱ * 2 + 10 ^ 4 * 𝔰.n * 𝔰.ϱ ≤ 10 ^ 6 * 𝔰.n ^ 3 := by lia
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ Γ.one_le_loss h_exp
  calc F.pivotL1Norm l k g (g * x) ^ 2
      ≤ (Γ.loss ^ 𝔰.ϱ) ^ 2 * (B ^ (2 : ℝ)⁻¹) ^ 2 := by grw [h_sum, h_count, mul_pow]
    _ = (Γ.loss ^ 𝔰.ϱ) ^ 2 * B := by
        have h_sq : (B ^ (2 : ℝ)⁻¹) ^ 2 = B := rpow_inv_natCast_pow two_ne_zero B
        rw [h_sq]
    _ = ε ^ F.volumeExponent * ((Γ.loss ^ 𝔰.ϱ) ^ 2 * (Γ.loss ^ (10 ^ 4 * 𝔰.n)) ^ 𝔰.ϱ) *
          (F.weightedSquareSum k x l g / F.depthWeight l g x) := by
        simp only [B]
        ring
    _ ≤ _ := by grw [h_const]

section FormMajorant

variable (hk : F.IsCut W) (hj : j ≤ 𝔰.ϱ) (hp : Γ.IsHead j p) (hx : x ∈ F.positions)
  [F.groupMeasure.IsHaarMeasure]
include hk hj hp hx

/-- One position, no gain. Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` any
sequence of units, `x` a position and `F.groupMeasure` a Haar measure. Let `V` bound the mass of
floor `j`: for every g, the τ with τ g near at j + 1 have `F.floorMeasure j`-measure at most `V`.
Then Cauchy–Schwarz on floor `j` for each of the two factors `F.pivotL1Norm` gives `F.formMajorant
j p q W x ^ 2 ≤ V ^ 2 * Γ.weightedSquareProduct j p q W x`. -/
theorem Gauge.formMajorant_sq_le_of_floorMassLe {V : ℝ≥0∞} (h_vol : F.FloorMassLe j V 1) :
    F.formMajorant j p q W x ^ 2 ≤ V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  -- Each pivot costs a factor `V`; the constant `Γ.floorsConst ≥ 1` is not needed.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun y _ ↦ ?_
  have h_const : (1 : ℝ≥0∞) ≤ Γ.floorsConst := one_le_pow₀ Γ.one_le_loss
  grw [mul_pow,
    (Γ.isPairingKernel_frameCorrelation_one hk j).pivotL1Norm_sq_le_of_floorMassLe_one h_vol,
    (Γ.isPairingKernel_frameCorrelation hk j p q).pivotL1Norm_sq_le_of_floorMassLe_one h_vol,
    lintegral_partialCorrelation_sq_le hj, lintegral_partialCorrelation_sq_le hj, ← h_const]
  exact le_of_eq (by ring)

/-- Let `W` be a cut Bessel function, `p` a head of length j ≤ ϱ, `q` a second sequence of units,
`x` a position and `F.groupMeasure` a Haar measure. Let `V ≥ 1` bound the mass of floor `j`: for
every g, the τ with τ g near at j + 1 have `F.floorMeasure j`-measure at most `V`. Suppose that
every active point g has a floor a ≥ j with `σ⁻¹ ≤ F.depth a g x`. Then the square of the majorant
`F.formMajorant j p q W x` of the form at `x` is at most `σ ^ F.volumeExponent * V ^ 2` times
`Γ.weightedSquareProduct`, the product of the second moments of the two correlations with its
constants. -/
theorem Gauge.formMajorant_sq_le_of_hasDeepVector {σ V : ℝ≥0∞} (h_vol : F.FloorMassLe j V 1)
    (hV : 1 ≤ V) (h_deep : F.HasDeepVector j p q W x σ⁻¹) :
    F.formMajorant j p q W x ^ 2 ≤
      σ ^ F.volumeExponent * V ^ 2 * Γ.weightedSquareProduct j p q W x := by
  -- The second pivot is bounded by the mass `V`, the first by the lemma on a deep vector.
  refine Γ.sq_lintegral_le_weightedSquareProduct hk hj hp hx fun y h_ne ↦ ?_
  have ker₁ : F.IsPairingKernel j (frameCorrelation W 1) 1 :=
    Γ.isPairingKernel_frameCorrelation_one hk j
  have ker₂ : F.IsPairingKernel j (frameCorrelation W (weylRatio j p q)) (weylRatio j p q) :=
    Γ.isPairingKernel_frameCorrelation hk j p q
  grw [mul_pow, ker₂.pivotL1Norm_sq_le_of_floorMassLe_one h_vol,
    lintegral_partialCorrelation_sq_le hj]
  have h_deep_orbit (ρ : T.G) (hρ : ρ ∈ floorGroup j)
      (h_pair : frameCorrelation W 1 (ρ * y) (ρ * (y * x)) ≠ 0) :
      ∃ a : Fin 𝔰.ϱ, j ≤ a ∧ σ⁻¹ ≤ F.depth a (ρ * y) x := by
    have h_inner : ⟪W (ρ * y), W (ρ * y * x)⟫_ℂ ≠ 0 := by simpa [mul_assoc] using h_pair
    obtain ⟨near_p, near_q⟩ := hk.isNear_pair_of_pivot_ne_zero
      (fun τ hτ ↦ (commute_weylRatio hτ).left_comm _)
      (right_ne_zero_of_mul h_ne) hρ
    apply h_deep (ρ * y)
    exact ⟨h_inner, by simpa only [weylElem_mul_left_comm hρ] using near_p,
      by simpa [weylRatio, mul_assoc, weylElem_mul_left_comm hρ] using near_q⟩
  grw [Γ.pivotL1Norm_sq_le_of_deep ker₁ hx h_deep_orbit, ← le_self_pow hV two_ne_zero]
  exact le_of_eq (by ring)

end FormMajorant

/-- With no head, both pivots give the same integral: the majorant of floor `0` for the heads `1`,
`1` is the square of the integral `F.pivotL1Norm` over the pivot of the kernel ⟨W y, W y'⟩ at
the points `1`, `x`. -/
lemma PlaceData.formMajorant_zero_eq :
    F.formMajorant 0 1 1 W x = F.pivotL1Norm 0 (frameCorrelation W 1) 1 x ^ 2 := by
  simp [formMajorant, descConv, weylRatio, sq]

/-- One position, no head. Let `W` be a cut Bessel function and `x` a position, and take both
sequences p, q equal to the constant `1`. Suppose every active point g has a floor a with
`σ⁻¹ ≤ F.depth a g x`; at floor `0`, g is active when ⟨W g, W (g x)⟩ ≠ 0. Then
`F.formMajorant 0 1 1 W x ^ 2` is at most `(σ ^ F.volumeExponent) ^ 2` times
`Γ.weightedSquareProduct 0 1 1 W x`, the product of the second moments with its constants. -/
theorem Gauge.formMajorant_zero_sq_le_of_hasDeepVector (hk : F.IsCut W) (hx : x ∈ F.positions)
    {σ : ℝ≥0∞} (h_deep : F.HasDeepVector 0 1 1 W x σ⁻¹) :
    F.formMajorant 0 1 1 W x ^ 2 ≤ (σ ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 W
      x := by
  let k : T.G → T.G → ℂ := frameCorrelation W 1
  -- At floor `0` every point is near as soon as the box is nonempty.
  have h_near {y z : T.G} (hy : W y ≠ 0) : F.IsNear 0 z :=
    let ⟨u, _, hu⟩ := hk.exists_mul_mem_box hy
    ⟨u * y * z⁻¹, by simp, by simpa using hu⟩
  -- The gain for one pivot; the weight of length `0` is `1`.
  have h_pivot_le : F.pivotL1Norm 0 k 1 x ^ 2 ≤
      σ ^ F.volumeExponent * Γ.floorsConst * F.weightedSquareSum k x 0 1 := by
    simpa [depthWeight] using Γ.pivotL1Norm_sq_le_of_deep (l := 0) (g := 1)
      (Γ.isPairingKernel_frameCorrelation_one hk 0) hx fun y _ hy ↦ by
        have h_pair : ⟪W y, W (y * x)⟫_ℂ ≠ 0 := by simpa [k] using hy
        have h_ne : W y ≠ 0 := fun h ↦ h_pair (by simp [h])
        simpa using h_deep y ⟨h_pair, h_near h_ne, h_near h_ne⟩
  have h_norm : Γ.weightedSquareProduct 0 1 1 W x =
      Γ.floorsConst ^ 3 * F.weightedSquareSum k x 0 1 ^ 2 := by
    simp [k, descConv, weylRatio, Gauge.weightedSquareProduct, PlaceData.weightedSquareIntegral,
      mul_assoc, sq]
  rw [formMajorant_zero_eq, h_norm]
  grw [h_pivot_le]
  rw [mul_pow, mul_pow, mul_assoc]
  grw [pow_le_pow_right₀ (one_le_pow₀ Γ.one_le_loss) (show 2 ≤ 3 by norm_num)]

end New.Floors

end
