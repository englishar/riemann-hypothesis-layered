module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.CategoryTheory.Countable
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Separation.CompletelyRegular
import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
public import Strip.Lib.DiscreteSeries.Bessel.FrameFibre
public import Strip.Lib.DiscreteSeries.Bessel.SchurBound
public import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
public import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Strip.Lib.DiscreteSeries.Haar.TotalMass
public import Strip.Lib.General.Analysis.PackingAndSobolev
public import Strip.New.Spanning.Bessel.CellCover
public import Strip.New.Spanning.Bessel.MeanValue
public import Strip.New.Spanning.Bessel.OpenCellBound
public import Strip.New.Spanning.Bessel.SobolevBound
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Polish.Matrix

set_option autoImplicit false

/-!
# Per-letter consumers and Theorem A (stage 1 of the 3/4 port)

The per-direction / per-letter lemmas (L3a–d) moved here
from `Strip.New.Strip.ThreeQuarters`, the support-restricted Schur bound `New.SchurLeOn` and its
per-letter family `New.RealPlace.HasSchurBoundPerLetterOn` (the form FL-T delivers), and Theorem A
(`New.RealPlace.lintegral_lift_integral_le`): the per-letter bound at an arbitrary lift.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Fintype Set Function

namespace New

/-! ## §1 The four consumer lemmas for the exponent `n³` -/

section Consumers

open RealPlace Norms.L2Operator

open ENNReal in
/-- **(L3a) Per-coordinate Sobolev on a box**, the per-direction / per-letter form of
`New.sobolev_trace_cube`. The cube `[0, ε]^D` becomes a box `∏ [0, ε d]`; the derivative in direction
`d` produces letter `l` at the price `Λ d l`; the box bound of a word `i` is `K` times the product of
per-letter weights `β l` (the per-letter Schur constants `B_l²`). Each coordinate costs
`2 / ε d · (1 + |L| ∑ₗ Λ d l² β l)`. -/
lemma sobolev_trace_box {Ω E L D : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype L] [Fintype D] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → E) (h_meas : ∀ i : List L, Measurable ↿(f i))
    {ε : D → ℝ} {Λ : D → L → ℝ} {β : L → ℝ} {K : ENNReal}
    (hε : ∀ d, 0 < ε d) (hε_le : ∀ d, ε d ≤ 1) (hβ : ∀ l, 0 ≤ β l)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L) (d : D) (x : D → ℝ) (t : ℝ),
      update x d t ∈ Icc 0 ε →
      ∃ f' : E,
        HasDerivAt (fun s : ℝ ↦ f i (update x d s) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ d l * ‖f (l :: i) (update x d t) ω‖)
    (h_box : ∀ i : List L, i.length ≤ card D →
      ∫⁻ x : D → ℝ in Icc 0 ε, ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤
        ENNReal.ofReal (i.map β).prod * K) :
    ∫⁻ ω : Ω, ‖f [] 0 ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal (∏ d, 2 / ε d * (1 + card L * ∑ l, Λ d l ^ 2 * β l)) * K := by
  -- As `New.sobolev_trace_cube`, removing one coordinate at a time; the coordinate `d` costs
  -- `c d`, and a word `i` carries the weight `∏_{l ∈ i} β l`.
  set c : D → ℝ := fun d ↦ 2 / ε d * (1 + card L * ∑ l, Λ d l ^ 2 * β l)
  have hε0 : ∀ j, 0 ≤ ε j := fun j ↦ (hε j).le
  have hprod0 : ∀ i : List L, 0 ≤ (i.map β).prod := fun i ↦ List.prod_nonneg fun a ha ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact hβ x
  have hc0 : ∀ d, 0 ≤ c d := fun d ↦ mul_nonneg (div_nonneg zero_le_two (hε0 d))
    (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (sq_nonneg _) (hβ l))))
  let normSq (i : List L) (x : D → ℝ) : ENNReal := ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ
  let μ (d : D) : Measure ℝ := volume.restrict (Icc 0 (ε d))
  have normSq_meas (i : List L) : Measurable (normSq i) := by fun_prop
  let bound (i : List L) (d : D) (x : D → ℝ) : ENNReal := ∫⁻ t, .ofReal (2 / ε d) *
    (normSq i (update x d t) + .ofReal (card L * 1 ^ 2) *
      ∑ l, .ofReal (Λ d l ^ 2) * normSq (l :: i) (update x d t)) ∂μ d
  have trace (i : List L) (d : D) (x : D → ℝ) (hx : x ∈ Icc 0 ε) (hxd : x d = 0) :
      normSq i x ≤ bound i d x := by
    have in_box (t : ℝ) (ht : t ∈ Icc 0 (ε d)) : update x d t ∈ Icc 0 ε :=
      ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hx.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hx.2 j⟩⟩
    have h_zero : update x d 0 = x := update_eq_self_iff.2 hxd.symm
    have h_scale (l : L) (y : D → ℝ) :
        ∫⁻ ω, ‖Λ d l • f (l :: i) y ω‖ₑ ^ 2 ∂σ = .ofReal (Λ d l ^ 2) * normSq (l :: i) y := by
      simp_rw [eNorm_smul, mul_pow]
      rw [lintegral_const_mul' _ _ (by simp)]
      congr 1
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have := lintegral_sobolev_trace (σ := σ)
      (g := fun t ↦ f i (update x d t)) (h := fun l t ω ↦ Λ d l • f (l :: i) (update x d t) ω)
      (Λ := 1) (by fun_prop)
      (fun l ↦ (continuous_const_smul (Λ d l)).measurable.comp
        (by fun_prop : Measurable ↿fun t ω ↦ f (l :: i) (update x d t) ω)) (hε d) (hε_le d)
      (h_deriv.mono fun ω hω t ht ↦ by
        obtain ⟨f', h1, h2⟩ := hω i d x t (in_box t ht)
        refine ⟨f', h1, h2.trans (Finset.sum_le_sum fun l _ ↦ ?_)⟩
        rw [one_mul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    simpa only [bound, μ, h_zero, h_scale, normSq] using this
  suffices h_induction : ∀ (s : Finset D) (M : ENNReal),
      (∀ i : List L, i.length ≤ s.card →
        (∫⋯∫⁻_s, normSq i ∂μ) 0 ≤ .ofReal (i.map β).prod * M) →
      normSq [] 0 ≤ .ofReal (∏ d ∈ s, c d) * M by
    simp_rw [volume_pi, ← pi_univ_Icc, Pi.zero_apply, Measure.restrict_pi_pi,
      lintegral_eq_lmarginal_univ 0] at h_box
    exact h_induction .univ K h_box
  intro s
  induction s using Finset.induction with
  | empty => intro M hM; simpa using hM [] (by simp)
  | insert d s hd_notMem ih =>
    intro M hM
    rw [s.card_insert_of_notMem hd_notMem] at hM
    rw [Finset.prod_insert hd_notMem, mul_comm (c d),
      ofReal_mul (Finset.prod_nonneg fun j _ ↦ hc0 j), mul_assoc]
    refine ih _ fun i hi ↦ ?_
    simp_rw [lmarginal_insert' _ (normSq_meas _) hd_notMem] at hM
    have slice_meas (j : List L) :
        Measurable fun y : s → ℝ ↦ ∫⁻ t, normSq j (update (updateFinset 0 s y) d t) ∂μ d :=
      ((normSq_meas j).comp measurable_update').lintegral_prod_right'.comp measurable_updateFinset
    calc (∫⋯∫⁻_s, normSq i ∂μ) 0
      _ ≤ (∫⋯∫⁻_s, bound i d ∂μ) 0 := by
        simp_rw [lmarginal, μ, ← Measure.restrict_pi_pi]
        refine setLIntegral_mono' (by measurability) fun y hy ↦ trace i d _ ?_ ?_
        · simp only [← pi_univ_Icc, mem_univ_pi, Pi.zero_apply] at hy ⊢
          intro j
          by_cases hj : j ∈ s <;> simp_all [updateFinset]
        · simp [updateFinset, hd_notMem]
      _ = .ofReal (2 / ε d) * ((∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq i (update x d t) ∂μ d) ∂μ) 0 +
          .ofReal (card L * 1 ^ 2) * ∑ l, .ofReal (Λ d l ^ 2) *
            (∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq (l :: i) (update x d t) ∂μ d) ∂μ) 0) := by
        simp (disch := intros; fun_prop) only [bound, lmarginal, lintegral_const_mul,
          lintegral_add_left, lintegral_finsetSum]
      _ ≤ .ofReal (2 / ε d) * (.ofReal (i.map β).prod * M + .ofReal (card L * 1 ^ 2) *
          ∑ l, .ofReal (Λ d l ^ 2) * (.ofReal ((l :: i).map β).prod * M)) := by
        gcongr with l
        · exact hM i (by lia)
        · exact hM (l :: i) (by simpa)
      _ = .ofReal (i.map β).prod * (.ofReal (c d) * M) := by
        have hP := hprod0 i
        have hs0 : ∀ l ∈ (Finset.univ : Finset L), 0 ≤ Λ d l ^ 2 * β l :=
          fun l _ ↦ mul_nonneg (sq_nonneg _) (hβ l)
        simp only [List.map_cons, List.prod_cons, c, one_pow, mul_one]
        have hd2 : 0 ≤ 2 / ε d := div_nonneg zero_le_two (hε0 _)
        have hsum : 0 ≤ ∑ l, Λ d l ^ 2 * β l := Finset.sum_nonneg hs0
        have hcs : 0 ≤ (card L : ℝ) * ∑ l, Λ d l ^ 2 * β l := mul_nonneg (Nat.cast_nonneg _) hsum
        simp (disch := first | positivity | assumption | exact hβ _) only
          [ofReal_mul, ofReal_add, ofReal_sum_of_nonneg, ofReal_one]
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_one]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring

/-- **(L3b) Per-direction `gramSection` derivative.** As
`New.RealPlace.exists_hasDerivAt_gramSection_mul_norm_le`, but the logarithmic derivative is bounded
*linearly* in the direction `p'` and in `‖k‖²`, instead of by the scalar `P ^ 85` (which absorbs
`‖p'‖ ≤ P²/4` and `‖k‖ ≤ P²⁰`). This is what lets a box side `ε d` buy a small `Λ d`. -/
lemma exists_hasDerivAt_gramSection_mul_norm_le_dir {𝔰 : Shape} {P t R : ℝ}
    {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix} (hP : 8 ≤ P) (hp : HasDerivAt p p' t)
    (h_cell : IsBoundedInCell (p t) P)
    {k : 𝔰.G₁} (hk : ‖(k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R) :
    ∃ A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
      HasDerivAt
        (fun s : ℝ ↦ ((gramSection (p s) * k : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
        ((gramSection (p t) * k : 𝔰.G₁) * A) t ∧
      ‖A‖ ≤ P ^ 43 * R ^ 2 * ‖p'‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hk
  have hΩ : p t ∈ 𝔰.openCell := h_cell.mem_openCell
  let D : 𝔰.FrameMatrix →L[ℝ] Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
    fderiv ℝ (fun Z ↦ sectionMatrix Z Zᴴ) (p t)
  obtain ⟨sec_le, D_le⟩ : ‖sectionMatrix (p t) (p t)ᴴ‖ ≤ P ^ 18 ∧ ‖D‖ ≤ P ^ 25 :=
    h_cell.norm_sectionMatrix_le (by linarith)
  have fderiv_sec : HasFDerivAt (fun Z ↦ ↑(gramSection Z)) D (p t) :=
    (differentiableAt_sectionMatrix hΩ).hasFDerivAt.congr_of_eventuallyEq
      (gramSection_eventuallyEq hΩ)
  let g : 𝔰.G₁ := gramSection (p t) * k
  let g' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := D p' * k
  have deriv_g : HasDerivAt (fun s ↦ ↑(gramSection (p s) * k)) g' t :=
    (fderiv_sec.comp_hasDerivAt t hp).mul_const _
  have norm_inv_g : ‖((g⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ P ^ 18 * R := by
    grw [U.norm_inv, Subgroup.coe_mul, Units.val_mul, norm_mul_le, coe_gramSection hΩ, sec_le, hk]
  have norm_g' : ‖g'‖ ≤ P ^ 25 * ‖p'‖ * R := by
    grw [norm_mul_le, hk, D.le_opNorm, D_le]
  refine ⟨(g⁻¹ : 𝔰.G₁) * g', deriv_g.congr_deriv (Units.mul_inv_cancel_left _ _).symm, ?_⟩
  exact (norm_mul_le_of_le norm_inv_g norm_g').trans_eq (by ring)

/-- **(L3c) Per-letter Schur bound.** As `New.RealPlace.HasSchurBound`, but the word `w` costs
`∏_{l ∈ w} B l ²` instead of `B ^ (2 |w|)`. (The paper's form: `B l = B + 2 Λ_{ab}`.) -/
def RealPlace.HasSchurBoundPerLetter {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
    (W : 𝔰.G₁ → EuclideanSpace ℂ I)
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (B : 𝔰.EntryIndex → ℝ) (D : ENNReal) :
    Prop :=
  ∃ V : List (𝔰.BesselIndex × 𝔰.BesselIndex) → C(𝔰.G₁, EuclideanSpace ℂ I),
    W = V [] ∧
    ∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex),
      IsBesselFunction rep (V w) ∧
      (∀ (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ (γ s).val.val) (γ t * X) t →
        HasDerivAt (V w ∘ γ)
          (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: w) (γ t)) t) ∧
      (w.length ≤ 2 * 𝔰.n ^ 2 →
        SchurLe (V w) (ENNReal.ofReal (w.map fun l ↦ B l ^ 2).prod * D))

/-- **(L3d) Per-letter convolution weights**: `New.RealPlace.convolutionWeight` with a radius
`R l` for each letter `l = ((a, b), c, d)` instead of one radius `R`. -/
def RealPlace.convolutionWeightPL {𝔰 : Shape} (R : 𝔰.ConvolutionDerivIndex → ℝ)
    (φ : 𝔰.G₁ → ℂ) : List 𝔰.ConvolutionDerivIndex → 𝔰.G₁ → ℂ
  | [] => φ
  | l :: i => fun y ↦
      convolutionWeightPL R φ i y * (y⁻¹.val l.1.1 l.2.2 * y.val l.2.1 l.1.2 / (R l : ℂ) ^ 2)

/-- The per-letter weights stay below `‖φ‖` when each letter's pair of entries is at most `R l ²`
on the support of `φ`. -/
lemma RealPlace.norm_convolutionWeightPL_le {𝔰 : Shape} {R : 𝔰.ConvolutionDerivIndex → ℝ}
    (hR : ∀ l, 0 < R l) {φ : 𝔰.G₁ → ℂ}
    (hφ_supp : ∀ y : 𝔰.G₁, φ y ≠ 0 → ∀ l : 𝔰.ConvolutionDerivIndex,
      ‖y⁻¹.val l.1.1 l.2.2‖ * ‖y.val l.2.1 l.1.2‖ ≤ R l ^ 2)
    (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) :
    ‖convolutionWeightPL R φ i y‖ ≤ ‖φ y‖ := by
  induction i with
  | nil => exact le_rfl
  | cons l i ih =>
    rw [convolutionWeightPL, norm_mul]
    by_cases hy : φ y = 0
    · have h0 : ‖convolutionWeightPL R φ i y‖ = 0 :=
        le_antisymm (by simpa [hy] using ih) (norm_nonneg _)
      rw [h0, zero_mul]
      exact norm_nonneg _
    · have hfac : ‖y⁻¹.val l.1.1 l.2.2 * y.val l.2.1 l.1.2 / (R l : ℂ) ^ 2‖ ≤ 1 := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR l).le]
        exact div_le_one_of_le₀ (hφ_supp y hy l) (by positivity)
      calc _ ≤ ‖φ y‖ * 1 := mul_le_mul ih hfac (norm_nonneg _) (norm_nonneg _)
        _ = ‖φ y‖ := mul_one _

end Consumers

/-! ## Support-restricted Schur bounds and Theorem A -/

section TheoremA

open RealPlace Norms.L2Operator

variable {𝔰 : Shape} {I : Type} [Fintype I]

/-- **Support-restricted Schur bound**: as
`New.SchurLe`, for the integrable `φ` supported in `‖y‖ ≤ R` only. -/
def SchurLeOn (R : ℝ) (W : 𝔰.G₁ → EuclideanSpace ℂ I) (D : ENNReal) : Prop :=
  ∀ φ : 𝔰.G₁ → ℂ, Integrable φ →
    (∀ y : 𝔰.G₁, φ y ≠ 0 → ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R) →
    ∫⁻ γ : 𝔰.G₁, ‖∫ y : 𝔰.G₁, φ y • W (γ * y)‖ₑ ^ 2 ∂besselQuotMeasure ≤
      D * ∫⁻ y : 𝔰.G₁, ‖φ y‖ₑ ^ 2

lemma SchurLeOn.mono {R R' : ℝ} {W : 𝔰.G₁ → EuclideanSpace ℂ I} {D D' : ENNReal}
    (h : SchurLeOn R W D) (hR : R' ≤ R) (hD : D ≤ D') : SchurLeOn R' W D' :=
  fun φ hφ hφR ↦ (h φ hφ fun y hy ↦ (hφR y hy).trans hR).trans (by gcongr)

/-- **The per-letter Schur bound on a ball** ((PL-Schur)):
`New.RealPlace.HasSchurBoundPerLetter` with `SchurLe` replaced by `SchurLeOn R`. This is the form
in which FL-T per letter is delivered (the Schur bound per letter): the word `w` costs `∏_{l ∈ w} B l ²`, for
weights supported in `‖y‖ ≤ R`. -/
def RealPlace.HasSchurBoundPerLetterOn [DecidableEq I] (R : ℝ) (W : 𝔰.G₁ → EuclideanSpace ℂ I)
    (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (B : 𝔰.EntryIndex → ℝ) (D : ENNReal) :
    Prop :=
  ∃ V : List (𝔰.BesselIndex × 𝔰.BesselIndex) → C(𝔰.G₁, EuclideanSpace ℂ I),
    W = V [] ∧
    ∀ w : List (𝔰.BesselIndex × 𝔰.BesselIndex),
      IsBesselFunction rep (V w) ∧
      (∀ (γ : ℝ → 𝔰.G₁) (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ (γ s).val.val) (γ t * X) t →
        HasDerivAt (V w ∘ γ)
          (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: w) (γ t)) t) ∧
      (w.length ≤ 2 * 𝔰.n ^ 2 →
        SchurLeOn R (V w) (ENNReal.ofReal (w.map fun l ↦ B l ^ 2).prod * D))

lemma RealPlace.HasSchurBoundPerLetterOn.mono [DecidableEq I] {R R' : ℝ}
    {W : 𝔰.G₁ → EuclideanSpace ℂ I} {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {B : 𝔰.EntryIndex → ℝ} {D : ENNReal} (h : HasSchurBoundPerLetterOn R W rep B D)
    (hR : R' ≤ R) : HasSchurBoundPerLetterOn R' W rep B D := by
  obtain ⟨V, hW, hV⟩ := h
  exact ⟨V, hW, fun w ↦ ⟨(hV w).1, (hV w).2.1, fun hw ↦ ((hV w).2.2 hw).mono hR le_rfl⟩⟩

lemma RealPlace.convolutionWeightPL_cons (R : 𝔰.ConvolutionDerivIndex → ℝ) (φ : 𝔰.G₁ → ℂ)
    (l : 𝔰.ConvolutionDerivIndex) (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) :
    convolutionWeightPL R φ (l :: i) y =
      convolutionWeightPL R φ i y * (y⁻¹.val l.1.1 l.2.2 * y.val l.2.1 l.1.2 / (R l : ℂ) ^ 2) :=
  rfl

lemma RealPlace.measurable_convolutionWeightPL (R : 𝔰.ConvolutionDerivIndex → ℝ)
    {φ : 𝔰.G₁ → ℂ} (hφ : Measurable φ) (i : List 𝔰.ConvolutionDerivIndex) :
    Measurable (convolutionWeightPL R φ i) := by
  induction i with
  | nil => exact hφ
  | cons l i ih =>
    have hM : Continuous fun y : 𝔰.G₁ ↦ (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :=
      Units.continuous_val.comp continuous_subtypeVal
    have h_fac : Continuous fun y : 𝔰.G₁ ↦
        y⁻¹.val l.1.1 l.2.2 * y.val l.2.1 l.1.2 / (R l : ℂ) ^ 2 :=
      (((continuous_apply l.2.2).comp ((continuous_apply l.1.1).comp (hM.comp continuous_inv))).mul
        ((continuous_apply l.1.2).comp ((continuous_apply l.2.1).comp hM))).div_const _
    exact ih.mul h_fac.measurable

/-- The per-letter weight vanishes where `φ` does. -/
lemma RealPlace.convolutionWeightPL_eq_zero (R : 𝔰.ConvolutionDerivIndex → ℝ) {φ : 𝔰.G₁ → ℂ}
    (i : List 𝔰.ConvolutionDerivIndex) {y : 𝔰.G₁} (hy : φ y = 0) :
    convolutionWeightPL R φ i y = 0 := by
  induction i with
  | nil => exact hy
  | cons l i ih => rw [convolutionWeightPL_cons, ih, zero_mul]

/-- One letter of the derivative of a weighted right translate, with per-letter radii (the
per-letter form of `New.RealPlace.hasDerivAt_smul_comp_mul_right`): the letter
`l = ((a, b), c, d)` enters with coefficient `R l ^ 2 · X d c`. -/
lemma RealPlace.hasDerivAt_smul_comp_mul_right_PL
    {R : 𝔰.ConvolutionDerivIndex → ℝ} (hR : ∀ l, 0 < R l) {φ : 𝔰.G₁ → ℂ}
    {V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)}
    {i : List 𝔰.ConvolutionDerivIndex} {γ : ℝ → 𝔰.G₁}
    {X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ} {t : ℝ} {y : 𝔰.G₁}
    (V_deriv : ∀ (γ' : ℝ → 𝔰.G₁) (Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ),
      HasDerivAt (fun s : ℝ ↦ (γ' s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ' t * Y) t →
      HasDerivAt (V (i.map Prod.fst) ∘ γ')
        (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex,
          Y a b • V ((a, b) :: i.map Prod.fst) (γ' t)) t)
    (hγ : HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * X) t) :
    HasDerivAt (fun s : ℝ ↦ convolutionWeightPL R φ i y • V (i.map Prod.fst) (γ s * y))
      (∑ l : 𝔰.ConvolutionDerivIndex,
        ((R l : ℂ) ^ 2 * X l.2.2 l.2.1) • convolutionWeightPL R φ (l :: i) y •
          V ((l :: i).map Prod.fst) (γ t * y)) t := by
  let ψ := convolutionWeightPL R φ
  let Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := y⁻¹ * X * y
  have log_deriv : HasDerivAt (fun s ↦ ((γ s * y : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
      ((γ t * y : 𝔰.G₁) * Y) t := by simpa [Y, mul_assoc] using hγ.mul_const _
  have Y_apply (a b : 𝔰.BesselIndex) :
      ψ i y * Y a b = ∑ c, ∑ d, ((R ((a, b), c, d) : ℂ) ^ 2 * X d c) *
        ψ (((a, b), c, d) :: i) y := by
    simp only [Y, ψ, convolutionWeightPL_cons, InvMemClass.coe_inv, coe_units_inv,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hR1 : (R ((a, b), c, d) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hR _).ne'
    field_simp
  have F'_eq : ψ i y • ∑ a, ∑ b, Y a b • V ((a, b) :: i.map Prod.fst) (γ t * y) =
      ∑ l : 𝔰.ConvolutionDerivIndex,
        ((R l : ℂ) ^ 2 * X l.2.2 l.2.1) • ψ (l :: i) y • V ((l :: i).map Prod.fst) (γ t * y) := by
    simp only [Fintype.sum_prod_type, List.map_cons, Finset.smul_sum, smul_smul, Y_apply,
      Finset.sum_smul]
  exact ((V_deriv (fun s ↦ γ s * y) Y log_deriv).fun_const_smul (ψ i y)).congr_deriv F'_eq

/-- **Derivative of the weighted integrals, per letter** (the per-letter form of
`New.RealPlace.hasDerivWords_integral`): along a curve `γ' = γ A` with `|A d' c| ≤ 𝔵 d' c` near
`t₀`, the integral `W_i(γ) = ∫ ψ_i(y) V_{i.map fst}(γ y)` is differentiable at `t₀`, with
derivative of norm at most `∑_l R_l² 𝔵(d', c) ‖W_{l :: i}(γ t₀)‖` over `l = ((a, b), c, d')`. -/
lemma RealPlace.exists_hasDerivAt_integral_PL
    {R : 𝔰.ConvolutionDerivIndex → ℝ} (hR : ∀ l, 0 < R l) {φ : 𝔰.G₁ → ℂ}
    {V : List 𝔰.EntryIndex → C(𝔰.G₁, EuclideanSpace ℂ I)}
    (V_bounded : ∀ w : List 𝔰.EntryIndex, IsBoundedMeasurable (V w))
    (V_deriv : ∀ (w : List 𝔰.EntryIndex) (γ : ℝ → 𝔰.G₁)
      (X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) (γ t * X) t →
      HasDerivAt (V w ∘ γ) (∑ a : 𝔰.BesselIndex, ∑ b : 𝔰.BesselIndex, X a b • V ((a, b) :: w) (γ t))
        t)
    (ψ_int : ∀ i : List 𝔰.ConvolutionDerivIndex, Integrable (convolutionWeightPL R φ i))
    (i : List 𝔰.ConvolutionDerivIndex) {γ : ℝ → 𝔰.G₁}
    {A : ℝ → Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ} {t₀ : ℝ} {N : Set ℝ} (hN : N ∈ nhds t₀)
    {𝔵 : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    (hγ : ∀ s ∈ N, HasDerivAt (fun s : ℝ ↦ (γ s : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
      (γ s * A s) s ∧ ∀ d' c, ‖A s d' c‖ ≤ 𝔵 d' c) :
    ∃ v : EuclideanSpace ℂ I,
      HasDerivAt (fun s : ℝ ↦ ∫ y : 𝔰.G₁,
        convolutionWeightPL R φ i y • V (i.map Prod.fst) (γ s * y)) v t₀ ∧
      ‖v‖ ≤ ∑ l : 𝔰.ConvolutionDerivIndex, R l ^ 2 * 𝔵 l.2.2 l.2.1 *
        ‖∫ y : 𝔰.G₁, convolutionWeightPL R φ (l :: i) y •
          V ((l :: i).map Prod.fst) (γ t₀ * y)‖ := by
  let ψ := convolutionWeightPL R φ
  let T (i : List 𝔰.ConvolutionDerivIndex) (g y : 𝔰.G₁) : EuclideanSpace ℂ I :=
    ψ i y • V (i.map Prod.fst) (g * y)
  have T_int (i : List 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) : Integrable (T i g) :=
    (V_bounded _).integrable_smul (ψ_int i) g
  let coeff (t : ℝ) (l : 𝔰.ConvolutionDerivIndex) : ℂ := (R l : ℂ) ^ 2 * A t l.2.2 l.2.1
  let F' (t : ℝ) (y : 𝔰.G₁) : EuclideanSpace ℂ I := ∑ l, coeff t l • T (l :: i) (γ t) y
  have t₀_mem : t₀ ∈ N := mem_of_mem_nhds hN
  have coeff_le (t : ℝ) (ht : t ∈ N) (l : 𝔰.ConvolutionDerivIndex) :
      ‖coeff t l‖ ≤ R l ^ 2 * 𝔵 l.2.2 l.2.1 := by
    simp only [coeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR l).le]
    exact mul_le_mul_of_nonneg_left ((hγ t ht).2 _ _) (by positivity)
  have T_deriv (y : 𝔰.G₁) (t : ℝ) (ht : t ∈ N) : HasDerivAt (fun t ↦ T i (γ t) y) (F' t y) t :=
    hasDerivAt_smul_comp_mul_right_PL hR (fun γ' Y h ↦ V_deriv _ γ' Y t h) (hγ t ht).1
  choose M hM using fun w ↦ (V_bounded w).bounded
  have F'_le (y : 𝔰.G₁) (t : ℝ) (ht : t ∈ N) :
      ‖F' t y‖ ≤ ∑ l, R l ^ 2 * 𝔵 l.2.2 l.2.1 * (‖ψ (l :: i) y‖ * M ((l :: i).map Prod.fst)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    refine (norm_smul_le _ _).trans (mul_le_mul (coeff_le t ht l) ((norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans (coeff_le t ht l)))
  have F'_int : Integrable (F' t₀) :=
    integrable_finsetSum _ fun l _ ↦ (T_int (l :: i) (γ t₀)).smul (coeff t₀ l)
  have deriv_integral : HasDerivAt (fun t ↦ ∫ y, T i (γ t) y) (∫ y, F' t₀ y) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := N) hN
      (.of_forall fun x ↦ (T_int i (γ x)).aestronglyMeasurable)
      (T_int i (γ t₀)) F'_int.aestronglyMeasurable (.of_forall F'_le)
      (integrable_finsetSum _ fun l _ ↦ ((ψ_int (l :: i)).norm.mul_const _).const_mul _)
      (.of_forall T_deriv)).2
  refine ⟨∫ y, F' t₀ y, deriv_integral, ?_⟩
  calc
    _ = ‖∑ l, coeff t₀ l • ∫ y, T (l :: i) (γ t₀) y‖ := by
      rw [show ∫ y, F' t₀ y = ∑ l, coeff t₀ l • ∫ y, T (l :: i) (γ t₀) y from
        (integral_finsetSum (f := fun l y ↦ coeff t₀ l • T (l :: i) (γ t₀) y) Finset.univ
          fun l _ ↦ (T_int (l :: i) (γ t₀)).smul (coeff t₀ l)).trans
          (Finset.sum_congr rfl fun l _ ↦ integral_smul _ _)]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (coeff_le t₀ t₀_mem l)
        (norm_nonneg _))

/-- The right translate by a fixer factor `ω = (h, u)`: `(u · embedH h)⁻¹`. -/
abbrev Shape.fixerShift (ω : 𝔰.FixerFactors) : 𝔰.G₁ := ((ω.2 : 𝔰.G₁) * embedH ω.1)⁻¹

lemma Shape.measurable_fixerShift (𝔰 : Shape) : Measurable (𝔰.fixerShift) :=
  ((continuous_subtypeVal.comp continuous_snd).mul
    (continuous_embedH.comp continuous_fst)).inv.measurable

end TheoremA

/-! ## Theorem B for one cell -/

section TheoremB

open RealPlace ComplexConjugate ENNReal Finset ProbabilityTheory Norms.L2Operator

variable {𝔰 : Shape}

/-- As `New.sum_enorm_sq_integral_mul_star`, with two Bessel functions of the same type: `F` in the
first slot and `W` in the second. -/
lemma sum_enorm_sq_integral_mul_star₂ {I : Type*} [Fintype I] [DecidableEq I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {F W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) (hW : IsBesselFunction rep W) {ψ : 𝔰.G₁ → ℂ}
    (hψ : Integrable ψ) {s t : 𝔰.G₁} (hs : s ∈ besselS) (ht : t ∈ besselS) (g : 𝔰.G₁) :
    ∑ i : I × I, ‖∫ y : 𝔰.G₁, ψ y * (F (s * g * y) i.1 * star (W (t * y) i.2))‖ₑ ^ 2 =
      ∑ j : I, ‖∫ y : 𝔰.G₁, (ψ y * star (W y j)) • F (g * y)‖ₑ ^ 2 := by
  have h_coordF {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) (b : 𝔰.G₁) :
      ‖∫ y, β y • F (b * y)‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * F (b * y) i‖ₑ ^ 2 := by
    simp only [euclidean_enorm_sq_eq_sum, eval_integral_piLp (hF.integrable_smul hβ b).eval_piLp,
      PiLp.smul_apply, smul_eq_mul]
  have h_coordW {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) (b : 𝔰.G₁) :
      ‖∫ y, β y • W (b * y)‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    simp only [euclidean_enorm_sq_eq_sum, eval_integral_piLp (hW.integrable_smul hβ b).eval_piLp,
      PiLp.smul_apply, smul_eq_mul]
  have h_invF {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) {a : 𝔰.G₁} (ha : a ∈ besselS) (b : 𝔰.G₁) :
      ∑ i, ‖∫ y, β y * F (a * b * y) i‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * F (b * y) i‖ₑ ^ 2 := by
    rw [← h_coordF hβ, hF.enorm_integral_besselS_mul ha, h_coordF hβ]
  have h_invW {β : 𝔰.G₁ → ℂ} (hβ : Integrable β) {a : 𝔰.G₁} (ha : a ∈ besselS) (b : 𝔰.G₁) :
      ∑ i, ‖∫ y, β y * W (a * b * y) i‖ₑ ^ 2 = ∑ i, ‖∫ y, β y * W (b * y) i‖ₑ ^ 2 := by
    rw [← h_coordW hβ, hW.enorm_integral_besselS_mul ha, h_coordW hβ]
  have h_row (i : I) : ∑ j, ‖∫ y, ψ y * (F (s * g * y) i * star (W (t * y) j))‖ₑ ^ 2 =
      ∑ j, ‖∫ y, ψ y * star (W y j) * F (s * g * y) i‖ₑ ^ 2 := by
    have h_int : Integrable fun y ↦ star (ψ y * F (s * g * y) i) :=
      Complex.conjCLE.integrable_comp_iff.mpr ((hF.integrable_smul hψ (s * g)).eval_piLp i)
    have h_conj : ∑ j, ‖∫ y, conj (star (ψ y * F (s * g * y) i) * W (t * 1 * y) j)‖ₑ ^ 2 =
        ∑ j, ‖∫ y, conj (star (ψ y * F (s * g * y) i) * W (1 * y) j)‖ₑ ^ 2 := by
      simp only [integral_conj, RCLike.eNorm_conj, h_invW h_int ht 1]
    have row_mul (a b c : ℂ) : conj (star (a * b) * c) = a * (b * star c) := by
      rw [map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_assoc]
    have row_swap (y : 𝔰.G₁) (j : I) :
        ψ y * star (W y j) * F (s * g * y) i = ψ y * (F (s * g * y) i * star (W y j)) := by
      rw [mul_right_comm, mul_assoc]
    simpa only [mul_one, one_mul, row_mul, row_swap] using h_conj
  have h_int (j : I) : Integrable fun y ↦ ψ y * star (W y j) :=
    hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  rw [Fintype.sum_prod_type, sum_congr rfl fun i _ ↦ h_row i, Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ (h_invF (h_int j) hs g).trans (h_coordF (h_int j) g).symm

/-- As `New.isL2Contraction_of_columns`, with two continuous Bessel functions of the same type: the
column bound is for `F` (first slot), the density is `‖W‖²` (second slot). -/
lemma isL2Contraction_of_columns₂ {I : Type*} [Fintype I] [DecidableEq I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}
    (hF : IsBesselFunction rep F) (hW : IsBesselFunction rep W) {A : Set 𝔰.G₁} (hA : IsCompact A)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {S : Set T} {s : 𝔰.G₁} {g t : T → 𝔰.G₁}
    (hs : s ∈ besselS) (ht : ∀ x : T, t x ∈ besselS) (hg : Measurable g) {K : ℝ≥0∞}
    (h_bound : ∀ β : 𝔰.G₁ → ℂ, Measurable β → Integrable β → Function.support β ⊆ A →
      ∫⁻ x : T in S, ‖∫ y : 𝔰.G₁, β y • F (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2) :
    IsL2Contraction μ[|S] (volume.restrict A)
      (((μ S)⁻¹ * K) • volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2)
      fun (i : I × I) (x : T) (y : 𝔰.G₁) ↦ F (s * g x * y) i.1 * conj (W (t x * y) i.2) := by
  intro φ C hφ hC
  have hA_meas : MeasurableSet A := hA.measurableSet
  have hψ : Integrable (A.indicator φ) := (volume.integrableOn_of_bounded hA.measure_ne_top
    hφ.aestronglyMeasurable (.of_forall hC)).integrable_indicator hA_meas
  let β (j : I) (y : 𝔰.G₁) : ℂ := A.indicator φ y * star (W y j)
  have hβ_meas (j : I) : Measurable (β j) :=
    (hφ.indicator hA_meas).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ j).comp W.continuous)).measurable
  have hβ (j : I) : Integrable (β j) := hψ.mul_of_top_left (hW.memLp_top.eval_piLp j).star
  have h_columns (x : T) :
      ∑ i : I × I, ‖∫ y in A, φ y * (F (s * g x * y) i.1 * star (W (t x * y) i.2))‖ₑ ^ 2 =
        ∑ j, ‖∫ y, β j y • F (g x * y)‖ₑ ^ 2 := by
    simp only [← integral_indicator hA_meas, Set.indicator_mul_left]
    exact sum_enorm_sq_integral_mul_star₂ hF hW hψ hs (ht x) (g x)
  have h_column (j : I) :
      ∫⁻ x in S, ‖∫ y, β j y • F (g x * y)‖ₑ ^ 2 ∂μ ≤ K * ∫⁻ y, ‖β j y‖ₑ ^ 2 :=
    h_bound (β j) (hβ_meas j) (hβ j) fun y hy ↦
      Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hy)
  have h_dens_meas : Measurable fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 :=
    (measurable_one.indicator hA_meas).mul
      ((continuous_eNorm.comp W.continuous).measurable.pow_const 2)
  have h_weight : ∑ j, ∫⁻ y, ‖β j y‖ₑ ^ 2 =
      ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂volume.withDensity fun y ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2 := by
    rw [← lintegral_finsetSum' _ fun j _ ↦ (hβ j).aestronglyMeasurable.eNorm.pow_const 2,
      lintegral_withDensity_eq_lintegral_mul _ h_dens_meas (hφ.eNorm.pow_const 2)]
    refine lintegral_congr fun y ↦ ?_
    simp only [β, eNorm_mul, mul_pow, Complex.star_def, RCLike.eNorm_conj, ← mul_sum,
      ← euclidean_enorm_sq_eq_sum, Pi.mul_apply]
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
      exact mul_comm _ _
    · simp only [Set.indicator_of_notMem hy, eNorm_zero, zero_pow two_ne_zero, zero_mul]
  have h_col_meas (j : I) : Measurable fun x : T ↦ ‖∫ y : 𝔰.G₁, β j y • F (g x * y)‖ₑ ^ 2 :=
    (continuous_eNorm.measurable.comp <| New.measurable_integral <|
      ((hβ_meas j).comp measurable_snd).smul <|
        F.continuous.measurable.comp
          ((hg.comp measurable_fst).mul measurable_snd)).pow_const 2
  calc ∫⁻ x, ∑ i : I × I, ‖∫ y in A, φ y * (F (s * g x * y) i.1 * star (W (t x * y) i.2))‖ₑ ^ 2
        ∂μ[|S]
      = (μ S)⁻¹ * ∑ j : I, ∫⁻ x in S, ‖∫ y, β j y • F (g x * y)‖ₑ ^ 2 ∂μ := by
        rw [lintegral_congr h_columns, ProbabilityTheory.cond, lintegral_smul_measure,
          smul_eq_mul, lintegral_finsetSum _ fun j _ ↦ h_col_meas j]
    _ ≤ (μ S)⁻¹ * ∑ j : I, (K * ∫⁻ y, ‖β j y‖ₑ ^ 2) :=
        mul_le_mul' le_rfl (sum_le_sum fun j _ ↦ h_column j)
    _ = ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂(((μ S)⁻¹ * K) •
          volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖W y‖ₑ ^ 2) := by
        rw [← mul_sum, h_weight, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]

namespace BesselSystem

variable {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f)

/-- The cut function `ψ · W` of a kernel piece `ψ`, with `W = X.besselFn .full`. -/
def pieceFn (ψ : C(𝔰.G₁, ℝ)) : C(𝔰.G₁, EuclideanSpace ℂ X.Index) :=
  ⟨fun g ↦ (ψ g : ℂ) • X.besselFn .full g,
    (Complex.continuous_ofReal.comp ψ.continuous).smul (X.besselFn .full).continuous⟩

lemma pieceFn_apply (ψ : C(𝔰.G₁, ℝ)) (g : 𝔰.G₁) :
    X.pieceFn ψ g = (ψ g : ℂ) • X.besselFn .full g := rfl

/-- A cut piece `ψ` that is left invariant under `besselS` and bounded makes `ψ · W` a Bessel
function of the type of `W`. -/
lemma isBesselFunction_pieceFn {ψ : C(𝔰.G₁, ℝ)} (hψ_inv : besselS.FixesLeft ψ)
    (hψ_le : ∀ g, |ψ g| ≤ 1) : IsBesselFunction X.rep (X.pieceFn ψ) := by
  have hW : IsBesselFunction X.rep (X.besselFn .full) := X.isCutPair.isBesselFunction .full
  obtain ⟨M, hM⟩ := hW.bounded
  refine
    { stronglyMeasurable := (X.pieceFn ψ).continuous.stronglyMeasurable
      bounded := ⟨M, fun y ↦ ?_⟩
      map_unipotent_mul := fun n hn y ↦ ?_
      map_unitary_mul := fun h y ↦ ?_ }
  · rw [pieceFn_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (hψ_le y) (hM y) (norm_nonneg _) zero_le_one).trans_eq (one_mul M)
  · have hn' : n ∈ besselS := mem_besselS.2 ⟨n, hn, 1, one_mem _, (mul_one n).symm⟩
    rw [pieceFn_apply, pieceFn_apply, hψ_inv n hn' y, hW.map_unipotent_mul n hn y, smul_comm]
  · rw [pieceFn_apply, pieceFn_apply, hψ_inv _ (𝔰.embedH_mem_besselS h) y,
      hW.map_unitary_mul h y, map_smul]

/-- **Theorem B for one cell** (cell form of
the paper argument): let the cut piece `ψ` be left `besselS`-invariant with `|ψ| ≤ 1`,
let `γ t x = s · γ_Z · k_x` with `s ∈ besselS` and `t x` in the fixer, let `𝔅` be a measurable set of
fixer factors of finite positive `fixerMeasure c`-measure, and let the column bound hold for
`F = ψ W` at the section: `∫_𝔅 ‖∫ β(y) F(γ_Z k_x y)‖² ≤ K ∫ |β|²` for `β` supported in the compact
`A` (the output of Theorem A, `New.RealPlace.lintegral_lift_integral_le`, with `σ 0 = γ_Z`). With
capture on the cell, this is `IsCutCellBound` with `m = μ[|𝔅]` and
`ν = (μ 𝔅)⁻¹ K · 1_A ‖W‖² dvol`. -/
theorem isCutCellBound_of_columns {ψ : C(𝔰.G₁, ℝ)} (hψ_inv : besselS.FixesLeft ψ)
    (hψ_le : ∀ g, |ψ g| ≤ 1) {γ s : 𝔰.G₁} {Z : 𝔰.FrameMatrix} (hs : s ∈ besselS)
    {t : 𝔰.FixerFactors → 𝔰.G₁} (ht_meas : Measurable t) (ht : ∀ x, t x ∈ besselFixer)
    (h_shift : ∀ x, γ * t x = s * (gramSection Z * 𝔰.fixerShift x))
    {ρ c : ℝ} {τ A : Set 𝔰.G₁} (hA : IsCompact A) {𝔅 : Set 𝔰.FixerFactors}
    (h𝔅0 : 𝔰.fixerMeasure c 𝔅 ≠ 0) (h𝔅top : 𝔰.fixerMeasure c 𝔅 ≠ ∞) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h_bound : ∀ β : 𝔰.G₁ → ℂ, Measurable β → Integrable β → Function.support β ⊆ A →
      ∫⁻ x in 𝔅, ‖∫ y : 𝔰.G₁, β y • X.pieceFn ψ (gramSection Z * 𝔰.fixerShift x * y)‖ₑ ^ 2
        ∂𝔰.fixerMeasure c ≤ K * ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2)
    (h_capture : ∀ᵐ x ∂(𝔰.fixerMeasure c)[|𝔅], ∀ z ∈ frameBox ρ,
      besselLength (γ * t x * z) ≤ ρ → ψ (γ * t x * z) ≠ 0 → z ∈ τ → z ∈ A) :
    X.IsCutCellBound ψ γ ρ τ A
      (((𝔰.fixerMeasure c 𝔅)⁻¹ * K) •
        volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2)
      ((𝔰.fixerMeasure c)[|𝔅]) t where
  isCompact := hA
  measurable := ht_meas
  mem_besselFixer := ht
  isProbabilityMeasure := cond_isProbabilityMeasure_of_finite h𝔅0 h𝔅top
  isFiniteMeasure := by
    have hW : IsBesselFunction X.rep (X.besselFn .full) := X.isCutPair.isBesselFunction .full
    obtain ⟨M, hM⟩ := hW.bounded
    have h_lt : (∫⁻ y, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2) < ∞ := by
      calc (∫⁻ y, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2)
          ≤ ∫⁻ y, A.indicator (fun _ ↦ ENNReal.ofReal M ^ 2) y := by
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ A
            · simp only [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
              gcongr
              rw [← ofReal_norm]
              exact ofReal_le_ofReal (hM y)
            · simp [Set.indicator_of_notMem hy]
        _ = ENNReal.ofReal M ^ 2 * volume A := lintegral_indicator_const hA.measurableSet _
        _ < ∞ := mul_lt_top (pow_lt_top ofReal_lt_top) hA.measure_lt_top
    have : IsFiniteMeasure (volume.withDensity fun y : 𝔰.G₁ ↦
        A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2) := isFiniteMeasure_withDensity h_lt.ne
    exact Measure.smul_finite _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 h𝔅0) hK)
  isL2Contraction := by
    have hW : IsBesselFunction X.rep (X.besselFn .full) := X.isCutPair.isBesselFunction .full
    have hg : Measurable fun x : 𝔰.FixerFactors ↦ gramSection Z * 𝔰.fixerShift x :=
      measurable_const.mul 𝔰.measurable_fixerShift
    have := isL2Contraction_of_columns₂ (X.isBesselFunction_pieceFn hψ_inv hψ_le) hW hA hs
      (fun x ↦ mem_besselS_of_mem_besselFixer (ht x)) hg h_bound
    convert this using 3 with i x
    funext z
    rw [← h_shift x, pieceFn_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
  ae_mem := h_capture

end BesselSystem

end TheoremB

/-! ## Lemma A2: unfolding with per-entry radii -/

section LemmaA2

open MeasureTheory RealPlace Subgroup

variable {𝔰 : Shape}

/-- The box of upper entries with radius `R a b` at the entry `(a, b)` has volume `∏ π R_{ab}²`. -/
lemma volume_upperEntries_pi_closedBall {j : ℕ} {R : Fin j → Fin j → ℝ} (hR : ∀ a b, 0 ≤ R a b) :
    volume (Set.pi ⊤ fun p : {p : Fin j × Fin j // p.1 < p.2} ↦
        Metric.closedBall (0 : ℂ) (R p.1.1 p.1.2)) =
      ENNReal.ofReal (∏ p : {p : Fin j × Fin j // p.1 < p.2}, Real.pi * R p.1.1 p.1.2 ^ 2) := by
  rw [Set.top_eq_univ, volume_pi_pi, ENNReal.ofReal_prod_of_nonneg fun p _ ↦ by
    have := hR p.1.1 p.1.2; positivity]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (hR _ _),
    mul_comm, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- **Lemma A2**: `New.lintegral_besselU_le_of_frameMatrix_le`
with a radius `R a b ≥ 0` for each entry `a < b` of the frame matrix, and constant `∏ π R_{ab}²`. -/
lemma lintegral_besselU_le_of_frameMatrix_le' {φ : 𝔰.G₁ → ENNReal} {K : ENNReal}
    {R : Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → ℝ} (hφ : Measurable φ)
    (hK : ∀ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0, φ (u * y) ∂𝔰.besselHaar₀ ≤ K)
    (hR0 : ∀ a b, 0 ≤ R a b)
    (hR : ∀ y : 𝔰.G₁, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → ∀ a b : Fin (𝔰.ϱ + 1), a < b →
      ‖frameMatrix s a b‖ ≤ R a b) (y : 𝔰.G₁) :
    ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) ∂𝔰.besselHaar ≤
      K * ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
        Real.pi * R p.1.1 p.1.2 ^ 2) := by
  let box : Set (UpperEntries 𝔰.n) := .pi ⊤ fun p ↦ Metric.closedBall 0 (R p.1.1 p.1.2)
  by_cases! hφy : ∀ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) = 0
  · rw [lintegral_congr hφy, lintegral_zero]
    exact zero_le
  obtain ⟨u₀, hu₀⟩ := hφy
  have h_zero (x : UpperEntries 𝔰.n) (hx : x ∉ box) (u : (𝔰.middleGram (1 : ℂ)).besselU0) :
      φ (u * (liftUnitriangular x * (u₀ * y))) = 0 := by
    refine by_contra fun hu ↦ hx fun ⟨(a, b), hab⟩ _ ↦ ?_
    obtain ⟨hu_mem, hu_frame⟩ := mem_besselU0_iff.1 u.prop
    have h_entry : ‖frameMatrix (u * liftUnitriangular x : 𝔰.G₁) a b‖ ≤ R a b :=
      hR _ hu₀ _ (mul_mem hu_mem (liftUnitriangular_mem_besselU x)) (by rwa [mul_assoc]) a b hab
    have h_frame : frameMatrix (u * liftUnitriangular x : 𝔰.G₁) = unitriangularMatrix x := by
      simp [frameMatrix_mul, liftUnitriangular_mem_besselU, hu_frame]
    simpa [h_frame, unitriangularMatrix, hab] using h_entry
  calc
    _ = ∫⁻ x, ∫⁻ u, φ (u.val * (liftUnitriangular x * (u₀.val * y))) ∂𝔰.besselHaar₀ := by
      let coords (p : UpperEntries 𝔰.n × (𝔰.middleGram (1 : ℂ)).besselU0) :
          (𝔰.middleGram (1 : ℂ)).besselU :=
        ⟨p.2.val * liftUnitriangular p.1,
          mul_mem p.2.property.1 (liftUnitriangular_mem_besselU p.1)⟩
      have h_map : Continuous coords :=
        ((continuous_subtypeVal.comp continuous_snd).mul
          (continuous_liftUnitriangular.comp continuous_fst)).subtype_mk _
      have h_fn : Measurable fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
          φ ((u * u₀ : (𝔰.middleGram (1 : ℂ)).besselU).val * y) :=
        hφ.comp ((continuous_subtypeVal.mul continuous_const).mul continuous_const).measurable
      have h_comp : AEMeasurable (fun p ↦ φ ((coords p * u₀).val * y))
          (volume.prod 𝔰.besselHaar₀) :=
        (h_fn.comp h_map.measurable).aemeasurable
      rw [← lintegral_mul_right_eq_self _ u₀, Shape.besselHaar,
        lintegral_map h_fn h_map.measurable, lintegral_prod _ h_comp]
      simp only [coords, Subgroup.coe_mul, mul_assoc]
    _ = ∫⁻ x in box, ∫⁻ u, φ (u.val * (liftUnitriangular x * (u₀.val * y))) ∂𝔰.besselHaar₀ :=
      (setLIntegral_eq_of_support_subset <|
        Function.support_subset_iff'.2 fun x hx ↦
          (lintegral_congr (h_zero x hx)).trans lintegral_zero).symm
    _ ≤ K * volume box := by grw [hK, setLIntegral_const]
    _ = _ := by rw [volume_upperEntries_pi_closedBall hR0]

/-- **Lemma A2, unfolded** (`New.lintegral_mul_le_of_frameMatrix_le` with per-entry radii): for
`w ≥ 0` left `besselS`-invariant, `∫ φ w ≤ K ∏_{a<b} π R_{ab}² ∫_{𝖴∖G₁} w`. -/
lemma lintegral_mul_le_of_frameMatrix_le' {w φ : 𝔰.G₁ → ENNReal} {K : ENNReal}
    {R : Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → ℝ} (hw : Measurable w) (hφ : Measurable φ)
    (hw_inv : besselS.FixesLeft w)
    (hK : ∀ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0, φ (u * y) ∂𝔰.besselHaar₀ ≤ K)
    (hR0 : ∀ a b, 0 ≤ R a b)
    (hR : ∀ y : 𝔰.G₁, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → ∀ a b : Fin (𝔰.ϱ + 1), a < b →
      ‖frameMatrix s a b‖ ≤ R a b) :
    ∫⁻ y : 𝔰.G₁, φ y * w y ≤
      K * ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
        Real.pi * R p.1.1 p.1.2 ^ 2) * ∫⁻ y : 𝔰.G₁, w y ∂besselQuotMeasure := by
  have : MeasurableSMul₂ (𝔰.middleGram (1 : ℂ)).besselU 𝔰.G₁ :=
    ⟨((continuous_subtypeVal.comp continuous_fst).mul continuous_snd).measurable⟩
  have : SMulInvariantMeasure (𝔰.middleGram (1 : ℂ)).besselU 𝔰.G₁ volume :=
    ⟨fun c s _ ↦ measure_preimage_mul volume c.val s⟩
  calc _ = ∫⁻ y, ∫⁻ u, φ (u • y) * w (u • y) ∂𝔰.besselHaar ∂besselQuotMeasure :=
      (lintegral_orbitMeasure_lintegral (hφ.mul hw)).symm
    _ = ∫⁻ y, (∫⁻ u, φ (u.val * y) ∂𝔰.besselHaar) * w y ∂besselQuotMeasure := by
      refine lintegral_congr fun y ↦ ?_
      have h_meas : Measurable fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦ φ (u.val * y) :=
        hφ.comp (continuous_subtypeVal.mul continuous_const).measurable
      rw [← lintegral_mul_const _ h_meas]
      refine lintegral_congr fun u ↦ ?_
      rw [smul_def, smul_eq_mul,
        hw_inv u.val (mem_besselS.2 ⟨u.val, u.prop, 1, one_mem _, (mul_one _).symm⟩)]
    _ ≤ _ := by
      grw [lintegral_besselU_le_of_frameMatrix_le' hφ hK hR0 hR, lintegral_const_mul _ hw]

/-- Copy of the private `New.RealPlace.lintegral_fixerHaar_indicator_mul` (`SobolevBound.lean`). -/
private lemma lintegral_fixerHaar_indicator_mul'
    {Q : Set 𝔰.FrameMatrix} {χ : 𝔰.G₁ → ENNReal} (χ_meas : Measurable χ)
    (hχQ : Measurable ((realFrameGram ⁻¹' Q).indicator χ))
    (χ_orbit : ∀ γ, ∫⁻ u, χ (u.val * γ) ∂𝔰.besselHaar₀ = 1) {w : 𝔰.G₁ → ENNReal}
    (hw : Measurable w) (hw_inv : besselS.FixesLeft w) {Z : 𝔰.FrameMatrix} (hZ : Z ∈ Q)
    (hZ_cell : Z ∈ 𝔰.openCell) {r : 𝔰.G₁} (hr : r ∈ besselFixer) :
    ∫⁻ s, (realFrameGram ⁻¹' Q).indicator χ (s * gramSection Z * r) *
        w (s * gramSection Z * r) ∂fixerHaar 𝔰 = w (gramSection Z * r) := by
  classical
  have h_fiber {s : 𝔰.G₁} (hs : s ∈ besselFixer) :
      (realFrameGram ⁻¹' Q).indicator χ (s * gramSection Z * r) * w (s * gramSection Z * r) =
        χ (s * gramSection Z * r) * w (gramSection Z * r) := by
    have h_gram : realFrameGram (s * gramSection Z * r) = Z := by
      simp [(realFrameGram_mul_of_mem_besselFixer _ hr).2,
        (realFrameGram_mul_of_mem_besselFixer _ hs).1, realFrameGram_gramSection hZ_cell]
    simp only [Set.indicator, Set.mem_preimage, h_gram, ite_eq_left hZ]
    rw [mul_assoc s, hw_inv _ (mem_besselS_of_mem_besselFixer hs)]
  have h_f : Measurable fun s : 𝔰.G₁ ↦
      (realFrameGram ⁻¹' Q).indicator χ (s * gramSection Z * r) * w (s * gramSection Z * r) :=
    (hχQ.mul hw).comp ((measurable_id.mul_const _).mul_const _)
  rw [lintegral_fixerHaar h_f]
  simp_rw [h_fiber (mul_embedH_mem_besselFixer (Subtype.prop _) _)]
  refine (lintegral_congr fun h ↦ ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have h_χ : Measurable fun u : (𝔰.middleGram (1 : ℂ)).besselU0 ↦
      χ (u.val * (embedH h * (gramSection Z * r))) :=
    χ_meas.comp (continuous_subtypeVal.mul continuous_const).measurable
  simp_rw [mul_assoc]
  rw [lintegral_mul_const _ h_χ, χ_orbit, one_mul]

/-- **Lemma A2 at the section** (`New.RealPlace.lintegral_lintegral_gramSection_le` with per-entry
radii): let `Q ⊆ openCell` be measurable with
`c ≤ 𝗀` on `Q`, and let every upper unitriangular `M` with `Y = Mᴴ Y'` for `Y, Y' ∈ Q` have
`‖M a b‖ ≤ R a b` for `a < b`. Then for `w ≥ 0` left `besselS`-invariant,
`∫_Q ∫ w(γ_Z k_ω) dμ_c(ω) dZ ≤ ∏_{a<b} π R_{ab}² · ∫_{𝖴∖G₁} w`. -/
lemma lintegral_lintegral_gramSection_le' {c : ℝ} (hc : 0 < c) {Q : Set 𝔰.FrameMatrix}
    (hQ : MeasurableSet Q) (hQ_cell : Q ⊆ 𝔰.openCell) (h_disc : ∀ Z ∈ Q, c ≤ gramDiscReal Z)
    {R : Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → ℝ} (hR0 : ∀ a b, 0 ≤ R a b)
    (hR : ∀ Y ∈ Q, ∀ Y' ∈ Q, ∀ M : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ,
      (∀ a b, b ≤ a → M a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) a b) →
      Y = Mᴴ * Y' → ∀ a b, a < b → ‖M a b‖ ≤ R a b)
    {w : 𝔰.G₁ → ENNReal} (hw : Measurable w) (hw_inv : besselS.FixesLeft w) :
    ∫⁻ Z : 𝔰.FrameMatrix in Q, ∫⁻ ω, w (gramSection Z * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c ≤
      ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
        Real.pi * R p.1.1 p.1.2 ^ 2) * ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure := by
  classical
  obtain ⟨χ, χ_meas, χ_orbit⟩ : ∃ χ : 𝔰.G₁ → ENNReal,
      Measurable χ ∧ ∀ γ, ∫⁻ u, χ (u.val * γ) ∂𝔰.besselHaar₀ = 1 := isUnimodularHaar_besselHaar₀.out
  let χQ : 𝔰.G₁ → ENNReal := (realFrameGram ⁻¹' Q).indicator χ
  have χQ_meas : Measurable χQ := χ_meas.indicator (hQ.preimage (by fun_prop [frameGram]))
  have χQ_orbit (y : 𝔰.G₁) : ∫⁻ u, χQ (u.val * y) ∂𝔰.besselHaar₀ ≤ 1 :=
    (lintegral_mono fun u ↦ Set.indicator_le_self _ χ _).trans_eq (χ_orbit y)
  have χQ_mem (y : 𝔰.G₁) (hy : χQ y ≠ 0) : realFrameGram y ∈ Q :=
    Set.mem_preimage.1 (Set.mem_of_indicator_ne_zero hy)
  have unfolding : ∫⁻ γ, χQ γ * w γ ≤
      1 * ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
        Real.pi * R p.1.1 p.1.2 ^ 2) * ∫⁻ γ, w γ ∂besselQuotMeasure :=
    lintegral_mul_le_of_frameMatrix_le' hw χQ_meas hw_inv χQ_orbit hR0 fun y hy s hs hsy a b hab ↦
      hR _ (χQ_mem y hy) _ (χQ_mem _ hsy) (frameMatrix s)
        (fun a b hba ↦ frameMatrix_unitriangular hs a b hba)
        (realFrameGram_eq_frameMatrix_mul y hs) a b hab
  let J (Z : 𝔰.FrameMatrix) : ENNReal := .ofReal (𝔰.openCellConst * gramDiscReal Z ^ (𝔰.k - 1)) *
    ∫⁻ s', ∫⁻ s, χQ (s' * gramSection Z * s) * w (s' * gramSection Z * s)
      ∂fixerHaar 𝔰 ∂fixerHaar 𝔰
  have h_xw : Measurable fun γ : 𝔰.G₁ ↦ χQ γ * w γ := χQ_meas.mul hw
  have le_J (Z : 𝔰.FrameMatrix) (hZ : Z ∈ Q) :
      ∫⁻ ω, w (gramSection Z * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c ≤ J Z := by
    have h_orbit {r : 𝔰.G₁} (hr : r ∈ besselFixer) :
        ∫⁻ s, χQ (s * gramSection Z * r) * w (s * gramSection Z * r) ∂fixerHaar 𝔰 =
          w (gramSection Z * r) :=
      lintegral_fixerHaar_indicator_mul' χ_meas χQ_meas χ_orbit hw hw_inv hZ (hQ_cell hZ) hr
    unfold J
    have h_prod_meas : Measurable fun p : 𝔰.G₁ × 𝔰.G₁ ↦
        χQ (p.1 * gramSection Z * p.2) * w (p.1 * gramSection Z * p.2) :=
      h_xw.comp ((measurable_fst.mul_const _).mul measurable_snd)
    have h_r : Measurable fun r : 𝔰.G₁ ↦
        ∫⁻ s, χQ (s * gramSection Z * r) * w (s * gramSection Z * r) ∂fixerHaar 𝔰 :=
      (h_prod_meas.comp measurable_swap).lintegral_prod_right'
    rw [lintegral_lintegral_swap h_prod_meas.aemeasurable, lintegral_fixerHaar_eq_inv h_r]
    simp_rw [h_orbit (inv_mem (mul_embedH_mem_besselFixer (Subtype.prop _) _))]
    grw [Shape.fixerMeasure, lintegral_smul_measure, smul_eq_mul, ← h_disc Z hZ, lintegral_prod_le]
    exact 𝔰.openCellConst_pos.le
  calc _ ≤ ∫⁻ Z in Q, J Z := setLIntegral_mono' hQ le_J
    _ ≤ ∫⁻ Z in 𝔰.openCell, J Z := lintegral_mono_set hQ_cell
    _ ≤ ∫⁻ γ, χQ γ * w γ := lintegral_gramSection_le (f := fun γ ↦ χQ γ * w γ) h_xw
    _ ≤ _ := by rwa [one_mul] at unfolding

/-- **(H-box) from a chart**: for the lift
`σ x = γ_{Y x}` along a measurable chart `Y` whose image measure of the box is at most `J` times
Lebesgue measure on `Q` (the Jacobian row, `J = |det Z|^{-2n}` for `Y x = Z (1 + E x)`), (H-box)
holds with `𝔳 = J ∏_{a<b} π R_{ab}²` (the unfolding-volume row). -/
lemma hBox_of_chart {c : ℝ} (hc : 0 < c) {Q : Set 𝔰.FrameMatrix}
    (hQ : MeasurableSet Q) (hQ_cell : Q ⊆ 𝔰.openCell) (h_disc : ∀ Z ∈ Q, c ≤ gramDiscReal Z)
    {R : Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → ℝ} (hR0 : ∀ a b, 0 ≤ R a b)
    (hR : ∀ Y ∈ Q, ∀ Y' ∈ Q, ∀ M : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ,
      (∀ a b, b ≤ a → M a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) a b) →
      Y = Mᴴ * Y' → ∀ a b, a < b → ‖M a b‖ ≤ R a b)
    {box : Set (𝔰.FrameCoord → ℝ)} {Y : (𝔰.FrameCoord → ℝ) → 𝔰.FrameMatrix} (hY : Measurable Y)
    {J : ENNReal} (h_map : (volume.restrict box).map Y ≤ J • volume.restrict Q)
    {𝔅 : Set 𝔰.FixerFactors} (w : 𝔰.G₁ → ENNReal) (hw : Measurable w)
    (hw_inv : besselS.FixesLeft w) :
    ∫⁻ x in box, ∫⁻ ω in 𝔅, w (gramSection (Y x) * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c ≤
      J * ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
        Real.pi * R p.1.1 p.1.2 ^ 2) * ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure := by
  let F (Z : 𝔰.FrameMatrix) : ENNReal := ∫⁻ ω, w (gramSection Z * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c
  have hF : Measurable F :=
    (hw.comp ((measurable_gramSection.comp measurable_fst).mul
      (𝔰.measurable_fixerShift.comp measurable_snd))).lintegral_prod_right'
  calc _ ≤ ∫⁻ x in box, F (Y x) := lintegral_mono fun x ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ Z, F Z ∂(volume.restrict box).map Y := (lintegral_map hF hY).symm
    _ ≤ ∫⁻ Z, F Z ∂(J • volume.restrict Q) := lintegral_mono' h_map le_rfl
    _ = J * ∫⁻ Z in Q, F Z := by rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact lintegral_lintegral_gramSection_le' hc hQ hQ_cell h_disc hR0 hR hw hw_inv

end LemmaA2

end New
