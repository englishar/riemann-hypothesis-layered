module

import Aesop.BuiltinRules
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
public import Strip.Lib.General.Measure.IntegralOperators
public import Strip.New.Spanning.Bessel.OpenCellBound

set_option autoImplicit false

/-!
# The averaged Theorem C and Theorem B″ (track B of the 3/4 port)

(Theorem B″, the cost as a nuclear norm);
(box-integrated classes: a finite index set of classes,
an exact partition) (the outer piece needs a remainder slot with
no cell) (the classes `χ_{Λ,σ}`, signed and not Fix-invariant).

Contents.
* `New.AvgC.lintegral_enorm_integral_sep_le`: the analytic core of Theorem B″ (steps 5–7: Fubini in the
  separation, Cauchy–Schwarz against the shift measure, the `L²` contraction applied to the weight
  `w · q ξ`), for an abstract `New.IsL2Contraction`.
* `New.AvgC.lintegral_pi_prod_eq`: Tonelli for a product of functions of one coordinate each.
* `New.BesselSystem.IsSeparatedCellBound`: one class of one cell: a signed weight `χ` in the slice
  variable, capture where `χ (t x z) ≠ 0`, a separation `χ (t x z) = ∫ p ξ x · q ξ z dλ`.
* `New.BesselSystem.sepCost`: the cost `∫ ‖p ξ‖_{L²(m)} ‖q ξ‖_{L²(ν)} dλ` (Theorem B″).
* `New.BesselSystem.SeparatedCellCover`: kernel pieces with a remainder piece `out` (no cell), each cell
  piece split into finitely many classes with signed weights summing to `1`, `∑ |χ| ≤ Λ`.
* **Averaged Theorem C**: `New.BesselSystem.eNorm_integral_piKernel_cut_le_of_separatedCellCover`.
* **Theorem B″ from Theorem A**: `New.BesselSystem.isSeparatedCellBound_of_columns`,
  `New.BesselSystem.isSeparatedCellBound_of_lift`, and the cost in Haar form `sepCost_theoremB`.
* The restated slice-mass hypothesis `New.Strip34.SliceMassAvgHypothesis` and its consumers.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ComplexConjugate ProbabilityTheory

namespace New

namespace AvgC

/-! ### Tonelli for products of one-coordinate functions -/

theorem lintegral_fin_nat_prod_eq {n : ℕ} {E : Fin n → Type*} {mE : ∀ i, MeasurableSpace (E i)}
    {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)] {f : (i : Fin n) → E i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul,
        Measure.pi_univ]
  | succ n ih =>
      have hpm := measurePreserving_piFinSuccAbove μ 0
      have key : (fun x : (i : Fin (n + 1)) → E i ↦ ∏ i, f i (x i)) =
          (fun b : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)) ↦
            f 0 b.1 * ∏ j, f (Fin.succAbove 0 j) (b.2 j)) ∘ (MeasurableEquiv.piFinSuccAbove E 0) := by
        funext x
        rw [Function.comp_apply, Fin.prod_univ_succAbove _ 0]
        rfl
      rw [key]
      refine (hpm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
        (fun b ↦ f 0 b.1 * ∏ j, f (Fin.succAbove 0 j) (b.2 j))).trans ?_
      refine (lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun j ↦ μ (Fin.succAbove 0 j))
        (f := f 0) (g := fun y : (j : Fin n) → E (Fin.succAbove 0 j) ↦
          ∏ j, f (Fin.succAbove 0 j) (y j)) (hf 0).aemeasurable
        (Finset.measurable_prod _ fun j _ ↦ (hf _).comp (measurable_pi_apply j)).aemeasurable).trans ?_
      rw [ih (fun j ↦ hf _), Fin.prod_univ_succAbove (fun i ↦ ∫⁻ x, f i x ∂μ i) 0]

/-- **Tonelli for products**: `∫⁻ ∏_v f_v(x_v) d(⊗ μ_v) = ∏_v ∫⁻ f_v dμ_v`. -/
theorem lintegral_pi_prod_eq {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_prod_eq fun i ↦ hf (e i)

/-! ### The analytic core of Theorem B″ -/

variable {X Y Ξ I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ξ] [Fintype I]

/-- The vector `(∫ w · χ · k_i dμ)_i` of the main term at the shift `x`, with `χ = ∫ p q dλ`. -/
def mainVec (μ : Measure Y) (lam : Measure Ξ) (k : I → X → Y → ℂ) (w : Y → ℂ) (p : Ξ → X → ℂ)
    (q : Ξ → Y → ℂ) (x : X) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 fun i ↦ ∫ y, w y * (∫ ξ, p ξ x * q ξ y ∂lam) * k i x y ∂μ

/-- The cost of a separation against the weight `w`: `∫ ‖p ξ‖_{L²(m)} ‖q ξ · w‖_{L²(n)} dλ`. -/
def sepCostW (m : Measure X) (n : Measure Y) (lam : Measure Ξ) (p : Ξ → X → ℂ) (q : Ξ → Y → ℂ)
    (w : Y → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ, (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) *
    (∫⁻ y, ‖q ξ y‖ₑ ^ 2 * ‖w y‖ₑ ^ 2 ∂n) ^ (1 / 2 : ℝ) ∂lam

lemma enorm_toLp_eq {u : I → ℂ} :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ I)‖ₑ = (∑ i, ‖u i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← RealPlace.euclidean_enorm_sq_eq_sum, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **Theorem B″, steps 5–7**, abstract form: for an `L²`
contraction `k` (`New.IsL2Contraction m μ n k`) and a separated weight `χ(x, y) = ∫ p(ξ, x) q(ξ, y) dλ`,
the mean over `m` of the norm of `∫ w(y) χ(x, y) k(x, y) dμ(y)` is at most
`∫ ‖p ξ‖_{L²(m)} (∫ |q ξ|² |w|² dn)^{1/2} dλ`. -/
theorem lintegral_enorm_mainVec_le {m : Measure X} {μ n : Measure Y} {lam : Measure Ξ} [SFinite m]
    [SFinite μ] [SFinite lam] {k : I → X → Y → ℂ} (hk : ∀ i, Measurable ↿(k i))
    (hk_int : ∀ i x, Integrable (k i x) μ) (hL2 : IsL2Contraction m μ n k) {w : Y → ℂ}
    (hw : Measurable w) {Cw : ℝ} (hw_bdd : ∀ y, ‖w y‖ ≤ Cw) {p : Ξ → X → ℂ} {q : Ξ → Y → ℂ}
    (hp : Measurable ↿p) (hq : Measurable ↿q) {Cq : ℝ} (hq_bdd : ∀ ξ y, ‖q ξ y‖ ≤ Cq)
    (hp_int : ∀ᵐ x ∂m, Integrable (fun ξ ↦ p ξ x) lam) :
    ∫⁻ x, ‖mainVec μ lam k w p q x‖ₑ ∂m ≤ sepCostW m n lam p q w := by
  -- `J ξ x i = ∫ w q_ξ k_i`.
  obtain ⟨J, hJ⟩ : ∃ J : Ξ → X → I → ℂ, ∀ ξ x i, J ξ x i = ∫ y, (w y * q ξ y) * k i x y ∂μ :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hJ_meas (i : I) : Measurable fun z : Ξ × X ↦ J z.1 z.2 i := by
    simp_rw [hJ]
    refine New.measurable_integral (f := fun (z : Ξ × X) (y : Y) ↦ (w y * q z.1 y) * k i z.2 y) ?_
    exact ((hw.comp (measurable_snd)).mul (hq.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))).mul ((hk i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨Jv, hJv⟩ : ∃ Jv : Ξ → X → EuclideanSpace ℂ I,
      ∀ ξ x, Jv ξ x = WithLp.toLp 2 fun i ↦ J ξ x i := ⟨_, fun _ _ ↦ rfl⟩
  have hJv_enorm (ξ : Ξ) (x : X) : ‖Jv ξ x‖ₑ = (∑ i, ‖J ξ x i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [hJv]; exact enorm_toLp_eq
  have hJv_meas : Measurable fun z : Ξ × X ↦ ‖Jv z.1 z.2‖ₑ := by
    simp_rw [hJv_enorm]
    exact (Finset.measurable_sum _ fun i _ ↦ ((hJ_meas i).eNorm).pow_const 2).pow_const _
  have hG_meas : Measurable fun z : X × Ξ ↦ ‖p z.2 z.1‖ₑ * ‖Jv z.2 z.1‖ₑ := by
    have h1 : Measurable fun z : X × Ξ ↦ ‖p z.2 z.1‖ₑ :=
      (hp.comp (measurable_snd.prodMk measurable_fst)).eNorm
    have h2 : Measurable fun z : X × Ξ ↦ ‖Jv z.2 z.1‖ₑ := by
      simp_rw [hJv_enorm]
      exact (Finset.measurable_sum _ fun i _ ↦ (((hJ_meas i).comp
        (measurable_snd.prodMk measurable_fst)).eNorm).pow_const 2).pow_const _
    exact h1.mul h2
  have hpξ (ξ : Ξ) : Measurable fun x ↦ ‖p ξ x‖ₑ :=
    (hp.comp (measurable_const.prodMk measurable_id)).eNorm
  have hJξ (ξ : Ξ) : Measurable fun x ↦ ‖Jv ξ x‖ₑ := by
    simp_rw [hJv_enorm]
    exact (Finset.measurable_sum _ fun i _ ↦ (((hJ_meas i).comp
      (measurable_const.prodMk measurable_id)).eNorm).pow_const 2).pow_const _
  -- Bound on `J` in `ξ`, for fixed `x`.
  have hJ_le (ξ : Ξ) (x : X) (i : I) : ‖J ξ x i‖ ≤ ∫ y, Cw * Cq * ‖k i x y‖ ∂μ := by
    rw [hJ]
    refine norm_integral_le_of_norm_le ((hk_int i x).norm.const_mul _) (.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul]
    have hCw : 0 ≤ Cw := (norm_nonneg _).trans (hw_bdd y)
    gcongr
    · exact hw_bdd y
    · exact hq_bdd ξ y
  -- Step A: Minkowski in the separation variable, at a good shift.
  have h_stepA : ∀ᵐ x ∂m, ‖mainVec μ lam k w p q x‖ₑ ≤ ∫⁻ ξ, ‖p ξ x‖ₑ * ‖Jv ξ x‖ₑ ∂lam := by
    filter_upwards [hp_int] with x hpx
    have h_comp (i : I) :
        ∫ y, w y * (∫ ξ, p ξ x * q ξ y ∂lam) * k i x y ∂μ = ∫ ξ, p ξ x * J ξ x i ∂lam := by
      have h_int : Integrable (Function.uncurry fun (y : Y) (ξ : Ξ) ↦
          p ξ x * ((w y * q ξ y) * k i x y)) (μ.prod lam) := by
        have h0 := ((hk_int i x).mul_prod hpx).bdd_mul (c := Cw * Cq)
          (f := fun z : Y × Ξ ↦ w z.1 * q z.2 z.1)
          ((hw.comp measurable_fst).mul (hq.comp (measurable_snd.prodMk measurable_fst))
            ).aestronglyMeasurable
          (.of_forall fun z ↦ by
            rw [norm_mul]
            have hCw : 0 ≤ Cw := (norm_nonneg _).trans (hw_bdd z.1)
            exact mul_le_mul (hw_bdd _) (hq_bdd _ _) (norm_nonneg _) hCw)
        refine h0.congr (.of_forall fun z ↦ ?_)
        rcases z with ⟨y, ξ⟩
        simp only [Function.uncurry_apply_pair]
        ring
      calc ∫ y, w y * (∫ ξ, p ξ x * q ξ y ∂lam) * k i x y ∂μ
          = ∫ y, ∫ ξ, p ξ x * ((w y * q ξ y) * k i x y) ∂lam ∂μ := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            simp only
            rw [← integral_const_mul, ← integral_mul_const]
            exact integral_congr_ae (.of_forall fun ξ ↦ by simp only; ring)
        _ = ∫ ξ, ∫ y, p ξ x * ((w y * q ξ y) * k i x y) ∂μ ∂lam := integral_integral_swap h_int
        _ = ∫ ξ, p ξ x * J ξ x i ∂lam := by
            refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
            show ∫ y, p ξ x * (w y * q ξ y * k i x y) ∂μ = p ξ x * J ξ x i
            rw [hJ, integral_const_mul]
    let v (ξ : Ξ) : EuclideanSpace ℂ I := p ξ x • Jv ξ x
    have hv_comp (i : I) : Integrable (fun ξ ↦ v ξ i) lam := by
      have h1 : Integrable (fun ξ ↦ p ξ x * J ξ x i) lam :=
        hpx.mul_bdd (c := ∫ y, Cw * Cq * ‖k i x y‖ ∂μ)
          ((hJ_meas i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (.of_forall fun ξ ↦ hJ_le ξ x i)
      refine h1.congr (.of_forall fun ξ ↦ ?_)
      simp [v, hJv]
    have h_eq : mainVec μ lam k w p q x = ∫ ξ, v ξ ∂lam := by
      ext i
      rw [eval_integral_piLp hv_comp]
      simp only [mainVec, PiLp.toLp_apply, h_comp]
      exact integral_congr_ae (.of_forall fun ξ ↦ by simp [v, hJv])
    rw [h_eq]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun ξ ↦ ?_)
    simp only [v, enorm_smul]
  -- Step B: Tonelli, Hölder in the shift, and the `L²` contraction for the weight `w · q ξ`.
  have h_L2 (ξ : Ξ) : ∫⁻ x, ‖Jv ξ x‖ₑ ^ (2 : ℝ) ∂m ≤ ∫⁻ y, ‖q ξ y‖ₑ ^ 2 * ‖w y‖ₑ ^ 2 ∂n := by
    have h := hL2 (fun y ↦ w y * q ξ y) (Cw * Cq) (hw.mul (hq.comp (measurable_const.prodMk
      measurable_id))) (fun y ↦ by
        rw [norm_mul]
        have hCw : 0 ≤ Cw := (norm_nonneg _).trans (hw_bdd y)
        exact mul_le_mul (hw_bdd _) (hq_bdd _ _) (norm_nonneg _) hCw)
    calc ∫⁻ x, ‖Jv ξ x‖ₑ ^ (2 : ℝ) ∂m
        = ∫⁻ x, ∑ i, ‖∫ y, (w y * q ξ y) * k i x y ∂μ‖ₑ ^ 2 ∂m := by
          refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.rpow_two, RealPlace.euclidean_enorm_sq_eq_sum]
          simp only [hJv, PiLp.toLp_apply, hJ]
      _ ≤ _ := h
      _ = _ := lintegral_congr fun y ↦ by rw [enorm_mul, mul_pow, mul_comm]
  calc ∫⁻ x, ‖mainVec μ lam k w p q x‖ₑ ∂m
      ≤ ∫⁻ x, ∫⁻ ξ, ‖p ξ x‖ₑ * ‖Jv ξ x‖ₑ ∂lam ∂m := lintegral_mono_ae h_stepA
    _ = ∫⁻ ξ, ∫⁻ x, ‖p ξ x‖ₑ * ‖Jv ξ x‖ₑ ∂m ∂lam :=
        lintegral_lintegral_swap hG_meas.aemeasurable
    _ ≤ ∫⁻ ξ, (∫⁻ x, ‖p ξ x‖ₑ ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖Jv ξ x‖ₑ ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) ∂lam := by
        refine lintegral_mono fun ξ ↦ ?_
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
          (hpξ ξ).aemeasurable (hJξ ξ).aemeasurable
    _ ≤ sepCostW m n lam p q w := by
        refine lintegral_mono fun ξ ↦ ?_
        simp_rw [ENNReal.rpow_two]
        gcongr
        simpa only [ENNReal.rpow_two] using h_L2 ξ

/-- The cost of a separation:
`∫ ‖p ξ‖_{L²(m)} ‖q ξ‖_{L²(ν)} dλ`. With `‖φ‖ ≤ 1` it bounds `sepCostW` (`sepCostW_le_sepCost`). -/
def sepCost (m : Measure X) (n : Measure Y) (lam : Measure Ξ) (p : Ξ → X → ℂ) (q : Ξ → Y → ℂ) :
    ℝ≥0∞ :=
  ∫⁻ ξ, (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖q ξ y‖ₑ ^ 2 ∂n) ^ (1 / 2 : ℝ) ∂lam

lemma sepCostW_le_sepCost (m : Measure X) (n : Measure Y) (lam : Measure Ξ) (p : Ξ → X → ℂ)
    (q : Ξ → Y → ℂ) {w : Y → ℂ} (hw : ∀ y, ‖w y‖ ≤ 1) :
    sepCostW m n lam p q w ≤ sepCost m n lam p q := by
  refine lintegral_mono fun ξ ↦ ?_
  gcongr with y
  calc ‖q ξ y‖ₑ ^ 2 * ‖w y‖ₑ ^ 2 ≤ ‖q ξ y‖ₑ ^ 2 * 1 := by
        gcongr
        exact pow_le_one' (by simpa [← ofReal_norm] using hw y) 2
    _ = _ := mul_one _

lemma enorm_prod_complex {κ : Type*} (s : Finset κ) (f : κ → ℂ) :
    ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  simp only [← ofReal_norm, Complex.norm_prod]
  exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _

/-- **The cost of a product separation is at most the product of the costs**
(Theorem C: `p = ∏_v p_v`, `q = ∏_v q_v`, `λ = ⊗ λ_v`, `m = ⊗ m_v`, `ν = ⊗ ν_v`, `‖φ‖ ≤ 1`). -/
lemma sepCostW_pi_le {ι : Type*} [Fintype ι] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Ξ : ι → Type*} [∀ v, MeasurableSpace (Ξ v)] {m : ι → Measure X} {n : ι → Measure Y}
    {lam : ∀ v, Measure (Ξ v)} [∀ v, SigmaFinite (m v)] [∀ v, SigmaFinite (n v)]
    [∀ v, SigmaFinite (lam v)] {p : ∀ v, Ξ v → X → ℂ} {q : ∀ v, Ξ v → Y → ℂ}
    (hp : ∀ v, Measurable ↿(p v)) (hq : ∀ v, Measurable ↿(q v)) {w : (ι → Y) → ℂ}
    (hw : ∀ y, ‖w y‖ ≤ 1) :
    sepCostW (Measure.pi m) (Measure.pi n) (Measure.pi lam)
        (fun (ξ : ∀ v, Ξ v) (x : ι → X) ↦ ∏ v, p v (ξ v) (x v))
        (fun (ξ : ∀ v, Ξ v) (y : ι → Y) ↦ ∏ v, q v (ξ v) (y v)) w ≤
      ∏ v, sepCost (m v) (n v) (lam v) (p v) (q v) := by
  refine (sepCostW_le_sepCost _ _ _ _ _ hw).trans_eq ?_
  have hpm (v : ι) (ξ : Ξ v) : Measurable fun x ↦ ‖p v ξ x‖ₑ ^ 2 :=
    ((hp v).comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2
  have hqm (v : ι) (ξ : Ξ v) : Measurable fun y ↦ ‖q v ξ y‖ₑ ^ 2 :=
    ((hq v).comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2
  have h_eq (ξ : ∀ v, Ξ v) :
      (∫⁻ x, ‖∏ v, p v (ξ v) (x v)‖ₑ ^ 2 ∂Measure.pi m) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ‖∏ v, q v (ξ v) (y v)‖ₑ ^ 2 ∂Measure.pi n) ^ (1 / 2 : ℝ) =
        ∏ v, ((∫⁻ x, ‖p v (ξ v) x‖ₑ ^ 2 ∂m v) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ‖q v (ξ v) y‖ₑ ^ 2 ∂n v) ^ (1 / 2 : ℝ)) := by
    simp only [enorm_prod_complex, ← Finset.prod_pow]
    rw [lintegral_pi_prod_eq (f := fun v x ↦ ‖p v (ξ v) x‖ₑ ^ 2) fun v ↦ hpm v (ξ v),
      lintegral_pi_prod_eq (f := fun v y ↦ ‖q v (ξ v) y‖ₑ ^ 2) fun v ↦ hqm v (ξ v),
      ← ENNReal.prod_rpow_of_nonneg (by norm_num), ← ENNReal.prod_rpow_of_nonneg (by norm_num),
      ← Finset.prod_mul_distrib]
  simp only [sepCost, h_eq]
  refine lintegral_pi_prod_eq (μ := lam) (f := fun v (ξv : Ξ v) ↦
    (∫⁻ x, ‖p v ξv x‖ₑ ^ 2 ∂m v) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖q v ξv y‖ₑ ^ 2 ∂n v) ^ (1 / 2 : ℝ))
    fun v ↦ ?_
  exact ((Measurable.lintegral_prod_right' (ν := m v)
      (f := fun z : Ξ v × X ↦ ‖p v z.1 z.2‖ₑ ^ 2) (((hp v).eNorm).pow_const 2)).pow_const _).mul
    ((Measurable.lintegral_prod_right' (ν := n v)
      (f := fun z : Ξ v × Y ↦ ‖q v z.1 z.2‖ₑ ^ 2) (((hq v).eNorm).pow_const 2)).pow_const _)

lemma sum_pi_prod_comm {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ v, Fintype (κ v)] (a : ∀ v, κ v → R) :
    ∑ j : (∀ v, κ v), ∏ v, a v (j v) = ∏ v, ∑ i, a v i := by
  rw [Finset.prod_univ_sum]; simp

end AvgC

end New
