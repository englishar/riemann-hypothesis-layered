module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Topology.Separation.CompletelyRegular
import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
import Strip.Lib.DiscreteSeries.Bessel.Basic
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
import Strip.Lib.DiscreteSeries.Haar.GramPolar
public import Strip.New.Spanning.Bessel.DsProjection
public import Strip.New.Strip.PerLetter
public import Strip.New.Strip.SchurInterp
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

set_option autoImplicit false

/-!
# The covariant `L²` space and right translation

`ℋ` is realised inside `L²(ν)`, `ν = besselQuotMeasure`, by the classes `toH F` of the Bessel
functions `F` with `∫ ‖F‖² dν < ∞` (`New.IsBesselL2`). Right translation `F ↦ F (· a)` preserves
the Bessel functions and their `L²(ν)` pairing (`New.IsBesselFunction.integral_inner_translate`), and
it is **strongly continuous** on continuous ones (`New.IsBesselL2.tendsto_translate`).
-/

@[expose] public section

noncomputable section

namespace New

open MeasureTheory Filter Topology Matrix
open scoped InnerProductSpace ENNReal

section CovL2

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}

/-! ### Bessel functions form a space stable under right translation -/

lemma IsBesselFunction.translate {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (a : 𝔰.G₁) : IsBesselFunction rep (fun g ↦ F (g * a)) := by
  obtain ⟨⟨hm, C, hC⟩, hU, hH⟩ := hF
  refine ⟨⟨hm.comp_measurable (measurable_mul_const a), C, fun y ↦ hC _⟩, fun n hn y ↦ ?_,
    fun h y ↦ ?_⟩
  · simp only [mul_assoc]; exact hU n hn _
  · simp only [mul_assoc]; exact hH h _

lemma IsBesselFunction.add {F G : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (hG : IsBesselFunction rep G) : IsBesselFunction rep (fun g ↦ F g + G g) := by
  obtain ⟨⟨hm, C, hC⟩, hU, hH⟩ := hF
  obtain ⟨⟨hm', C', hC'⟩, hU', hH'⟩ := hG
  refine ⟨⟨hm.add hm', C + C', fun y ↦ (norm_add_le _ _).trans (add_le_add (hC y) (hC' y))⟩,
    fun n hn y ↦ ?_, fun h y ↦ ?_⟩
  · rw [hU n hn, hU' n hn, smul_add]
  · rw [hH, hH', map_add]

lemma IsBesselFunction.const_smul {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F)
    (c : ℂ) : IsBesselFunction rep (fun g ↦ c • F g) := by
  obtain ⟨⟨hm, C, hC⟩, hU, hH⟩ := hF
  refine ⟨⟨hm.const_smul c, ‖c‖ * C, fun y ↦ ?_⟩, fun n hn y ↦ ?_, fun h y ↦ ?_⟩
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
  · rw [hU n hn, smul_comm]
  · rw [hH, map_smul]

lemma isBesselFunction_zero : IsBesselFunction rep (fun _ : 𝔰.G₁ ↦ (0 : EuclideanSpace ℂ I)) :=
  ⟨⟨stronglyMeasurable_const, 0, fun _ ↦ by simp⟩, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩

lemma IsBesselFunction.finsetSum {ι : Type*} (s : Finset ι) {F : ι → 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : ∀ i ∈ s, IsBesselFunction rep (F i)) :
    IsBesselFunction rep (fun g ↦ ∑ i ∈ s, F i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isBesselFunction_zero (I := I) (𝔰 := 𝔰) (rep := rep))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- The `𝖴`-invariant functions have right-invariant distribution for `ν`. -/
lemma identDistrib_besselQuot_mul_right {Z : Type*} [MeasurableSpace Z] (a : 𝔰.G₁)
    {f : 𝔰.G₁ → Z} (hf : Measurable f) (hf_inv : ∀ n ∈ besselU, ∀ y : 𝔰.G₁, f (n * y) = f y) :
    ProbabilityTheory.IdentDistrib (fun y ↦ f (y * a)) f besselQuotMeasure besselQuotMeasure :=
  identDistrib_orbitMeasure_mul_right (ν := 𝔰.besselHaar) (μ := volume) a
    (fun n y ↦ hf_inv n n.property y) hf

lemma IsBesselFunction.inner_mul_left {F G : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) (hG : IsBesselFunction rep G) (n : 𝔰.G₁) (hn : n ∈ besselU)
    (y : 𝔰.G₁) : ⟪F (n * y), G (n * y)⟫_ℂ = ⟪F y, G y⟫_ℂ := by
  rw [hF.map_unipotent_mul n hn, hG.map_unipotent_mul n hn, inner_smul_left, inner_smul_right,
    ← mul_assoc, Complex.conj_mul', norm_wave]
  simp

/-- **Unitarity of right translation**: the `L²(ν)` pairing of two Bessel functions is right
invariant. -/
lemma IsBesselFunction.integral_inner_translate {F G : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) (hG : IsBesselFunction rep G) (a : 𝔰.G₁) :
    ∫ y, ⟪F (y * a), G (y * a)⟫_ℂ ∂besselQuotMeasure = ∫ y, ⟪F y, G y⟫_ℂ ∂besselQuotMeasure :=
  (identDistrib_besselQuot_mul_right a (f := fun y ↦ ⟪F y, G y⟫_ℂ)
    (hF.stronglyMeasurable.inner hG.stronglyMeasurable).measurable
    (hF.inner_mul_left hG)).integral_eq

lemma IsBesselFunction.lintegral_translate {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) (a : 𝔰.G₁) :
    ∫⁻ y, ‖F (y * a)‖ₑ ^ 2 ∂besselQuotMeasure = ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure := by
  refine (identDistrib_besselQuot_mul_right a (f := fun y ↦ ‖F y‖ₑ ^ 2)
    (hF.stronglyMeasurable.enorm.pow_const 2) fun n hn y ↦ ?_).lintegral_eq
  rw [hF.map_unipotent_mul n hn, enorm_smul, ← ofReal_norm_eq_enorm (wave _), norm_wave,
    ENNReal.ofReal_one, one_mul]

/-! ### `ℋ` -/

/-- A Bessel function for `rep` that is square integrable over `𝖴∖G₁`: an element of `ℋ`. -/
structure IsBesselL2 (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ)
    (F : 𝔰.G₁ → EuclideanSpace ℂ I) : Prop where
  bessel : IsBesselFunction rep F
  lintegral_ne_top : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure ≠ ⊤

/-- The ambient Hilbert space `L²(ν)` of `ℋ`. -/
abbrev BesselL2 (𝔰 : Shape) (I : Type) [Fintype I] : Type :=
  Lp (EuclideanSpace ℂ I) 2 (besselQuotMeasure : Measure 𝔰.G₁)

lemma memLp_two_of_lintegral {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : AEStronglyMeasurable F besselQuotMeasure)
    (h : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure ≠ ⊤) : MemLp F 2 besselQuotMeasure := by
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hF).2 ?_
  simpa [ENNReal.rpow_two] using h.lt_top

lemma IsBesselL2.memLp {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F) :
    MemLp F 2 besselQuotMeasure :=
  memLp_two_of_lintegral hF.bessel.stronglyMeasurable.aestronglyMeasurable hF.lintegral_ne_top

/-- The class of `F` in `L²(ν)` (`0` if `F` is not in `L²`). -/
def toH (F : 𝔰.G₁ → EuclideanSpace ℂ I) : BesselL2 𝔰 I :=
  open Classical in if h : MemLp F 2 besselQuotMeasure then h.toLp F else 0

lemma toH_eq {F : 𝔰.G₁ → EuclideanSpace ℂ I} (h : MemLp F 2 besselQuotMeasure) :
    toH F = h.toLp F := dif_pos h

lemma coeFn_toH {F : 𝔰.G₁ → EuclideanSpace ℂ I} (h : MemLp F 2 besselQuotMeasure) :
    (toH F : 𝔰.G₁ → EuclideanSpace ℂ I) =ᵐ[besselQuotMeasure] F := by
  rw [toH_eq h]; exact h.coeFn_toLp

lemma inner_toH {F G : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : MemLp F 2 besselQuotMeasure)
    (hG : MemLp G 2 besselQuotMeasure) :
    ⟪toH F, toH G⟫_ℂ = ∫ y, ⟪F y, G y⟫_ℂ ∂besselQuotMeasure := by
  rw [L2.inner_def]
  exact integral_congr_ae ((coeFn_toH hF).mp ((coeFn_toH hG).mono fun y h1 h2 ↦ by simp only [h1, h2]))

lemma ofReal_norm_toH_sq {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : MemLp F 2 besselQuotMeasure) :
    ENNReal.ofReal (‖toH F‖ ^ 2) = ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure := by
  have hm := hF.aestronglyMeasurable
  have hne : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure ≠ ⊤ := by
    have := hF.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm] at this
    simpa [ENNReal.rpow_two] using this
  rw [toH_eq hF, Lp.norm_toLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  exact hne

lemma toH_add {F G : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : MemLp F 2 besselQuotMeasure)
    (hG : MemLp G 2 besselQuotMeasure) : toH (fun g ↦ F g + G g) = toH F + toH G := by
  rw [show (fun g ↦ F g + G g) = F + G from rfl, toH_eq hF, toH_eq hG, toH_eq (hF.add hG)]
  exact hF.toLp_add hG

lemma toH_sub {F G : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : MemLp F 2 besselQuotMeasure)
    (hG : MemLp G 2 besselQuotMeasure) : toH (fun g ↦ F g - G g) = toH F - toH G := by
  rw [show (fun g ↦ F g - G g) = F - G from rfl, toH_eq hF, toH_eq hG, toH_eq (hF.sub hG)]
  exact hF.toLp_sub hG

lemma toH_smul {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : MemLp F 2 besselQuotMeasure) (c : ℂ) :
    toH (fun g ↦ c • F g) = c • toH F := by
  rw [show (fun g ↦ c • F g) = c • F from rfl, toH_eq hF, toH_eq (hF.const_smul c)]
  exact hF.toLp_const_smul c

lemma toH_finsetSum {ι : Type*} (s : Finset ι) {F : ι → 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : ∀ i ∈ s, MemLp (F i) 2 besselQuotMeasure) :
    toH (fun g ↦ ∑ i ∈ s, F i g) = ∑ i ∈ s, toH (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : MemLp (0 : 𝔰.G₁ → EuclideanSpace ℂ I) 2 besselQuotMeasure := by
      simp [MemLp]
    rw [show (fun _ : 𝔰.G₁ ↦ (0 : EuclideanSpace ℂ I)) = 0 from rfl, toH_eq h0]
    exact MemLp.toLp_zero _
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, MemLp (F i) 2 besselQuotMeasure := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [toH_add (hF a (Finset.mem_insert_self _ _)) (by
      simpa [Finset.sum_fn] using memLp_finsetSum' s hs), ih hs]

lemma IsBesselL2.translate {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (a : 𝔰.G₁) : IsBesselL2 rep (fun g ↦ F (g * a)) :=
  ⟨hF.bessel.translate a, by rw [hF.bessel.lintegral_translate a]; exact hF.lintegral_ne_top⟩

lemma IsBesselL2.add {F G : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (hG : IsBesselL2 rep G) : IsBesselL2 rep (fun g ↦ F g + G g) := by
  refine ⟨hF.bessel.add hG.bessel, ?_⟩
  have h := (hF.memLp.add hG.memLp).eLpNorm_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hF.bessel.stronglyMeasurable.add hG.bessel.stronglyMeasurable).aestronglyMeasurable] at h
  simpa [ENNReal.rpow_two] using h

lemma IsBesselL2.const_smul {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F) (c : ℂ) :
    IsBesselL2 rep (fun g ↦ c • F g) := by
  refine ⟨hF.bessel.const_smul c, ?_⟩
  simp_rw [enorm_smul, mul_pow]
  rw [lintegral_const_mul' _ _ (by simp)]
  exact ENNReal.mul_ne_top (by simp) hF.lintegral_ne_top

lemma IsBesselL2.sub {F G : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (hG : IsBesselL2 rep G) : IsBesselL2 rep (fun g ↦ F g - G g) := by
  simpa [sub_eq_add_neg] using hF.add (hG.const_smul (-1))

lemma IsBesselL2.norm_toH_translate {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (a : 𝔰.G₁) : ‖toH (fun g ↦ F (g * a))‖ = ‖toH F‖ := by
  have h1 := ofReal_norm_toH_sq (hF.translate a).memLp
  rw [hF.bessel.lintegral_translate a, ← ofReal_norm_toH_sq hF.memLp] at h1
  have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h1
  nlinarith [norm_nonneg (toH (fun g ↦ F (g * a))), norm_nonneg (toH F)]

lemma IsBesselL2.inner_toH_translate {F G : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (hG : IsBesselL2 rep G) (a : 𝔰.G₁) :
    ⟪toH (fun g ↦ F (g * a)), toH (fun g ↦ G (g * a))⟫_ℂ = ⟪toH F, toH G⟫_ℂ := by
  rw [inner_toH (hF.translate a).memLp (hG.translate a).memLp, inner_toH hF.memLp hG.memLp,
    hF.bessel.integral_inner_translate hG.bessel a]

lemma norm_toH_eq_sqrt {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : MemLp F 2 besselQuotMeasure) :
    ‖toH F‖ = Real.sqrt (∫⁻ y, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure).toReal := by
  rw [← ofReal_norm_toH_sq hF, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

/-! ### Strong continuity of right translation -/

/-- **Strong continuity of right translation on `ℋ`** (for continuous elements): if `γ i → 1`
then `R(γ i) F → F` in `L²(ν)`. -/
theorem IsBesselL2.tendsto_translate {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselL2 rep F)
    (hFc : Continuous F) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {γ : ι → 𝔰.G₁}
    (hγ : Tendsto γ l (𝓝 1)) :
    Tendsto (fun i ↦ toH (fun g ↦ F (g * γ i))) l (𝓝 (toH F)) := by
  have hm : StronglyMeasurable F := hF.bessel.stronglyMeasurable
  obtain ⟨M, hM⟩ := hF.bessel.bounded
  set f := toH F with hf_def
  -- the truncations `F_k = F · 1_{‖F‖ ≥ 1/(k+1)}`
  let Fk (k : ℕ) (g : 𝔰.G₁) : EuclideanSpace ℂ I :=
    if ((k : ℝ) + 1)⁻¹ ≤ ‖F g‖ then F g else 0
  have hFk_meas (k : ℕ) : StronglyMeasurable (Fk k) :=
    StronglyMeasurable.ite (measurableSet_le measurable_const hm.measurable.norm) hm
      stronglyMeasurable_const
  have hFk_le (k : ℕ) (g : 𝔰.G₁) : ‖Fk k g‖ ≤ ‖F g‖ := by
    simp only [Fk]; split_ifs <;> simp
  have hFk_mem (k : ℕ) : MemLp (Fk k) 2 besselQuotMeasure :=
    hF.memLp.of_le (hFk_meas k).aestronglyMeasurable (.of_forall fun g ↦ by
      simpa using hFk_le k g)
  have hsub_mem (k : ℕ) : MemLp (fun g ↦ F g - Fk k g) 2 besselQuotMeasure :=
    hF.memLp.sub (hFk_mem k)
  -- (1) `‖f - b_k‖ → 0`
  have h_approx : Tendsto (fun k : ℕ ↦ ‖f - toH (Fk k)‖) atTop (𝓝 0) := by
    have h_eq (k : ℕ) : ‖f - toH (Fk k)‖ =
        Real.sqrt (∫⁻ y, ‖F y - Fk k y‖ₑ ^ 2 ∂besselQuotMeasure).toReal := by
      rw [hf_def, ← toH_sub hF.memLp (hFk_mem k), norm_toH_eq_sqrt (hsub_mem k)]
    simp_rw [h_eq]
    have h0 : Tendsto (fun k : ℕ ↦ ∫⁻ y, ‖F y - Fk k y‖ₑ ^ 2 ∂besselQuotMeasure) atTop
        (𝓝 (∫⁻ _ : 𝔰.G₁, 0 ∂besselQuotMeasure)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun y ↦ ‖F y‖ₑ ^ 2)
        (fun k ↦ ((hm.sub (hFk_meas k)).enorm.pow_const 2)) (fun k ↦ .of_forall fun y ↦ ?_)
        hF.lintegral_ne_top (.of_forall fun y ↦ ?_)
      · simp only [Fk]; split_ifs <;> simp
      · by_cases hy : F y = 0
        · simp [Fk, hy]
        · have hpos : 0 < ‖F y‖ := norm_pos_iff.2 hy
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt hpos
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩)
          have : ((k : ℝ) + 1)⁻¹ ≤ ‖F y‖ := by
            rw [← one_div]
            refine le_trans ?_ hK.le
            gcongr
          simp [Fk, this]
    rw [lintegral_zero] at h0
    have := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0)
    have h2 := (Real.continuous_sqrt.tendsto _).comp this
    rw [ENNReal.toReal_zero, Real.sqrt_zero] at h2
    exact h2
  -- (2) `⟪R(γ i) F - F, b_k⟫ → 0`
  have h_weak (k : ℕ) : Tendsto (fun i ↦ ⟪toH (fun g ↦ F (g * γ i)) - f, toH (Fk k)⟫_ℂ) l
      (𝓝 0) := by
    have h_eq (i : ι) : ⟪toH (fun g ↦ F (g * γ i)) - f, toH (Fk k)⟫_ℂ =
        ∫ g, ⟪F (g * γ i) - F g, Fk k g⟫_ℂ ∂besselQuotMeasure := by
      rw [hf_def, ← toH_sub (hF.translate (γ i)).memLp hF.memLp,
        inner_toH (F := fun g ↦ F (g * γ i) - F g) ((hF.translate (γ i)).sub hF).memLp
          (hFk_mem k)]
    simp_rw [h_eq]
    have hint : Integrable (fun g ↦ ‖F g‖ ^ 2) besselQuotMeasure :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hF.memLp
    have h0 := tendsto_integral_filter_of_dominated_convergence (μ := besselQuotMeasure) (l := l)
      (F := fun i g ↦ ⟪F (g * γ i) - F g, Fk k g⟫_ℂ) (f := fun _ ↦ (0 : ℂ))
      (fun g ↦ 2 * M * ((k : ℝ) + 1) * ‖F g‖ ^ 2)
      (.of_forall fun i ↦ (((hm.comp_measurable (measurable_mul_const (γ i))).sub hm).inner
        (hFk_meas k)).aestronglyMeasurable)
      (.of_forall fun i ↦ .of_forall fun g ↦ ?_) (hint.const_mul _)
      (.of_forall fun g ↦ ?_)
    · simpa using h0
    · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM g)
      have h1 : ‖F (g * γ i) - F g‖ ≤ 2 * M := by
        linarith [norm_sub_le (F (g * γ i)) (F g), hM (g * γ i), hM g]
      have h2 : ‖Fk k g‖ ≤ ((k : ℝ) + 1) * ‖F g‖ ^ 2 := by
        simp only [Fk]
        split_ifs with h
        · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have : 1 ≤ ((k : ℝ) + 1) * ‖F g‖ := by
            rw [inv_le_iff_one_le_mul₀' hk] at h; linarith
          nlinarith [norm_nonneg (F g)]
        · simp; positivity
      calc ‖⟪F (g * γ i) - F g, Fk k g⟫_ℂ‖ ≤ ‖F (g * γ i) - F g‖ * ‖Fk k g‖ :=
            norm_inner_le_norm _ _
        _ ≤ 2 * M * (((k : ℝ) + 1) * ‖F g‖ ^ 2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · have hc : Tendsto (fun i ↦ F (g * γ i)) l (𝓝 (F g)) := by
        have h3 := (hFc.tendsto (g * 1)).comp (tendsto_const_nhds.mul hγ)
        rw [mul_one] at h3
        exact h3
      have := (Filter.Tendsto.inner (𝕜 := ℂ) (hc.sub (tendsto_const_nhds (x := F g)))
        (tendsto_const_nhds (x := Fk k g)))
      simp only [sub_self, inner_zero_left] at this
      simpa only [inner_sub_left] using this
  -- (3) `⟪R(γ i) F - F, f⟫ → 0`
  have h_main : Tendsto (fun i ↦ ⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 h_approx) (ε / (2 * (2 * ‖f‖ + 1)))
      (by positivity)).exists
    filter_upwards [(Metric.tendsto_nhds.1 (h_weak k)) (ε / 2) (by positivity)] with i hi
    simp only [dist_zero_right, Real.norm_eq_abs, abs_norm] at hi hk ⊢
    have hnorm : ‖toH (fun g ↦ F (g * γ i)) - f‖ ≤ 2 * ‖f‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [hf_def, hF.norm_toH_translate]; linarith
    have hsplit : ⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ =
        ⟪toH (fun g ↦ F (g * γ i)) - f, toH (Fk k)⟫_ℂ +
          ⟪toH (fun g ↦ F (g * γ i)) - f, f - toH (Fk k)⟫_ℂ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖⟪toH (fun g ↦ F (g * γ i)) - f, toH (Fk k)⟫_ℂ‖ +
          ‖toH (fun g ↦ F (g * γ i)) - f‖ * ‖f - toH (Fk k)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))
      _ < ε / 2 + 2 * ‖f‖ * (ε / (2 * (2 * ‖f‖ + 1))) := by
          have := mul_le_mul hnorm hk.le (norm_nonneg _) (by positivity)
          linarith
      _ ≤ ε / 2 + ε / 2 := by
          gcongr
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = ε := by ring
  -- (4) `‖R(γ i) F - F‖² = 2 re ⟪f - R(γ i) F, f⟫`
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sq (i : ι) : ‖toH (fun g ↦ F (g * γ i)) - f‖ ^ 2 ≤
      2 * ‖⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ‖ := by
    rw [@norm_sub_sq ℂ, hF.norm_toH_translate, ← hf_def]
    have h1 : RCLike.re ⟪toH (fun g ↦ F (g * γ i)), f⟫_ℂ =
        ‖f‖ ^ 2 + RCLike.re ⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ := by
      rw [inner_sub_left, map_sub, @inner_self_eq_norm_sq ℂ]; ring
    rw [h1]
    have h2 := RCLike.re_le_norm ⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ
    have h3 : -RCLike.re ⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ ≤
        ‖⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ‖ := by
      have := RCLike.re_le_norm (-⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ)
      simpa using this
    linarith
  have h_lim : Tendsto (fun i ↦ Real.sqrt (2 * ‖⟪toH (fun g ↦ F (g * γ i)) - f, f⟫_ℂ‖)) l
      (𝓝 0) := by
    have h4 := (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds (x := (2 : ℝ))).mul h_main.norm)
    rw [norm_zero, mul_zero, Real.sqrt_zero] at h4
    exact h4
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) h_lim
  exact Real.le_sqrt_of_sq_le (h_sq i)

end CovL2

end New
