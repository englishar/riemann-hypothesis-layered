module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Compactness.Paracompact
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import Strip.Lib.Adelic.Unitary.Defs
public import Strip.Lib.General.Analysis.FourierTransforms
public import Strip.Lib.Adelic.Adeles.AdditiveCharacter
import Strip.Lib.General.Measure.IdempotentKernel
import Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent
public import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import Strip.Lib.Adelic.Adeles.StrongApproximation

/-! # `Strip.Lib.Adelic.Adeles.StrongApproximation`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Adeles.StrongApproximation`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Adeles.StrongApproximation` for the overview. -/

@[expose] public section

/-!
## One-sided Poisson summation on the adeles

The main result is `New.IsDualFamily.sum_le_of_fourier`: a finite sum of a non-negative integrable
function over rational points is at most any bound for the finite sums of the absolute values of its
Fourier transform over `E`. Only lower semicontinuity at these points is needed. The proof smooths
the function by a bump on the compact quotient of the adeles by `E` (`New.ratAdeles`) and applies
Fourier inversion there, with the standard character `New.stdAddChar`.
-/

section OneSidedPoisson

open MeasureTheory Measure Complex QuotientAddGroup NumberField Finset Circle

namespace New

variable {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E] [PlaceEmbedding E]

/-- Smooth an integrable function `F` on the adeles by a continuous function `η` on `𝔸 E ⧸ E`. The
Fourier coefficient at `ξ : E` of `z ↦ ∫ η(z + x) F(x) dx` (a mean `quotMean` over `𝔸 E ⧸ E`: the
integral, for the Haar probability measure `addHaarMeasure ⊤`, of the value at a lift `q.out` of
each class `q`) is the coefficient of `η` times the Fourier transform `∫ ψ(-ξ x) F(x) dx`. Here
`ψ = stdAddChar E` is the standard character and `ratAdeles E` the image of `E` in the adeles. -/
lemma IsDualFamily.quotMean_stdAddChar_mul_integral {F : 𝔸 E → ℝ} (hF : Integrable F)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (ξ : E) :
    (quotMean (ratAdeles E) fun z : 𝔸 E ↦
        stdAddChar E (toAdele ξ * z) * ∫ x : 𝔸 E, (η ↑(z + x) * F x : ℂ)) =
      (quotMean (ratAdeles E) fun z : 𝔸 E ↦ stdAddChar E (toAdele ξ * z) * ofReal (η z)) *
        ∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x) := by
  let ψ (z : 𝔸 E) : ℂ := stdAddChar E (toAdele ξ * z)
  have h_shift (x : 𝔸 E) : (quotMean (ratAdeles E) fun z ↦ ψ z * η ↑(z + x)) =
      (quotMean (ratAdeles E) fun z ↦ ψ z * η z) * ψ (-x) := by
    have h_per : IsContPeriodic (ratAdeles E) fun y : 𝔸 E ↦ ofReal (η ↑(y + x)) :=
      ⟨by fun_prop, by simp +contextual [← eq_zero_iff]⟩
    simpa [ψ, mul_comm] using (mul_quotMean_translate h_per ξ (-x)).symm
  -- `F` is integrable and the other factors are measurable and bounded on the compact quotient
  have h_int : Integrable (fun p : (𝔸 E ⧸ ratAdeles E) × 𝔸 E ↦ ψ p.1.out * η (p.1 + p.2) * F p.2)
      ((addHaarMeasure ⊤).prod volume) :=
    (hF.comp_snd _).ofReal.bdd_mul (c := ‖η‖)
      ((isDualFamily_ratAdeles.periodic ξ).integrable_out.aestronglyMeasurable.comp_fst.mul
        (by fun_prop)) (.of_forall fun p ↦ by simpa [ψ, norm_coe] using η.norm_coe_le_norm _)
  -- exchange the mean over `z` and the integral over `x`, then apply `h_shift`
  simp only [ψ, quotMean, mk_add, out_eq'] at h_shift ⊢
  simp only [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap h_int]
  simp only [integral_mul_const, h_shift]

/-- Upper bound for `∫ η F` by Fourier inversion on `𝔸 E ⧸ E`. Let `F` be integrable on the adeles
and `η` continuous and nonnegative on `𝔸 E ⧸ E`. If `S` bounds the finite sums over `ξ : E` of the
absolute values of the Fourier transform `∫ ψ(-ξ x) F(x) dx`, then `∫ η F ≤ (∫ η) S`. Here
`ψ = stdAddChar E` is the standard character, `ratAdeles E` is the image of `E` under the diagonal
embedding `toAdele`, and `addHaarMeasure ⊤` is the Haar probability measure on the quotient. -/
lemma IsDualFamily.integral_mul_le_of_sum_norm_le {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q) :
    ∫ x : 𝔸 E, η x * F x ≤ (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * S := by
  set J : ℝ := ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤ with hJ
  have hJ_nonneg : 0 ≤ J := integral_nonneg hη_nonneg
  -- `G` is `F` smoothed by `η`: a continuous periodic function with `G 0 = ∫ η F`.
  let G (z : 𝔸 E) : ℂ := ∫ x : 𝔸 E, η ↑(z + x) * F x
  have hG_per : IsContPeriodic (ratAdeles E) G := by
    refine ⟨continuous_of_dominated (by fun_prop) (fun z ↦ .of_forall fun x ↦ ?_)
      (hF.norm.const_mul ‖η‖) (.of_forall (by fun_prop)), by simp +contextual [G, ← eq_zero_iff]⟩
    grw [norm_mul, norm_real, η.norm_coe_le_norm _, norm_real]
  let coeff (ξ : E) (f : 𝔸 E → ℂ) : ℂ :=
    quotMean (ratAdeles E) fun z : 𝔸 E ↦ stdAddChar E (toAdele ξ * z) * f z
  have coeff_G (ξ : E) : coeff ξ G =
      coeff ξ (fun z ↦ η z) * ∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x) :=
    quotMean_stdAddChar_mul_integral hF ξ
  have coeff_η (ξ : E) : ‖coeff ξ fun z ↦ η z‖ ≤ J :=
    (norm_integral_le_integral_norm _).trans (by simp [hJ, norm_coe, abs_of_nonneg, hη_nonneg])
  have h_sum_le (Y : Finset E) : ∑ ξ ∈ Y, ‖coeff ξ G‖ ≤ J * S := by
    simp only [coeff_G, norm_mul]
    grw [coeff_η, ← mul_sum, hS]
  -- Fourier inversion at `0`: the real part of every partial sum of the series is at most `J * S`.
  have h_inv : HasSum (fun ξ : E ↦ coeff ξ G) (G 0) := by
    simpa using isDualFamily_ratAdeles.fourier_inversion hG_per
      (summable_of_sum_le (fun _ ↦ norm_nonneg _) h_sum_le).of_norm (fun _ ↦ rfl) 0
  have h_re_le : (G 0).re ≤ J * S := le_of_tendsto' (hasSum_re h_inv) fun Y ↦
    (sum_le_sum fun ξ _ ↦ re_le_norm (coeff ξ G)).trans (h_sum_le Y)
  simpa [G, ← ofReal_mul, integral_complex_ofReal] using h_re_le

omit [IsTotallyComplex E] in
/-- Let `F ≥ 0` on `𝔸 E`, let `T` be a finite subset of the image `ratAdeles E` of `E`, and let
`η ≥ 0` on `𝔸 E ⧸ E` be such that every class at which `η` is not zero contains a point `u` with
`c ≤ ∑ t ∈ T, F (t + u)`. Then at each `x`, the sum of `η x * F (g + x)` over the `g` in `E` (the
integral for the counting measure) is at least `η x * c`: keep the terms with `g + x = t + u`. -/
private lemma mul_le_integral_count_mul_add {c : ℝ} {F : 𝔸 E → ℝ} (hF_nonneg : 0 ≤ F)
    {T : Finset (ratAdeles E)} {η : C(𝔸 E ⧸ ratAdeles E, ℝ)}
    (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q)
    (hη_supp : ∀ x : 𝔸 E, η x ≠ 0 → ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ c ≤ ∑ t ∈ T, F (t + u))
    (x : 𝔸 E) (hx : Integrable (fun g : ratAdeles E ↦ η x * F (g + x)) count) :
    η x * c ≤ ∫ g : ratAdeles E, η x * F (g + x) ∂count := by
  obtain h_zero | h_pos : η x = 0 ∨ 0 < η x := (hη_nonneg x).eq_or_lt'
  · simp [h_zero]
  -- Keep the terms `g` with `g + x = t + u` for `t ∈ T`.
  obtain ⟨u, hux, hu⟩ := hη_supp x h_pos.ne'
  calc η x * c ≤ η x * ∑ t ∈ T, F (t + u) := by gcongr
    _ = ∑ g ∈ T.map (addRightEmbedding (-⟨x - u, hux⟩)), η x * F (g + x) := by
      simp [add_assoc, mul_sum]
    _ ≤ ∫ g : ratAdeles E, η x * F (g + x) ∂count :=
      sum_le_hasSum _ (fun g _ ↦ mul_nonneg h_pos.le (hF_nonneg (g + x)))
        (by simpa [count] using hasSum_integral_measure (μ := dirac) hx)

/-- Lower bound for `∫ η F` by folding the integral over `E`. Let `F ≥ 0` be integrable on `𝔸 E`
(for its `volume` measure, which is also used for `∫ x, η x * F x`), let `T` be a finite subset of
the image `ratAdeles E` of `E`, and let `η` be continuous and nonnegative on `𝔸 E ⧸ E`; `η x` for
`x : 𝔸 E` means `η` evaluated at the class of `x`. If every class at which `η` is not zero contains
a point `u` with `c ≤ ∑ t ∈ T, F (t + u)`, then `(∫ η) * c ≤ ∫ η F`, where `∫ η` is taken for the
Haar probability measure `addHaarMeasure ⊤` on the quotient. -/
lemma IsDualFamily.mul_le_integral_mul_of_le_sum {c : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hF_nonneg : 0 ≤ F) {T : Finset (ratAdeles E)} {η : C(𝔸 E ⧸ ratAdeles E, ℝ)}
    (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q)
    (hη_supp : ∀ x : 𝔸 E, η x ≠ 0 → ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ c ≤ ∑ t ∈ T, F (t + u)) :
    (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * c ≤ ∫ x : 𝔸 E, η x * F x := by
  -- `μ` computes integrals over `𝔸 E ⧸ E` and has total mass one.
  set μ : Measure (𝔸 E) := (ratAdeles E).quotMeasure
  have hJ_eq : ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤ = ∫ x : 𝔸 E, η x ∂μ := by
    simpa [μ, quotMean, integral_complex_ofReal, average_eq_integral] using
      (average_quotMeasure_eq_quotMean (ratAdeles E) volume (F := fun y ↦ ofReal (η y))
        ⟨by fun_prop, by simp +contextual [← eq_zero_iff]⟩).symm
  have hη_int : Integrable (fun x : 𝔸 E ↦ η x) μ :=
    .of_bound (by fun_prop) ‖η‖ (.of_forall fun x ↦ η.norm_coe_le_norm _)
  have hη_add (g : ratAdeles E) (x : 𝔸 E) : η (g + x : 𝔸 E) = η x := by simp [(eq_zero_iff _).2]
  obtain ⟨h_int, h_fold⟩ :
      Integrable (fun p : 𝔸 E × ratAdeles E ↦ η p.1 * F (p.2 + p.1)) (μ.prod count) ∧
        ∫ x : 𝔸 E, ∫ g : ratAdeles E, η x * F (g + x) ∂count ∂μ = ∫ x : 𝔸 E, η x * F x := by
    simpa only [Function.comp_def, AddSubgroup.vadd_def, vadd_eq_add, hη_add] using
      (measurePreserving_addOrbitMeasure (H := ratAdeles E) (ν := count)).fubini
        (hF.bdd_mul (c := ‖η‖) (by fun_prop) (.of_forall fun x ↦ η.norm_coe_le_norm x))
  -- The inner sum over `E` is at least `η x * c`.
  have h_inner (x : 𝔸 E) (hx : Integrable (fun g : ratAdeles E ↦ η x * F (g + x)) count) :
      η x * c ≤ ∫ g : ratAdeles E, η x * F (g + x) ∂count :=
    mul_le_integral_count_mul_add hF_nonneg hη_nonneg hη_supp x hx
  rw [hJ_eq, ← integral_mul_const, ← h_fold]
  exact integral_mono_ae (hη_int.mul_const c) h_int.integral_prod_left
    (h_int.prod_right_ae.mono h_inner)

/-- One-sided Poisson summation on the adeles `𝔸 E` of a totally complex number field `E`, with the
diagonal embedding `toAdele` given by the chosen complex embeddings of `PlaceEmbedding`. Let `F ≥ 0`
be integrable and lower semicontinuous at each point of a finite set `T` of rational points
(elements of the image `ratAdeles E` of `E`). Put `F̂(ξ) = ∫ ψ(-toAdele ξ · x) F(x) dx`, where
`ψ = stdAddChar E` and `dx` is the measure `volume` on `𝔸 E`, for which `E` has covolume one (its
`quotMeasure` for `𝔸 E ⧸ E` has mass one); if `S` bounds `∑ ξ ∈ Y, ‖F̂(ξ)‖` for every finite set
`Y ⊂ E`, then `∑ t ∈ T, F t ≤ S`. -/
lemma IsDualFamily.sum_le_of_fourier {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (T : Finset (ratAdeles E)) (hT : ∀ t ∈ T, LowerSemicontinuousAt F t)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S) :
    ∑ t ∈ T, F t ≤ S := by
  -- Let `m < ∑ t ∈ T, F t`. Smooth `F` by a bump `η` on `𝔸 E ⧸ E` supported where the sum of the
  -- translates still exceeds `m`. With `J = ∫ η`, the value `∫ η F` is at least `J m` (fold over
  -- `E`) and at most `J S` (Fourier inversion on the compact quotient).
  refine le_of_forall_lt_imp_le_of_dense fun m hm ↦ ?_
  let W : Set (𝔸 E) := {x : 𝔸 E | ∀ᶠ y : 𝔸 E in nhds x, m < ∑ t ∈ T, F (t + y)}
  have h_lsc : LowerSemicontinuousAt (fun y : 𝔸 E ↦ ∑ t ∈ T, F (t + y)) 0 :=
    lowerSemicontinuousAt_sum fun t ht ↦ .comp (by simpa using hT t ht) (by fun_prop)
  obtain ⟨η, hη_one, hη_compact, hη_supp, hη_mem⟩ : ∃ η : C(𝔸 E ⧸ ratAdeles E, ℝ),
      Set.EqOn η 1 {0} ∧ IsCompact (tsupport η) ∧ tsupport η ⊆ QuotientAddGroup.mk '' W ∧
        ∀ q : 𝔸 E ⧸ ratAdeles E, η q ∈ Set.Icc 0 1 :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton
      (isOpenMap_coe W isOpen_setOfPred_eventually_nhds)
      (Set.singleton_subset_iff.2 ⟨0, h_lsc m (by simpa using hm), mk_zero _⟩)
  have hη_nonneg (q : 𝔸 E ⧸ ratAdeles E) : 0 ≤ η q := (hη_mem q).1
  have hη_sum (x : 𝔸 E) (hx : η x ≠ 0) :
      ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ m ≤ ∑ t ∈ T, F (t + u) := by
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ W, (u : 𝔸 E ⧸ ratAdeles E) = x := hη_supp (subset_closure hx)
    exact ⟨u, eq_iff_sub_mem.1 hux.symm, hu.self_of_nhds.le⟩
  set J : ℝ := ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤
  have hJ_pos : 0 < J := η.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    hη_compact hη_nonneg (by simp [hη_one rfl])
  refine le_of_mul_le_mul_left ?_ hJ_pos
  calc J * m ≤ ∫ x : 𝔸 E, η x * F x :=
      mul_le_integral_mul_of_le_sum hF hF_nonneg hη_nonneg hη_sum
    _ ≤ J * S := integral_mul_le_of_sum_norm_le hF hS hη_nonneg

end New
end OneSidedPoisson
