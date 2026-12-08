module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
public import TauCeti.Analysis.LaplaceTransform.Basic
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Polar functions and logarithmic derivatives of Dirichlet L-functions

This part defines `New.IsPolar`, the condition that a Laplace-type transform of an error term
continues meromorphically with at most simple poles in the right half-plane. It also expresses
`∑ χ(n) Λ(n) n^{-s}` through the logarithmic derivative of `New.entireL χ` and identifies the
residues of that logarithmic derivative with the orders of the zeros of `New.entireL χ`.

## Main definitions and results

* `New.IsPolar`: `∫₀^∞ E(v) e^{(1-s)v} dv` (the Laplace transform `TauCeti.HasLaplace` of
  `E(v) e^v`) converges for `re s > 2` and continues to a function of `s` meromorphic on `re s > 0`
  with at most simple poles of residue (trailing coefficient) `r ρ` there.
* `New.isPolar_of_tendsto`: `IsPolar` from the limits of `(z - ρ) Φ(z)`.
* `New.entireL_ne_zero_iff`, `New.analyticOrderNatAt_entireL_eq_zero_iff`: zeros of `New.entireL χ`.
  The series `∑ χ(n) Λ(n) n^{-s}` and the residues of the logarithmic derivative are Tau Ceti's
  `DirichletCharacter.LSeriesHasSum_twist_vonMangoldt` and
  `DirichletCharacter.tendsto_sub_mul_logDeriv_entireLFunction`.

Notions from other files:
* `New.entireL`: Tau Ceti's `DirichletCharacter.entireLFunction`, equal to L(s, χ) if χ is not
  principal, and to the continuation of (s − 1)L(s, χ) if χ is principal.

## Relation to the literature

Known; Landau lemma: Tau Ceti `TauCeti.hasLaplace_toMeromorphicNFOn_of_ae_le_exp`.
-/

@[expose] public section

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-! ### Polar functions and Laplace integrals -/

/-- The transform `∫₀^∞ E(v) e^{(1-s)v} dv`, the Laplace transform of `E(v) e^v`, converges
absolutely for `re s > 2` and continues from there to a function `Φ` meromorphic on `re s > 0`
whose poles there are at most simple (order at least `-1`); for `re ρ > 0`, `r ρ` is the residue at
`ρ`, which is the trailing coefficient at a pole and `0` where there is no pole. For `E(v) = R(e^v)`
the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  ∃ Φ : ℂ → ℂ, MeromorphicOn Φ {s | 0 < s.re} ∧
    -- (a) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < s.re → TauCeti.HasLaplace (fun v ↦ ((E v * Real.exp v : ℝ) : ℂ)) s (Φ s)) ∧
    -- (b) at most simple poles in `re ρ > 0`, with residues `r ρ`
    ∀ ρ : ℂ, 0 < ρ.re → -1 ≤ meromorphicOrderAt Φ ρ ∧
      r ρ = if meromorphicOrderAt Φ ρ < 0 then meromorphicTrailingCoeffAt Φ ρ else 0

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^v` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  -- The integrand is bounded by `C * exp ((2 - re s) * v)`, whose exponent is negative.
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- Let `Φ` be meromorphic on `re s > 0`. If its value at `s` is the Laplace transform of `E`
at `s - 1` for `re s > 2`, and `(z - ρ) Φ(z) → r ρ` at every `ρ` with positive real part, then
`IsPolar E r`. The transform hypothesis includes absolute convergence. -/
lemma isPolar_of_tendsto {r Φ : ℂ → ℂ} (hΦ : MeromorphicOn Φ {s | 0 < s.re})
    (h_transform : ∀ s : ℂ, 2 < s.re →
      TauCeti.HasLaplace (fun v : ℝ ↦ (E v : ℂ)) (s - 1) (Φ s))
    (hΦ_res : ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))) :
    IsPolar E r := by
  refine ⟨Φ, hΦ, fun s hs ↦ ?_, fun ρ hρ ↦ ?_⟩
  · convert (h_transform s hs).cexp_mul_smul (s := s) (w := 1) using 1
    funext v
    simp only [one_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    exact mul_comm _ _
  -- Tau Ceti's residue API: the limit bounds the order below by `-1` and is the residue.
  have h_order : -1 ≤ meromorphicOrderAt Φ ρ :=
    TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul (hΦ_res ρ hρ)
  have h_res := TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hΦ ρ hρ) (hΦ_res ρ hρ)
  refine ⟨h_order, ?_⟩
  rw [← h_res]
  split_ifs with h_neg
  · -- A pole of order at least `-1` is simple, and there the residue is the trailing coefficient.
    have h_cover : (-1 : WithTop ℤ) ⋖ 0 := WithTop.coe_covBy_coe.2 (Order.covBy_succ (-1 : ℤ))
    have h_one : meromorphicOrderAt Φ ρ = (-1 : ℤ) := (h_cover.le_of_lt h_neg).antisymm h_order
    exact TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one h_one
  · exact TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hΦ ρ hρ) (not_lt.1 h_neg)

/-- If the summands indexed by the characters modulo `q` have norm at most `C`, then subtracting
`1` from their sum and dividing by `q.totient` gives norm at most `C + 1`. -/
lemma norm_sum_dirichletCharacter_sub_one_div_totient_le {q : ℕ} [NeZero q]
    {f : DirichletCharacter ℂ q → ℂ} {C : ℝ} (hf : ∀ χ, ‖f χ‖ ≤ C) :
    ‖((∑ χ, f χ) - 1) / (q.totient : ℂ)‖ ≤ C + 1 := by
  have h_card : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h_mean : ‖(∑ χ, f χ) / (q.totient : ℂ)‖ ≤ C := by
    rw [← h_card, ← Fintype.expect_eq_sum_div_card]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le ⟨1, Finset.mem_univ _⟩ fun χ _ ↦ hf χ)
  have hφ : (1 : ℝ) ≤ q.totient := mod_cast Nat.totient_pos.2 (NeZero.pos q)
  rw [sub_div]
  refine norm_sub_le_of_le h_mean ?_
  simpa only [norm_div, norm_one, Complex.norm_natCast] using div_le_self zero_le_one hφ

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  simpa only [smul_eq_mul, mul_comm] using (TauCeti.hasLaplace_pow k hs).integral_eq

/-! ### The logarithmic derivative of a Dirichlet L-function -/

/-- Away from `s = 1`, removing the possible pole preserves nonvanishing: for a Dirichlet character
`χ` and a complex number `s ≠ 1`, the entire function `entireL χ`, which is `L(s, χ)` or
`(s - 1) L(s, χ)`, is nonzero at `s` if and only if `L(s, χ)` is. -/
lemma entireL_ne_zero_iff (hs : s ≠ 1) : entireL χ s ≠ 0 ↔ χ.LFunction s ≠ 0 := by
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [entireL, DirichletCharacter.entireLFunction_one_apply hs, mul_ne_zero_iff]
    exact and_iff_right (sub_ne_zero.2 hs)
  · rw [entireL, DirichletCharacter.entireLFunction_of_ne_one hχ]

lemma analyticOrderNatAt_entireL_eq_zero_iff (s : ℂ) :
    analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0 := by
  rw [← (χ.analyticAt_entireLFunction s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (χ.analyticOrderAt_entireLFunction_ne_top s), Nat.cast_eq_zero]

end New
