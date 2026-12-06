module

import Mathlib.Data.Rat.Cast.OfScientific
public import ConditionalH.Main
public import Galois.Interface.New.Interface.Galois.FromInterface
public import Galois.Proof.New.Interface.Galois.Discharge
public import Galois.Interface.Lib.ClassField.HeckeCharacter.Basic

/-!
# Sanity: the existing library implies (H)

(H) (`New.HypothesisH`) is consistent and nonvacuous: it holds, by the existing library. The route
is the design's route A, "H = 1 from the local lemma".

* `New.Data.hypothesisH_of_local`: (H) for `D` from a local twist at every `ι` of the shape of
  `New.Selmer.exists_mFoldTwist_hasDenominatorsLe`: coprime modulus, ramified inverse ratios of
  size at most `exp (e l)`, and `HasDenominatorsLe` with `β l`, where `∑ e ≤ x₁` and
  `∑ β ≤ denominatorBudget`.
  - ram: `eRam = e`.
  - gram: `ClearsProjection` → `IsComparisonOperator.norm_padic_det_liftCompression_le`, `β`.
  - main: the per-`ι` body of `New.Data.heightLe_inv_ratio` with the `ι`-independent `c₀` of
    `exists_isTestForm_le_norm_inner_trivialLift`; the flat ratio `ρ = q₂.ratio` is divided out
    with its local bound `‖ι ρ⁻¹‖ ≤ exp (e l)`. So `eMain = β + 2 e`, with sum at most
    `denominatorBudget + 2 x₁ ≤ 3 denominatorBudget`.
* `New.hypothesisH_of_galoisInput`: (H) from the Galois input. `New.hypothesisH`: (H), from the
  library (`New.galoisInput`). `New.riemannHypothesis_via_H`: RH by the (H) route.

This file uses the Galois input and its discharge, so it is outside the closure of
`New.riemannHypothesis_of_H`.
-/

@[expose] public section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange

variable {P : Parameters} {D : Data P}
  [D.profile.IsFullScale]

/-- **(H) from local twists** (route A of the design). Suppose that at every `ι` (prime `l`) some
`m`-fold twist `τ` has modulus prime to `l`, inverse ratios of ramified pairs of `ι`-adic size at
most `exp (e l)` (no multiplier), and denominators `HasDenominatorsLe` with `β l` for every `j`;
and that `∑_{l ∈ T} e l ≤ x₁` and `∑_{l ∈ T} β l ≤ denominatorBudget` over every finite set of
primes. Then (H) holds for `D`. -/
theorem hypothesisH_of_local {e β : ℕ → ℝ}
    (he : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ D.x₁)
    (hβ : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, β l ≤ D.denominatorBudget)
    (h_local : ∀ κ : PrimePadicIso, ∃ τ : D.MFoldTwist, Nat.Coprime κ.prime τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.iso (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (e κ.prime)) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.iso (τ.powTwist j) j (β κ.prime)) :
    D.HypothesisH := by
  -- The pair `q₂` with empty row over `D.chiM`, as in `heightLe_inv_ratio`; it is ramified.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, hχ₂, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp)
    (h_four_le.trans (Nat.le_mul_of_pos_left _ (by decide))) (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  have h_budget : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.denominatorBudget := D.le_of_hasLogBound
  have hx₁ : D.x₁ ≤ D.denominatorBudget := D.le_of_hasLogBound
  -- The `ι`-independent constants `c₀`, one for each main pair.
  choose c₀ hc₀_ne hc₀_small h_test using
    fun (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) ↦
      exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  choose τ hτ_cop hτ_ram hτ_den using h_local
  refine ⟨c₀, fun _ _ l ↦ β l + 2 * e l, fun _ _ _ l ↦ e l, fun _ l ↦ β l,
    fun j p hp ↦ ⟨hc₀_ne j p hp, fun σ ↦ (hc₀_small j p hp σ).trans (exp_le_exp.2 h_budget)⟩,
    fun j p _ T hT ↦ ?_, fun j p s _ T hT ↦ he T hT, fun j T hT ↦ hβ T hT, fun ι ↦ ⟨τ ι, ?_⟩⟩
  · rw [sum_add_distrib, ← mul_sum]
    linarith [hβ T hT, he T hT]
  refine
    { coprime := hτ_cop ι
      ram := fun j p s hp ↦ hτ_ram ι j p s hp
      main := fun j p hp ↦ ?_
      gram := fun j ↦ (isComparisonOperator_comparisonOp j).norm_padic_det_liftCompression_le
        ((τ ι).powTwist j) ι (hτ_cop ι) (hτ_den ι j).clearsProjection }
  -- Main pairs: the body of `heightLe_inv_ratio` at one `ι`.
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  set ϑ := (τ ι).powTwist j
  set φ := CriticalPair.trivialLift h_rank ϑ
  set ρ : ℂ := q₂.ratio ϑ
  have hρ : ρ ≠ 0 := q₂.ratio_ne_zero ϑ 1
  obtain ⟨Ξ, hΞ, h_le⟩ := @h_test j p hp ι.prime _ ⟨complexToCp ι.iso⟩ ϑ (hτ_cop ι)
  obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test j p hp ι.prime _
    ⟨(complexToCp ι.iso).comp starRingAut.toRingHom⟩ ϑ (hτ_cop ι)
  have h_both : ‖ι.iso (c₀ j p hp * star (c₀ j p hp) * ρ ^ 2)‖ *
      ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 ≤
        ‖ι.iso (inner ℂ Ξ φ * inner ℂ φ Ξ')‖ := by
    have h_mul : ‖ι.iso (c₀ j p hp * ρ)‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime) *
        (‖ι.iso (star (c₀ j p hp) * ρ)‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime)) ≤
        ‖ι.iso (inner ℂ Ξ φ)‖ * ‖ι.iso (inner ℂ φ Ξ')‖ := by
      simpa [φ, ρ, star_ratio] using
        mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    exact le_trans (le_of_eq (by ring)) h_mul
  -- The denominator of the line of `φ`.
  have h_proj : ‖ι.iso (inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ'))‖ ≤
      exp (β ι.prime) := by
    have h_line : (ℂ ∙ (lValueData h_rank ϑ).trivialLift) = ℂ ∙ φ :=
      (span_singleton_smul_eq
        (left_ne_zero_of_smul (trivialLift_ne_zero h_rank .one)).isUnit _).symm
    have h_proj_eq :
        (ℂ ∙ (lValueData h_rank ϑ).trivialLift).starProjection = (ℂ ∙ φ).starProjection := by
      have h_aux : ∀ {K₁ K₂ : Submodule ℂ (lValueData h_rank ϑ).descentPair.FormV}
          [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection],
          K₁ = K₂ → K₁.starProjection = K₂.starProjection := by
        rintro K _ _ _ rfl
        rfl
      exact h_aux h_line
    rw [← h_proj_eq]
    exact (hτ_den ι j).mainPair p hp hΞ hΞ'
  have hφ : φ ≠ 0 := trivialLift_ne_zero h_rank ϑ
  have h_norm : inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ') =
      inner ℂ Ξ φ * inner ℂ φ Ξ' / (‖φ‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  set N : ℝ := ‖ι.iso ((‖φ‖ : ℂ) ^ 2)‖
  have h_pairs : ‖ι.iso (inner ℂ Ξ φ * inner ℂ φ Ξ')‖ ≤ exp (β ι.prime) * N := by
    have h_sq : ((‖φ‖ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by simpa using hφ)
    have h_eq : inner ℂ Ξ φ * inner ℂ φ Ξ' =
        inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ') * (‖φ‖ : ℂ) ^ 2 := by
      rw [h_norm, div_mul_cancel₀ _ h_sq]
    rw [h_eq, map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right h_proj (norm_nonneg _)
  -- The flat ratio has `‖ι ρ‖ ≥ exp (-e l)`.
  have hr_pos : 0 < ‖ι.iso ρ‖ := norm_pos_iff.2 ((map_ne_zero _).2 hρ)
  have hr : (exp (e ι.prime))⁻¹ ≤ ‖ι.iso ρ‖ := by
    have h := hτ_ram ι j q₂ 1 h_ram
    rw [map_inv₀, norm_inv] at h
    exact inv_le_of_inv_le₀ hr_pos h
  set a : ℝ := ‖ι.iso (c₀ j p hp * star (c₀ j p hp))‖
  set L : ℝ := ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2
  have h_main : a * ‖ι.iso ρ‖ ^ 2 * L ≤ exp (β ι.prime) * N := by
    have h_split : ‖ι.iso (c₀ j p hp * star (c₀ j p hp) * ρ ^ 2)‖ = a * ‖ι.iso ρ‖ ^ 2 := by
      rw [map_mul (ι.iso) (c₀ j p hp * star (c₀ j p hp)), norm_mul, map_pow, norm_pow]
    rw [← h_split]
    exact h_both.trans h_pairs
  have ha : 0 ≤ a := norm_nonneg _
  have hL : 0 ≤ L := by positivity
  show a * L * exp (-(β ι.prime + 2 * e ι.prime)) ≤ N
  calc a * L * exp (-(β ι.prime + 2 * e ι.prime))
      = a * L * (exp (β ι.prime))⁻¹ * ((exp (e ι.prime))⁻¹) ^ 2 := by
        rw [show -(β ι.prime + 2 * e ι.prime) = -β ι.prime + (-e ι.prime + -e ι.prime) by ring,
          exp_add, exp_add, exp_neg, exp_neg]
        ring
    _ ≤ a * L * (exp (β ι.prime))⁻¹ * ‖ι.iso ρ‖ ^ 2 := by gcongr
    _ = (a * ‖ι.iso ρ‖ ^ 2 * L) * (exp (β ι.prime))⁻¹ := by ring
    _ ≤ (exp (β ι.prime) * N) * (exp (β ι.prime))⁻¹ := by gcongr
    _ = N := by field_simp

end New.Data

namespace New

open Selmer Real

/-- **(H) from the Galois input**: the local twists of `New.Selmer.exists_mFoldTwist_hasDenominatorsLe`
with `e l = twistError l D · log l` (sum at most `x₁` by `isNegligible_twistError`) and
`β l = (clearingBound D l + v_l(#StdClasses)) log l` (sum at most `denominatorBudget` by
`sum_clearingBound_add_padicValNat_le`). -/
theorem hypothesisH_of_galoisInput (G : GaloisInput) : HypothesisH := fun _ D ↦
  Data.hypothesisH_of_local (e := fun l ↦ (twistError l D : ℝ) * log l)
    (β := fun l ↦ clearingBound D l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l)
    (fun T hT ↦ ((isNegligible_twistError D).sum_mul_log_le T hT).trans D.le_of_hasLogBound)
    (sum_clearingBound_add_padicValNat_le D G)
    fun κ ↦
      have : ThePrime κ.prime := ⟨⟩
      exists_mFoldTwist_hasDenominatorsLe G D ⟨κ.iso⟩

/-- **(H) holds**, by the existing library (`New.galoisInput`): the hypothesis of
`New.riemannHypothesis_of_H` is consistent and nonvacuous. -/
theorem hypothesisH : HypothesisH := hypothesisH_of_galoisInput galoisInput

/-- The Riemann hypothesis by the (H) route: `New.riemannHypothesis_of_H` applied to
`New.hypothesisH`. -/
theorem riemannHypothesis_via_H : RiemannHypothesis := riemannHypothesis_of_H hypothesisH

end New
