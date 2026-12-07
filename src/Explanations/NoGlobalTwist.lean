import Galois.Interface.New.OneLift.HeckeValues.TwistedValueHeights
import TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula
import Strip.New.Reduction.PrimeSums

/-!
# No single global twist works for the main pairs

This file is not part of the proof: nothing in the proof imports it. It explains one feature of the
proof, that the twist of a regular family has to vary with the prime `ι` (`ABC.md`, Why the twist
varies with ι).

## Main results

* `New.Data.no_global_twist_rh`: on data of the RH profile, no twist `ξ` makes the constant family
  `θ ≡ ξ` regular (`New.Data.IsRegularFamily`). There is no hypothesis beyond the profile.
* `New.Data.no_constant_regular_family`: the same on any data satisfying the numeric gap
  `8 f < -mainPairHeightBound`.
* `New.Data.eight_f_lt_neg_mainPairHeightBound_of_rh`: the gap holds on the RH profile.

## The argument

1. *A constant twist passing coprimality is unramified* (`New.Data.Q_eq_empty_of_const`). A regular
   family is coprime to every prime `ι.prime`; for a constant family this forces `N(Q) = 1`, so
   `Q = ∅`. Ramified twists are excluded by this formal condition, not by size.
2. *Each twisted value is an untwisted value of another pair* (`New.Data.twistPair`). For `Q(ϑ) = ∅`
   the twisted pair `(ν ϑ, z)` is itself a critical pair, and its lift data are those of the
   untwisted lift (`New.Data.ratio_eq_div_twistPair`).
3. *Conjugates lie within `e^{±8f}`* (`New.Data.exp_neg_le_norm_map_ratio`). The conjugation lemma
   `New.Data.exists_norm_map_inner_trivialLift_eq_mul` has one constant for all pairs, so a conjugate
   of the ratio is a ratio of two Euler products at `z ≥ 2`, each within `e^{±4f}`.
4. *Contradiction with the product-formula gap.* For a regular family, the inverse main-pair ratio
   has height at most `mainPairHeightBound` (`New.Data.heightLe_inv_ratio_mainPairHeightBound`), so
   some conjugate is at least `e^{-mainPairHeightBound}`, which exceeds `e^{8f}` under the gap.

## Scope

* Main pairs only. The determinant half (the comparison-operator factors and the three factors at
  `z′ = 1`) is not covered, and nothing here counts how many twists suffice.
* On the strip profiles the gap fails, as it should: there the trivial twist works.
* At `ξ = 1` the result is weaker than the direct `0 ≤ mainPairHeightBound`; the content is the
  nontrivial unramified `ξ`.
-/

open Real Finset TauCeti TauCeti.PrimePadicIso
open scoped ComplexOrder

namespace New.Data

variable {P : Parameters} {D : Data P}

/-! ## Conjugates of an unramified ratio -/

section Conjugates

open Fintype CriticalPair

variable {n : Type} [Fintype n] [DecidableEq n]

lemma levelPlaces_eq_one_of_Q_eq_empty (ϑ : D.TameChar) (hQ : ϑ.Q = ∅) :
    D.levelPlaces ϑ = D.levelPlaces .one := by
  obtain ⟨χ, Q, t, hw, ht, hs, hc⟩ := ϑ
  change Q = ∅ at hQ
  subst hQ
  rfl

/-- For an unramified tame character `ϑ` (`Q = ∅`), the critical pair `(ν ϑ, z)`. -/
noncomputable def twistPair (p : D.CriticalPair) (ϑ : D.TameChar) (hQ : ϑ.Q = ∅) :
    D.CriticalPair where
  character := p.character * ϑ.toAutChar
  negWeight := p.negWeight
  tamePart := p.tamePart * ϑ.tamePart
  z := p.z
  hasWeight := by simpa using p.hasWeight.mul ϑ.hasWeight
  tamePart_eq_one w hw := by
    simp [p.tamePart_eq_one w hw, ϑ.tamePart_eq_one w (by simp [hQ])]
  z_mem := p.z_mem
  le_negWeight := p.le_negWeight
  negWeight_le := p.negWeight_le

omit [DecidableEq n] in
lemma lValueData_eq_twistPair {p : D.CriticalPair} (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (hQ : ϑ.Q = ∅) :
    lValueData H ϑ = lValueData (p := twistPair p ϑ hQ) H .one := by
  have hL := levelPlaces_eq_one_of_Q_eq_empty ϑ hQ
  show LValueData.mk _ _ _ _ _ _ _ = LValueData.mk _ _ _ _ _ _ _
  congr 1
  · simp [twistPair, toAutChar_one_and_toTwist_one_and_Q_one]
  · funext w; simp [twistPair]; rfl

lemma norm_trivialLift_twistPair {p : D.CriticalPair} (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (hQ : ϑ.Q = ∅) :
    ‖trivialLift H ϑ‖ = ‖trivialLift (p := twistPair p ϑ hQ) H .one‖ := by
  simp only [trivialLift, norm_smul]
  congr 1
  exact congrArg (fun X : LValueData D.E n ↦ ‖X.trivialLift‖) (lValueData_eq_twistPair H ϑ hQ)

/-- For `Q(ϑ) = ∅`, the twisted ratio is a ratio of squared norms of two untwisted lifts. -/
lemma ratio_eq_div_twistPair {p : D.CriticalPair} (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (hQ : ϑ.Q = ∅) :
    p.ratio ϑ = (‖trivialLift (p := twistPair p ϑ hQ) H .one‖ ^ 2 : ℂ) /
      (‖trivialLift H .one‖ ^ 2 : ℂ) := by
  rw [ratio_eq_algPart_div H, algPart, algPart, norm_trivialLift_twistPair H ϑ hQ]
  simp [TameChar.normQ, hQ, toAutChar_one_and_toTwist_one_and_Q_one]

/-- Cancelling the common factors `A B C E T` in a ratio of norms of products. -/
private lemma norm_div_norm_cancel (A B C E L L' T : ℂ) (h : A * B * C * E * L * T ≠ 0) :
    ‖A * B * C * E * L' * T‖ / ‖A * B * C * E * L * T‖ = ‖L'‖ / ‖L‖ := by
  have hX : A * B * C * E * T ≠ 0 := by
    intro h0; apply h
    rw [show A * B * C * E * L * T = (A * B * C * E * T) * L by ring, h0, zero_mul]
  rw [show A * B * C * E * L' * T = (A * B * C * E * T) * L' by ring,
    show A * B * C * E * L * T = (A * B * C * E * T) * L by ring, norm_mul (A * B * C * E * T) L',
    norm_mul (A * B * C * E * T) L, mul_div_mul_left _ _ (norm_ne_zero_iff.2 hX)]

/-- Cancelling the common factor `x y (w a)` in a real ratio. -/
private lemma div_cancel_common (x y w a N N' : ℝ) (h : x * y * (w * a) ≠ 0) :
    x * y * (w * a * N') / (x * y * (w * a * N)) = N' / N := by
  rw [show x * y * (w * a * N') = (x * y * (w * a)) * N' by ring,
    show x * y * (w * a * N) = (x * y * (w * a)) * N by ring, mul_div_mul_left _ _ h]

omit [DecidableEq n] in
/-- **Euler-product size of an `L`-value at `k ≥ 2`**: it is nonzero and within `e^{±4f}`. -/
lemma abs_log_norm_L_le_of_data (Y : LValueData D.E n) {k : ℕ} (hk : 2 ≤ k) :
    Y.u1Char⁻¹.L Y.places k ≠ 0 ∧ |log ‖Y.u1Char⁻¹.L Y.places k‖| ≤ 4 * D.f := by
  have h := eulerProd_ne_zero_and_abs_log_norm_le
    (Y.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le (S := Set.conjClosure Y.places)) le_rfl
      (mod_cast hk : (2 : ℝ) ≤ k)
  rw [AutChar.L]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  norm_num [finrank_eq_two_mul_card_infinitePlace, ← mul_assoc]

/-- Two lift data on the same places with the same row lengths: their squared lift norms differ by
the ratio of their `L`-values. -/
lemma norm_inner_div_eq (Y Y' : LValueData D.E n) (hS : Y.toLevelPlaces = D.levelPlaces .one)
    (hS' : Y'.toLevelPlaces = D.levelPlaces .one) (hrow : Y.rowLength = Y'.rowLength)
    {k : ℕ} (h_rank : 2 * k = card n) (hk : 1 < k) :
    ‖inner ℂ Y'.trivialLift Y'.trivialLift‖ / ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
      ‖Y'.u1Char⁻¹.L Y'.places k‖ / ‖Y.u1Char⁻¹.L Y.places k‖ := by
  obtain ⟨S, rl, μ, tp, hw, hc, hu⟩ := Y
  obtain ⟨S', rl', μ', tp', hw', hc', hu'⟩ := Y'
  change S = _ at hS
  change S' = _ at hS'
  change rl = rl' at hrow
  subst hS hS' hrow
  obtain ⟨-, e1⟩ := LValueData.inner_trivialLift_self_eq_L
    (X := ⟨D.levelPlaces .one, rl, μ, tp, hw, hc, hu⟩) h_rank hk
  obtain ⟨-, e2⟩ := LValueData.inner_trivialLift_self_eq_L
    (X := ⟨D.levelPlaces .one, rl, μ', tp', hw', hc', hu'⟩) h_rank hk
  have hne := ((D.exists_log_norm_inner_trivialLift_eq n (D.levelPlaces .one) ⟨nofun⟩).choose_spec
    ⟨D.levelPlaces .one, rl, μ, tp, hw, hc, hu⟩ k rfl h_rank.symm hk).1
  rw [e1] at hne
  rw [e1, e2]
  exact norm_div_norm_cancel _ _ _ _ _ _ _ hne

/-- **Conjugates over `K` of an unramified ratio lie within `e^{±8f}`**, for any pair of lift rank
`n`. -/
lemma abs_log_norm_map_ratio_le {p : D.CriticalPair} (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (hQ : ϑ.Q = ∅) (σ : Gal(ℂ/P.K)) : |log ‖σ (p.ratio ϑ)‖| ≤ 8 * D.f := by
  set p'' := twistPair p ϑ hQ
  have H'' : p''.HasLiftRank n := H
  obtain ⟨a, ha, h_conj⟩ := exists_norm_map_inner_trivialLift_eq_mul D n σ
  obtain ⟨Y, hYS, hYrow, hY⟩ := h_conj p H
  obtain ⟨Y', hYS', hYrow', hY'⟩ := h_conj p'' H''
  have e := norm_trivialLift_sq_eq_mul_inner H .one
  have e' := norm_trivialLift_sq_eq_mul_inner H'' .one
  dsimp only at e e' hY hY'
  have hrow : Y.rowLength = Y'.rowLength := by
    funext τ
    obtain ⟨τ, rfl⟩ := (Parameters.placePerm D.towerExp σ).surjective τ
    exact (hYrow τ).trans (hYrow' τ).symm
  have hdiv := norm_inner_div_eq Y Y' hYS hYS' hrow H.1.symm H.2
  have hpre : ‖σ ((‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ) : ℂ)‖ *
      ‖σ ((D.M : ℂ) ^ p.rowLengthSum)‖ *
      ((√(P.bigOmega D.towerExp))⁻¹ ^ (2 * p.rowLengthSum) * a) ≠ 0 := by
    have hΩ : 0 < P.bigOmega D.towerExp := Parameters.bigOmega_pos
    have hM0 : D.M ≠ 0 := (NeZero.pos D.M).ne'
    simp [hM0, ha.ne', Real.sqrt_eq_zero', not_le.2 hΩ]
  have hratio : ‖σ (p.ratio ϑ)‖ = ‖Y'.u1Char⁻¹.L Y'.places p.z‖ / ‖Y.u1Char⁻¹.L Y.places p.z‖ := by
    rw [ratio_eq_div_twistPair H ϑ hQ, map_div₀, norm_div, e, e', map_mul, map_mul, map_mul,
      map_mul, norm_mul, norm_mul, norm_mul, norm_mul, hY, hY', ← hdiv]
    exact div_cancel_common _ _ _ _ _ _ hpre
  obtain ⟨hL, hb⟩ := abs_log_norm_L_le_of_data Y H.2
  obtain ⟨hL', hb'⟩ := abs_log_norm_L_le_of_data Y' H.2
  rw [hratio, log_div (norm_ne_zero_iff.2 hL') (norm_ne_zero_iff.2 hL)]
  rw [abs_le] at hb hb' ⊢
  constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2]

/-- **Every `Aut ℂ`-conjugate of an unramified ratio is at least `e^{-8f}`.** -/
lemma exp_neg_le_norm_map_ratio {p : D.CriticalPair} (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (hQ : ϑ.Q = ∅) (σ : ℂ ≃+* ℂ) : exp (-(8 * D.f)) ≤ ‖σ (p.ratio ϑ)‖ := by
  obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
  have hb := (abs_le.1 (abs_log_norm_map_ratio_le H ϑ hQ σ')).1
  have hpos : 0 < ‖σ (p.ratio ϑ)‖ :=
    norm_pos_iff.2 ((map_ne_zero σ).2 (p.ratio_ne_zero ϑ 1))
  rw [hσ'] at hpos ⊢
  calc exp (-(8 * D.f)) ≤ exp (log ‖σ' (p.ratio ϑ)‖) := exp_le_exp.2 hb
    _ = _ := exp_log hpos

/-- **Every `Aut ℂ`-conjugate of an unramified inverse ratio is at most `e^{8f}`.** -/
lemma norm_map_inv_ratio_le {p : D.CriticalPair} (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (hQ : ϑ.Q = ∅) (σ : ℂ ≃+* ℂ) : ‖σ (p.ratio ϑ)⁻¹‖ ≤ exp (8 * D.f) := by
  rw [map_inv₀, norm_inv]
  calc ‖σ (p.ratio ϑ)‖⁻¹ ≤ (exp (-(8 * D.f)))⁻¹ :=
        inv_anti₀ (exp_pos _) (exp_neg_le_norm_map_ratio H ϑ hQ σ)
    _ = exp (8 * D.f) := by rw [exp_neg, inv_inv]

end Conjugates

/-! ## A constant twist passing coprimality is unramified -/

/-- **A constant family coprime to every prime has empty modulus.** Every prime `p` is
`ι.prime` for some `ι` (a field isomorphism `ℂ ≃ ℂ_p`), so `N(Q)` has no prime factor. -/
theorem Q_eq_empty_of_const (ξ : D.MFoldTwist)
    (h : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime ξ.normQ) : ξ.Q = ∅ := by
  have h_one : ξ.normQ = 1 := by
    by_contra hne
    have hp : (Nat.minFac ξ.normQ).Prime := Nat.minFac_prime hne
    have : Fact (Nat.minFac ξ.normQ).Prime := ⟨hp⟩
    obtain ⟨σ, -⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap
      (Nat.minFac ξ.normQ) (PadicAlgCl (Nat.minFac ξ.normQ)) (Rat.castHom ℂ)
    have hc := h ⟨Nat.minFac ξ.normQ, σ.symm⟩
    exact hp.one_lt.ne' (hc.eq_one_of_dvd (Nat.minFac_dvd _))
  refine Finset.eq_empty_of_forall_notMem fun w hw ↦ ?_
  have h_dvd : w.q ∣ ξ.normQ := Finset.dvd_prod_of_mem _ hw
  rw [h_one, Nat.dvd_one] at h_dvd
  exact (lt_irrefl 1) (h_dvd ▸ w.one_lt_q)

/-! ## The product-formula gap -/

/-- **No single global twist, under the numeric gap.** If `8 f < -mainPairHeightBound` and lift `j`
has a main pair, no twist `ξ` makes the constant family `θ ≡ ξ` regular: `ξ` is unramified
(`Q_eq_empty_of_const`), so every conjugate of the inverse main-pair ratio is at most `e^{8f}`
(`norm_map_inv_ratio_le`), while the product formula forces one to be at least
`e^{-mainPairHeightBound}`. -/
theorem no_constant_regular_family (hgap : 8 * D.f < -D.mainPairHeightBound)
    (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) (ξ : D.MFoldTwist) :
    ¬ D.IsRegularFamily fun _ ↦ ξ := by
  intro hθ
  have hQ : (ξ.powTwist j).Q = ∅ := Q_eq_empty_of_const ξ hθ.coprime
  have := (D.heightLe_inv_ratio_mainPairHeightBound hθ j p hp).neg_le_of_norm_map_le
    (inv_ne_zero (p.ratio_ne_zero _ 1)) (norm_map_inv_ratio_le hp.hasLiftRank _ hQ)
  exact this.not_gt hgap

section Gap

open TauCeti.OneSidedBound (towerDeg)

/-- **The gap holds on the RH profile.** `h_dir ≥ b · towerDeg s` (`directionAmount_mem_Icc`,
`card_aPlaces`), and every term of `8 f + mainPairHeightBound + h_dir` is smaller on the logarithmic
scale (the `HasLogBound` instances), using `logM = log x / 2` and `logR = 3 log x`. The binding term
is `2 denominatorBudget`, which needs `logM + logR > log x + 3.2 log log b + C`; that fails on the
strip profiles. -/
theorem eight_f_lt_neg_mainPairHeightBound_of_rh (hrh : D.profile = .rh) :
    8 * D.f < -D.mainPairHeightBound := by
  have hM : D.logM = D.logX / 2 := by simp [logM, hrh, ExponentProfile.rh]
  have hR : D.logR = 3 * D.logX := by simp [logR, hrh, ExponentProfile.rh]; ring
  have h_dir : D.b * (towerDeg D.towerExp : ℝ) ≤ D.directionAmount := by
    have := D.directionAmount_mem_Icc.1
    rwa [card_aPlaces] at this
  have h_lt : 8 * (D.f : ℝ) + 2 * (D.f * D.a * D.logB ^ 3 / (D.m * D.k)) +
      2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) + 2 * D.x₁ <
      D.b * (towerDeg D.towerExp : ℝ) :=
    D.lt_of_hasLogBound (by
      obtain ⟨⟨_, _, _, _⟩, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _⟩⟩ :=
        New.Data.scale_inequalities' D
      simp only [Bool.false_eq_true, ↓reduceIte, max_def, Nat.cast_ofNat]
      split_ifs
      all_goals linarith)
  rw [mainPairHeightBound, denominatorBudget, errorUnit]
  linarith

end Gap

/-- **No single global twist on the RH profile.** For data of the RH profile, no twist `ξ` makes
the constant family `θ ≡ ξ` regular. The main pair used is the lower point of the exchange pair at
lift `1`. -/
theorem no_global_twist_rh (hrh : D.profile = .rh) (ξ : D.MFoldTwist) :
    ¬ D.IsRegularFamily fun _ ↦ ξ := by
  have hm := D.ten_thousand_le_m
  have hk := D.hundred_mul_m_le_k
  let j : D.LiftIndex := ⟨1, by simp [LiftIndex]; omega⟩
  exact no_constant_regular_family (eight_f_lt_neg_mainPairHeightBound_of_rh hrh) j _
    (isMainPair_lowerPoint_exchangePair_none j (z := D.mainPairPoint)
      (by simp only [Finset.mem_Ioc, mainPairPoint]; omega)) ξ

end New.Data
