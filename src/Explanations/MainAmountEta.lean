import ConditionalH.Gateway
import Explanations.NoGlobalTwist

/-!
# The main amount sits in the untwisted rank-one norms

This file is not part of the proof: nothing in the proof imports it. It records, as checked
statements, an observation about the Galois input of this proof (Levent Alpöge's proof of GRH,
with Claude): the main amount is already visible in the untwisted lift. The statement is Galois-free and rank one: it is
assembled from the archimedean size of the untwisted lift (`New.Data.heightLe_norm_trivialLift_sq`),
the forced divisibility (`New.Data.sum_localPrimeSumTotal_mul_log_le`) and the product formula
(`TauCeti.PrimePadicIso.HeightLe.neg_le_of_norm_map_le`).

## The fact

Let `p` be a main pair for lift `j` and `φ₁` its untwisted lift (`trivialLift … TameChar.one`), and
write `N = ‖φ₁‖²`, `B₀ = denominatorBudget`. Beyond the forced divisibility `2 F(ℓ)`
(`F = localPrimeSumTotal`), the `ℓ`-adic divisibility of `N` summed over `ℓ` with weight `log ℓ` is
at least `directionAmount − O(B₀)`. In the form proved here: if at every `ι` over `ℓ`

  `‖ι (c₀ c̄₀)‖ · ℓ^(-2 F(ℓ)) · e^(-γ ℓ) ≤ ‖ι N‖`,

for a multiplier `c₀ ≠ 0` with conjugates at most `e^A`, then every finite sum of the `γ ℓ` that is
bounded by `G` has `directionAmount ≤ B₀ + 2 A + G`. Here `γ ℓ` is any upper bound, in nats, on the
divisibility of `N` at `ℓ` beyond the forced part and `c₀`; so the unforced divisibility totals at
least `directionAmount − B₀ − 2 A`.

The proof: `N` has height at most `B₀ − ∑ jetSize` (the archimedean side: its conjugates are large),
the hypothesis gives `N⁻¹` height at most `2 A + ∑ primeSum + G`, and by the product formula the
product `1` has nonnegative height. As `directionAmount = ∑ (jetSize − primeSum)` this is the claim.

## Main results

* `New.Data.directionAmount_le_of_norm_trivialLift_sq_ge`: the fact above, for any `c₀`, `A`, `γ`
  and `G`.
* `New.Data.directionAmount_le_of_lineDenominator_one`: the same for the congruence number `η₁` of
  the untwisted line `ℂ φ₁`, read as the denominator of `⟨pr Ξ, pr Ξ'⟩` over pairs of test forms
  (the `mainPair` clause of the denominator bounds, at the trivial twist). With the sharpness lemma
  `New.Data.exists_isTestForm_le_norm_inner_trivialLift` at `ϑ = 1`, which needs no hypothesis, any
  bound `β` on these denominators has total at least
  `directionAmount − B₀ − 2 (f m b / k + 3 x³⁴)`. Since `‖φ₁‖² = |c|² η₁` and the content `c` is
  paid by the forced part and `c₀`, this is where the main amount lives.
* `New.Data.directionAmount_le_of_rankOneTargetAbs_one`: the trivial twist meets the absolute
  rank-one target of (H) (`New.Data.RankOneTargetAbs` along `θ ≡ 1`) only if
  `directionAmount ≤ 6 B₀`.
* `New.Data.six_mul_denominatorBudget_lt_directionAmount_of_rh`,
  `New.Data.not_rankOneTargetAbs_one_of_rh`: on the RH profile `6 B₀ < directionAmount`, so the
  trivial twist fails the target there. This is why the twists of (H) vary with `ℓ`: any one twist
  carries a total unforced mass of about `directionAmount`, and the per-prime choice moves it away
  from each `ℓ` in turn (`Explanations/NoGlobalTwist.lean` for the nontrivial unramified twists).

## Scope

* Rank one, main pairs, the untwisted lift only. Nothing here locates the mass at particular primes,
  and nothing here is used by the proof.
* The lower bound is exactly as sharp as its inputs: `B₀` from the archimedean size of `‖φ₁‖²`
  (`heightLe_norm_trivialLift_sq`) and `2 A` from the multiplier. On the RH profile both are smaller
  than `directionAmount` by a power of `x`.
-/

open Real Finset Fintype TauCeti TauCeti.PrimePadicIso Submodule

namespace New.Data

open CriticalPair

variable {P : Parameters} {D : Data P}

/-! ## The core inequality -/

/-- **The inverse untwisted norm from a lower bound.** If `‖ι (c₀ c̄₀)‖ ℓ^(-2F) e^(-γ ℓ) ≤ ‖ι N‖`
at every `ι`, for `N = ‖φ₁‖²`, a multiplier `c₀ ≠ 0` with conjugates at most `e^A` and losses with
`∑_{ℓ ∈ T} γ ℓ ≤ G`, then `N⁻¹` has height at most `2 A + ∑ primeSum + G`. The same argument as
`New.Data.heightLe_inv_norm_trivialLift_sq_of_rankOneTargetAbs`, with the budgets left free. -/
lemma heightLe_inv_norm_trivialLift_sq_one_of_le {j : ℕ} {p : D.CriticalPair}
    (hp : p.IsMainPair j) {c₀ : ℂ} {A G : ℝ} {γ : ℕ → ℝ} (hc₀_ne : c₀ ≠ 0)
    (hc₀_le : ∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp A)
    (hγ_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, γ l ≤ G)
    (h_main : ∀ ι : PrimePadicIso,
      ‖ι.iso (c₀ * star c₀)‖ * ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 *
          exp (-γ ι.prime) ≤
        ‖ι.iso ((‖CriticalPair.trivialLift hp.hasLiftRank TameChar.one‖ : ℂ) ^ 2)‖) :
    HeightLe (fun _ : PrimePadicIso ↦
        ((‖CriticalPair.trivialLift hp.hasLiftRank TameChar.one‖ : ℂ) ^ 2)⁻¹)
      (2 * A + ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + G) := by
  have hH : c₀ * star c₀ ≠ 0 := mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne)
  refine .of_mul_le (H := c₀ * star c₀) (α := A + A) hH
    (fun σ ↦ ?_) (fun l ↦ 2 • (D.localPrimeSumTotal l * log l) + γ l) (fun ι ↦ ?_)
    fun T hT ↦ ?_
  · rw [exp_add, map_mul]
    exact norm_mul_le_of_le (hc₀_le σ) (hc₀_le (.trans starRingAut σ))
  · set X : ℝ := 2 • (D.localPrimeSumTotal ι.prime * log ι.prime)
    set a : ℝ := ‖ι.iso (c₀ * star c₀)‖
    set N : ℝ := ‖ι.iso ((‖CriticalPair.trivialLift hp.hasLiftRank TameChar.one‖ : ℂ) ^ 2)‖
    have h_exp : ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 = (exp X)⁻¹ := by
      rw [rpow_def_of_pos (mod_cast ι.fact_prime.out.pos), Real.exp_nsmul, ← inv_pow,
        ← Real.exp_neg, mul_neg, mul_comm]
    have hm : a * (exp X)⁻¹ * exp (-γ ι.prime) ≤ N := by
      have := h_main ι
      rwa [h_exp] at this
    have ha : a ≤ N * exp (X + γ ι.prime) := by
      have h_mul := mul_le_mul_of_nonneg_right hm (exp_pos (X + γ ι.prime)).le
      calc a = a * (exp X)⁻¹ * exp (-γ ι.prime) * exp (X + γ ι.prime) := by
            rw [exp_add, exp_neg]
            field_simp
        _ ≤ N * exp (X + γ ι.prime) := h_mul
    have ha_pos : 0 < a := by
      refine norm_pos_iff.2 fun h0 ↦ hH ?_
      simpa using h0
    have hN : 0 < N := by
      by_contra hN
      have hN0 : N = 0 := le_antisymm (not_lt.1 hN) (norm_nonneg _)
      rw [hN0, zero_mul] at ha
      linarith
    rw [map_mul, norm_mul, map_inv₀, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hN]
    linarith [ha, mul_comm N (exp (X + γ ι.prime))]
  · rw [sum_add_distrib]
    linarith only [D.sum_localPrimeSumTotal_mul_log_le T hT, hγ_sum T hT]

/-- **The main amount sits in `‖φ₁‖²`.** Let `p` be a main pair for `j`, `φ₁` its untwisted lift
and `N = ‖φ₁‖²`. Suppose that at every `ι` over `ℓ`
`‖ι (c₀ c̄₀)‖ · ℓ^(-2 F(ℓ)) · e^(-γ ℓ) ≤ ‖ι N‖`, with `c₀ ≠ 0` of conjugates at most `e^A` and
`∑_{ℓ ∈ T} γ ℓ ≤ G` for every finite set `T` of primes: `γ ℓ` bounds, in nats, the divisibility of
`N` at `ℓ` beyond the forced part `2 F(ℓ)` and the multiplier. Then
`directionAmount ≤ denominatorBudget + 2 A + G`: the unforced divisibility of `N`, summed over `ℓ`
with weight `log ℓ`, is at least `directionAmount − denominatorBudget − 2 A`. Galois-free: the
archimedean size of `N` (`heightLe_norm_trivialLift_sq`), the forced part
(`sum_localPrimeSumTotal_mul_log_le`) and the product formula. -/
theorem directionAmount_le_of_norm_trivialLift_sq_ge {j : ℕ} {p : D.CriticalPair}
    (hp : p.IsMainPair j) {c₀ : ℂ} {A G : ℝ} {γ : ℕ → ℝ} (hc₀_ne : c₀ ≠ 0)
    (hc₀_le : ∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp A)
    (hγ_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, γ l ≤ G)
    (h_main : ∀ ι : PrimePadicIso,
      ‖ι.iso (c₀ * star c₀)‖ * ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 *
          exp (-γ ι.prime) ≤
        ‖ι.iso ((‖CriticalPair.trivialLift hp.hasLiftRank TameChar.one‖ : ℂ) ^ 2)‖) :
    D.directionAmount ≤ D.denominatorBudget + 2 * A + G := by
  have hφ : (‖CriticalPair.trivialLift hp.hasLiftRank TameChar.one‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simp)
  have h_one : HeightLe (fun _ : PrimePadicIso ↦ (1 : ℂ))
      ((D.denominatorBudget - ∑ τ : D.Φ, D.jetSize (D.weight τ)) +
        (2 * A + ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + G)) := by
    refine ((heightLe_norm_trivialLift_sq hp).mul
      (heightLe_inv_norm_trivialLift_sq_one_of_le hp hc₀_ne hc₀_le hγ_sum h_main)).mono le_rfl
      fun ι ↦ le_of_eq ?_
    congr 2
    simp only [Pi.mul_apply]
    exact (mul_inv_cancel₀ hφ).symm
  have h := h_one.neg_le_of_norm_map_le one_ne_zero (a := 0) fun σ ↦ by simp
  rw [directionAmount, sum_sub_distrib]
  linarith only [h]

/-! ## The congruence number of the untwisted line -/

/-- At the trivial twist the ratio of a pair is `1`. -/
lemma CriticalPair.ratio_one (q : D.CriticalPair) : q.ratio TameChar.one = 1 := by
  have h_den : q.character⁻¹.L {w | D.IsChosen w} q.z ≠ 0 := by
    simpa [toAutChar_one_and_toTwist_one_and_Q_one] using q.L_mul_zpow_inv_ne_zero .one 0
  simp [CriticalPair.ratio, toAutChar_one_and_toTwist_one_and_Q_one, h_den]

/-- **The main amount sits in the congruence number `η₁`.** Let `p` be a main pair for `j` and
`φ₁` its untwisted lift. Suppose `β ℓ` bounds the denominator of the line `ℂ φ₁` at `ℓ`: for every
`ι` over `ℓ` and test forms `Ξ`, `Ξ'` at `ℓ`, `‖ι ⟨pr Ξ, pr Ξ'⟩‖ ≤ e^(β ℓ)`, with `pr` the
orthogonal projection to `ℂ φ₁` (the `mainPair` clause of the denominator bounds at the trivial
twist). If `∑_{ℓ ∈ T} β ℓ ≤ G` for every finite set `T` of primes, then
`directionAmount ≤ denominatorBudget + 2 (f m b / k + 3 x³⁴) + G`. No hypothesis beyond the bound
`β`: the lower bound on `⟨Ξ, φ₁⟩` is the sharpness lemma
`exists_isTestForm_le_norm_inner_trivialLift` at `ϑ = 1`, where the ratio is `1`. -/
theorem directionAmount_le_of_lineDenominator_one {j : D.LiftIndex} {p : D.CriticalPair}
    (hp : p.IsMainPair j) {β : ℕ → ℝ} {G : ℝ}
    (hβ_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, β l ≤ G)
    (hβ : ∀ (ι : PrimePadicIso)
      (Ξ Ξ' : (lValueData hp.hasLiftRank TameChar.one).descentPair.FormV),
      (lValueData hp.hasLiftRank TameChar.one).descentPair.IsTestForm ι.prime Ξ →
      (lValueData hp.hasLiftRank TameChar.one).descentPair.IsTestForm ι.prime Ξ' →
      ‖ι.iso (inner ℂ
        ((ℂ ∙ CriticalPair.trivialLift hp.hasLiftRank TameChar.one).starProjection Ξ)
        ((ℂ ∙ CriticalPair.trivialLift hp.hasLiftRank TameChar.one).starProjection Ξ'))‖ ≤
        exp (β ι.prime)) :
    D.directionAmount ≤
      D.denominatorBudget + 2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) + G := by
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, -, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp)
    (h_four_le.trans (Nat.le_mul_of_pos_left _ (by decide))) (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  obtain ⟨c₀, hc₀_ne, hc₀_small, h_test⟩ := exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  set φ := CriticalPair.trivialLift h_rank TameChar.one
  have hφ : φ ≠ 0 := trivialLift_ne_zero h_rank TameChar.one
  have h_cop (l : ℕ) : l.Coprime (1 : D.Twist).normQ := by
    simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
  refine directionAmount_le_of_norm_trivialLift_sq_ge hp hc₀_ne hc₀_small hβ_sum fun ι ↦ ?_
  obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.prime _ ⟨complexToCp ι.iso⟩ 1 (h_cop _)
  obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.prime _ ⟨(complexToCp ι.iso).comp starRingAut.toRingHom⟩
    1 (h_cop _)
  rw [q₂.ratio_one, mul_one] at h_le h_le'
  -- Multiply the bounds at `ι` and at its conjugate.
  have h_both : ‖ι.iso (c₀ * star c₀)‖ * ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 ≤
      ‖ι.iso (inner ℂ Ξ φ * inner ℂ φ Ξ')‖ := by
    have h_mul : ‖ι.iso c₀‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime) *
        (‖ι.iso (star c₀)‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime)) ≤
        ‖ι.iso (inner ℂ Ξ φ)‖ * ‖ι.iso (inner ℂ φ Ξ')‖ := by
      simpa [φ] using mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, norm_mul] at h_mul ⊢
    exact le_trans (le_of_eq (by ring)) h_mul
  -- `⟨Ξ, φ⟩ ⟨φ, Ξ'⟩ = ⟨pr Ξ, pr Ξ'⟩ ‖φ‖²`.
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
    exact mul_le_mul_of_nonneg_right (hβ ι Ξ Ξ' hΞ hΞ') (norm_nonneg _)
  set a : ℝ := ‖ι.iso (c₀ * star c₀)‖
  set L : ℝ := ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2
  show a * L * exp (-β ι.prime) ≤ N
  calc a * L * exp (-β ι.prime) = (a * L) * (exp (β ι.prime))⁻¹ := by rw [exp_neg]
    _ ≤ (exp (β ι.prime) * N) * (exp (β ι.prime))⁻¹ :=
        mul_le_mul_of_nonneg_right (h_both.trans h_pairs) (inv_nonneg.2 (exp_pos _).le)
    _ = N := by field_simp

/-! ## The trivial twist and the target of (H) -/

/-- The `j`-th power of the trivial `m`-fold twist is the trivial tame character. -/
lemma MFoldTwist.powTwist_one_toTameChar (j : D.LiftIndex) :
    ((1 : D.MFoldTwist).powTwist j).toTameChar = TameChar.one := by
  have h_ext : ∀ {ϑ ϑ' : D.TameChar}, ϑ.toAutChar = ϑ'.toAutChar → ϑ.Q = ϑ'.Q →
      ϑ.tamePart = ϑ'.tamePart → ϑ = ϑ' := by
    rintro ⟨⟩ ⟨⟩ h₁ h₂ h₃
    cases h₁; cases h₂; cases h₃; rfl
  refine h_ext ?_ rfl ?_
  · show (1 : D.Twist).toAutChar ^ (j : ℕ) = (1 : D.Twist).toAutChar
    rw [Twist.toAutChar_one, one_pow]
  · show (1 : D.Twist).tamePart ^ (j : ℕ) = (1 : D.Twist).tamePart
    exact one_pow _

/-- **The trivial twist meets the rank-one target only if `directionAmount ≤ 6 B₀`.** The absolute
rank-one target of (H) (`RankOneTargetAbs`) along the constant family `θ ≡ 1` is the lower bound of
`directionAmount_le_of_norm_trivialLift_sq_ge` with `A = G / 3 = denominatorBudget`. -/
theorem directionAmount_le_of_rankOneTargetAbs_one [D.profile.IsFullScale]
    {j : D.LiftIndex} {p : D.CriticalPair} {hp : p.IsMainPair j}
    (h : D.RankOneTargetAbs (fun _ ↦ 1) j p hp) :
    D.directionAmount ≤ 6 * D.denominatorBudget := by
  obtain ⟨c₀, γ, hc₀_ne, hc₀_le, hγ_sum, h_main⟩ := h
  have := directionAmount_le_of_norm_trivialLift_sq_ge hp hc₀_ne hc₀_le hγ_sum fun ι ↦ by
    have h₁ := h_main ι
    beta_reduce at h₁
    rwa [MFoldTwist.powTwist_one_toTameChar] at h₁
  linarith

section Gap

open TauCeti.OneSidedBound (towerDeg)

/-- **On the RH profile `6 B₀ < directionAmount`.** As in
`New.Data.eight_f_lt_neg_mainPairHeightBound_of_rh`: `directionAmount ≥ b · towerDeg s`, and
`6 denominatorBudget` is smaller on the logarithmic scale. -/
theorem six_mul_denominatorBudget_lt_directionAmount_of_rh (hrh : D.profile = .rh) :
    6 * D.denominatorBudget < D.directionAmount := by
  have hM : D.logM = D.logX / 2 := by simp [logM, hrh, ExponentProfile.rh]
  have hR : D.logR = 3 * D.logX := by simp [logR, hrh, ExponentProfile.rh]; ring
  have h_dir : D.b * (towerDeg D.towerExp : ℝ) ≤ D.directionAmount := by
    have := D.directionAmount_mem_Icc.1
    rwa [card_aPlaces] at this
  have h_lt : 6 * (D.f * D.a * D.logB ^ 3 / (D.m * D.k)) <
      D.b * (towerDeg D.towerExp : ℝ) :=
    D.lt_of_hasLogBound (by
      obtain ⟨⟨_, _, _, _⟩, _, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _⟩⟩ :=
        New.Data.scale_inequalities' D
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
      linarith)
  rw [denominatorBudget, errorUnit]
  linarith

/-- **The trivial twist fails the rank-one target on the RH profile.** For data of the RH profile
and a main pair `p` for `j`, the constant family `θ ≡ 1` does not meet `RankOneTargetAbs`: the
untwisted norm `‖φ₁‖²` carries an unforced divisibility of about `directionAmount`, far above the
budget `3 B₀` of (H). -/
theorem not_rankOneTargetAbs_one_of_rh [D.profile.IsFullScale] (hrh : D.profile = .rh)
    {j : D.LiftIndex} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    ¬ D.RankOneTargetAbs (fun _ ↦ 1) j p hp := fun h ↦
  (six_mul_denominatorBudget_lt_directionAmount_of_rh hrh).not_ge
    (directionAmount_le_of_rankOneTargetAbs_one h)

end Gap

end New.Data
