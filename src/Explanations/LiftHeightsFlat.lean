module

public import ConditionalH.Hypothesis
public import Twist.New.Reduction.MainInequality

/-!
# Single-lift heights without the main term: `LiftHeights♭`

This file is not part of the proof: nothing in the proof imports it. The proof of GRH is Levent
Alpöge's, with Claude. The pattern of writing the main term out explicitly on the size side is
OpenAI's (`seed_surplus` in their Lean proof of ERH, where the digit cost `m log q / d` is an
explicit term of the height). The refactor below moves the main term out of the twist hypothesis in the same way.

## The ledger

Write `S₁ = ∑_τ jetSize (κ τ)` (`New.Data.weightJetSum`) and `F₁ = ∑_τ primeSum (κ τ) τ`
(`New.Data.weightPrimeSum`), so that `directionAmount = S₁ - F₁`
(`New.Data.directionAmount_eq_weightJetSum_sub`) and `mainAmount = m k (S₁ - F₁)`. The hypothesis
`New.Data.LiftHeights` that Theorem C consumes asks for
`height (Z_j(1) / Z_j(ξ_ι ^ j)) ≤ d (E / m - k (S₁ - F₁))`, with `E = f a log⁴ b`: the main term is
created on the lower side, as a height bound for a family indexed by `ι`. In the proof that bound is
assembled from four factors per main pair (`New.Data.heightLe_inv_ratio_mainPairHeightBound`), and
the one that carries `-S₁` is the squared norm `‖φ₁‖²` of the *untwisted* lift of the main pair: a
constant family, with height at most `B₀ - S₁` by a Galois-free lemma
(`New.Data.heightLe_norm_trivialLift_sq`; `B₀ = denominatorBudget`).

Here that constant is taken out. For `1 ≤ j ≤ m` let
`Ω_j = (∏_{a} ‖φ₁(p_a)‖²)²` (`New.Data.untwistedMainConstant`), the product over the `k / 2` main
pairs `p_a = (exchangePair j none).lowerPoint a` of the factorisation of the Hecke value
(`New.Data.heckeValueProd_eq_mainPairs_mul`). It does not depend on `ι` or on any twist.

* `New.Data.heightLe_untwistedMainConstant`: Galois-free, the constant family `Ω_j` has height at
  most `k (B₀ - S₁)`. This is where `S₁` comes from.
* `New.Data.LiftHeightsFlat` (`LiftHeights♭`): twists `ξ_ι` with small ratios such that
  `Z_j(1) / (Z_j(ξ_ι ^ j) Ω_j ^ d)` has height at most `d (E / m - k B₀ + k F₁)`. **No
  `directionAmount`, no `S₁`**: the bound is the error plus the forced divisibility `k F₁`, which the
  size side credits prime by prime through `c_B`.
* `New.Data.LiftHeightsFlat.liftHeights`: `LiftHeights♭ ⇒ LiftHeights`, by `HeightLe.mul` with the
  Galois-free bound. The arithmetic is exact:
  `d (E/m - k B₀ + k F₁) + d k (B₀ - S₁) = d (E/m - k (S₁ - F₁))`.
* `New.Data.PartialTargetAbs.liftHeightsFlat`, `New.liftHeightsExistFlat_of_H`: the conditional
  hypothesis (H) of the side library `ConditionalH` gives `LiftHeights♭` directly, without the
  factor `heightLe_norm_trivialLift_sq`; so `LiftHeights♭` is not vacuous, and it is what the
  twist-dependent clauses of (H) (G1 `gram`, G2 `main`, G3 `ram`) prove by themselves. Per main pair
  the twisted factor `(ratio_a)⁻¹ / ‖φ₁(p_a)‖² = N(Q)^e / ‖φ_ξ(p_a)‖²` has height at most
  `5 B₀ + F₁` (`New.Data.heightLe_inv_ratio_div_norm_trivialLift_sq_of_rankOneTargetAbs`), against
  `6 B₀ - (S₁ - F₁)` for the full ratio.
* `New.Data.integral_forms_long_flat` (Theorem C♭) and `New.star_inequality_flat`: Theorem C and
  the main inequality from `LiftHeights♭`. In Theorem C♭ the two halves of the main term are on
  separate sides: `d m k S₁ ≤ c + 2 δ + d m k F₁ + 3 d E`. With the size side of Theorem A,
  `c = n (m k S₁ - m k F₁ - m rem + E)`, the `S₁` terms and the `F₁` terms cancel against each other
  up to `n ≤ d`, as in `seed_surplus`.
* `New.grh_of_liftHeightsExistFlat`: GRH (half-plane form) from `LiftHeights♭` for all data.

## Scope

This changes where the main term is written, not what the Galois input must prove: the twist
hypothesis still needs one good twist per `ι` (G1, G2 at the forced level `F₁`, G3). Both halves of
`-k directionAmount` come from Galois-free lemmas (`S₁` from `heightLe_norm_trivialLift_sq`, `F₁`
from the test forms); the twist-dependent input is the pair of caps `B₀` and `x₁`. The converse
`LiftHeights ⇒ LiftHeights♭` holds only up to the error budget and is not stated. The size side is
unchanged: the calibrated covolume `|σ (G₁ Ω^{-n})|` needs a lower bound
on the conjugates of `Ω_j`, which is not in the tree, and is not stated.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Finset Real Module Submodule LinearMap CriticalPair Exchange IsUltrametricDist

variable {P : Parameters} (D : Data P)

/-! ### The two halves of the direction amount -/

/-- `S₁ = ∑_τ jetSize (κ τ)`: the archimedean size of the weight-`κ` rows of a lift, the part of
`directionAmount` that `heightLe_norm_trivialLift_sq` produces, Galois-free. -/
def weightJetSum : ℝ := ∑ τ : D.Φ, D.jetSize (D.weight τ)

/-- `F₁ = ∑_τ primeSum (κ τ) τ`: the forced divisibility of the weight-`κ` rows, credited on the
size side through `c_B` and paid on the lower side by the test forms. -/
def weightPrimeSum : ℝ := ∑ τ : D.Φ, D.primeSum (D.weight τ) τ

lemma directionAmount_eq_weightJetSum_sub :
    D.directionAmount = D.weightJetSum - D.weightPrimeSum := by
  rw [directionAmount, sum_sub_distrib, weightJetSum, weightPrimeSum]

lemma mainAmount_eq_weightJetSum_sub :
    D.mainAmount = D.m * D.k * D.weightJetSum - D.m * D.k * D.weightPrimeSum := by
  rw [mainAmount, directionAmount_eq_weightJetSum_sub]
  ring

/-! ### The untwisted constant `Ω_j` -/

/-- The main pairs of `j` in the factorisation of `heckeValueProd j`: the points
`7 (m / 2) < a ≤ mainPairPoint`. There are `k / 2` of them (`two_mul_card_mainPairPoints`). -/
abbrev mainPairPoints : Finset ℕ := Ioc (7 * (D.m / 2)) D.mainPairPoint

lemma two_mul_card_mainPairPoints : 2 * #D.mainPairPoints = D.k := by
  simp [mainPairPoints, mainPairPoint, Nat.mul_div_cancel' D.k_even.two_dvd]

/-- **The untwisted constant** `Ω_j = (∏_a ‖φ₁(p_a)‖²)²`, over the main pairs
`p_a = (exchangePair j none).lowerPoint a` of `heckeValueProd j`, with `φ₁(p_a)` the untwisted
lift (`trivialLift … TameChar.one`). Its square matches the square in
`heckeValueProd_eq_mainPairs_mul`. It does not depend on `ι`. -/
def untwistedMainConstant (j : D.LiftIndex) : ℂ :=
  (∏ a ∈ D.mainPairPoints.attach,
    (‖CriticalPair.trivialLift (isMainPair_lowerPoint_exchangePair_none j a.2).hasLiftRank
      TameChar.one‖ : ℂ) ^ 2) ^ 2

variable {D}

lemma untwistedMainConstant_ne_zero (j : D.LiftIndex) : D.untwistedMainConstant j ≠ 0 := by
  refine pow_ne_zero _ (prod_ne_zero_iff.2 fun a _ ↦ ?_)
  simp

variable [D.profile.IsFullScale]

omit [D.profile.IsFullScale] in
/-- **Galois-free: the constant family `Ω_j` has height at most `k (B₀ - S₁)`**, with
`B₀ = denominatorBudget`. It is `heightLe_norm_trivialLift_sq` for each of the `k / 2` main pairs,
squared. This is the only place `S₁` enters. -/
theorem heightLe_untwistedMainConstant (j : D.LiftIndex) :
    HeightLe (fun _ : PrimePadicIso ↦ D.untwistedMainConstant j)
      (D.k * (D.denominatorBudget - D.weightJetSum)) := by
  have h := (TauCeti.PrimePadicIso.HeightLe.prod (s := D.mainPairPoints.attach)
    (y := fun (a : D.mainPairPoints) _ ↦ (‖CriticalPair.trivialLift
      (isMainPair_lowerPoint_exchangePair_none j a.2).hasLiftRank TameChar.one‖ : ℂ) ^ 2)
    (c := fun _ ↦ D.denominatorBudget - D.weightJetSum)
    fun a _ ↦ heightLe_norm_trivialLift_sq (isMainPair_lowerPoint_exchangePair_none j a.2)).pow 2
  refine h.mono (le_of_eq ?_) fun ι ↦ le_of_eq ?_
  · have hk : (D.k : ℝ) = 2 * #D.mainPairPoints := by
      exact_mod_cast D.two_mul_card_mainPairPoints.symm
    rw [sum_const, card_attach, nsmul_eq_mul, hk]
    push_cast
    ring
  · simp only [untwistedMainConstant, Pi.pow_apply, Finset.prod_apply]

/-! ### `LiftHeights♭` and `LiftHeights♭ ⇒ LiftHeights` -/

variable (D) in
/-- **Single-lift heights without the main term** (`LiftHeights♭`). A family of `m`-fold twists
`ξ_ι = θ ι` with small ratios such that for every lift index `j` the family
`Z_j(1) / (Z_j(ξ_ι ^ j) Ω_j ^ d)`, with `Ω_j = untwistedMainConstant j`, has height at most
`d (f a log⁴ b / m - k B₀ + k F₁)`. Here `B₀ = denominatorBudget` and
`F₁ = weightPrimeSum` is the forced divisibility. There is no `directionAmount` in it. -/
def LiftHeightsFlat : Prop :=
  ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j : D.LiftIndex,
    HeightLe (fun ι : PrimePadicIso ↦
        D.liftDeterminant 1 j / (D.liftDeterminant (θ ι) j * D.untwistedMainConstant j ^ D.targetDim))
      (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.denominatorBudget +
        D.k * D.weightPrimeSum))

omit [D.profile.IsFullScale] in
/-- **`LiftHeights♭ ⇒ LiftHeights`.** Multiply by the constant family `Ω_j ^ d`
(`heightLe_untwistedMainConstant`, Galois-free). The bounds add up exactly:
`d (E/m - k B₀ + k F₁) + d k (B₀ - S₁) = d (E/m - k (S₁ - F₁))`. -/
theorem LiftHeightsFlat.liftHeights (h : D.LiftHeightsFlat) : D.LiftHeights := by
  obtain ⟨θ, hθ, h_flat⟩ := h
  refine ⟨θ, hθ, fun j hj ↦ ?_⟩
  have hΩ := untwistedMainConstant_ne_zero (D := D) ⟨j, mem_Icc.1 hj⟩
  refine ((h_flat ⟨j, mem_Icc.1 hj⟩).mul
    ((heightLe_untwistedMainConstant ⟨j, mem_Icc.1 hj⟩).pow D.targetDim)).mono
    (le_of_eq ?_) fun ι ↦ le_of_eq (congrArg (fun z ↦ ‖ι.iso z‖) ?_)
  · rw [directionAmount_eq_weightJetSum_sub]
    ring
  · simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← div_div, div_mul_cancel₀ _ (pow_ne_zero _ hΩ)]

/-! ### (H) gives `LiftHeights♭` without the Galois-free factor -/

omit [D.profile.IsFullScale] in
/-- The factorisation of `heckeValueProd j` of `exists_heckeValueProd_eq_mul_prod_ratio`, with its
witnesses explicit: the main pairs are `(exchangePair j none).lowerPoint a` for
`a ∈ mainPairPoints`, matching `untwistedMainConstant j`. -/
lemma heckeValueProd_eq_mainPairs_mul (j : D.LiftIndex) :
    ∃ (e : ℕ) (B : Finset (Σ _ : Option ℤˣ, ℕ)) (q : (Σ _ : Option ℤˣ, ℕ) → D.CriticalPair)
      (s : (Σ _ : Option ℤˣ, ℕ) → ℤˣ),
      #B = 5 * D.m ∧
      (∀ b : Σ _ : Option ℤˣ, ℕ, (q b).IsRamified) ∧
      ∀ ϑ : D.Twist, heckeValueProd j ϑ = ϑ.normQ ^ e *
        ((∏ a ∈ D.mainPairPoints, ((exchangePair j none).lowerPoint a).ratio ϑ) *
          ∏ b ∈ B, (q b).ratio ϑ (s b)) ^ 2 * heckeValueProd j 1 := by
  let B : Finset (Σ _ : Option ℤˣ, ℕ) :=
    univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)
  refine ⟨∑ i, (exchangePair j i).z ^ 2, B, fun ⟨i, z⟩ ↦ (exchangePair j i).lowerPoint z,
    fun ⟨i, _⟩ ↦ i.getD 1, ?_, fun ⟨i, z⟩ ↦ isRamified_lowerPoint_exchangePair j i z,
    fun ϑ ↦ ?_⟩
  · have h_card : #B = 7 * (D.m / 2) + (D.m + D.m / 2) := by simp [B, signPoint]
    obtain ⟨m', hm' : D.m = m' + m'⟩ := D.m_even
    omega
  · have range_eq (i : Option ℤˣ) :
        Icc 1 (exchangePair j i).z = Ioc 0 (i.elim D.mainPairPoint D.signPoint) := by
      cases i <;> rfl
    rw [heckeValueProd_eq_mul_prod_ratio_sq]
    congr 3
    simp only [B, mainPairPoints, Finset.prod_sigma, range_eq, mainPairPoint, Fintype.prod_option,
      Option.elim, Option.getD, ← prod_Ioc_consecutive _ zero_le le_self_add]
    ring

/-- **The twisted factor of a main pair, from the absolute rank-one target.** For a main pair `p`
of `j` with `RankOneTargetAbs` along `θ`, the inverse ratio divided by the untwisted
`‖φ₁‖²` is `N(Q) ^ e / ‖φ_ξ‖²`, and has height at most `5 B₀ + F₁`. Compare
`heightLe_inv_ratio_of_rankOneTargetAbs`, `6 B₀ - (S₁ - F₁)` for the inverse ratio itself: the
difference is `heightLe_norm_trivialLift_sq`, Galois-free. -/
theorem heightLe_inv_ratio_div_norm_trivialLift_sq_of_rankOneTargetAbs
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ) {j : D.LiftIndex}
    {p : D.CriticalPair} {hp : p.IsMainPair j} (h : D.RankOneTargetAbs θ j p hp) :
    HeightLe (fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j))⁻¹ /
        (‖CriticalPair.trivialLift hp.hasLiftRank TameChar.one‖ : ℂ) ^ 2)
      (5 * D.denominatorBudget + D.weightPrimeSum) := by
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  refine (heightLe_inv_norm_trivialLift_sq_of_rankOneTargetAbs h).mono
    (by rw [weightPrimeSum]; linarith only) fun ι ↦ le_of_eq ?_
  have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
    simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
  have h_ne : (‖CriticalPair.trivialLift h_rank TameChar.one‖ : ℂ) ^ 2 ≠ 0 :=
    by simp
  have h_value : (p.ratio ((θ ι).powTwist j))⁻¹ /
        (‖CriticalPair.trivialLift h_rank TameChar.one‖ : ℂ) ^ 2 =
      (((θ ι).powTwist j).normQ ^ (Fintype.card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖CriticalPair.trivialLift h_rank ((θ ι).powTwist j)‖ : ℂ) ^ 2)⁻¹ := by
    rw [ratio_eq_algPart_div h_rank, inv_div, algPart, algPart, h_one, Nat.cast_one, one_pow,
      div_one, Nat.cast_pow]
    field_simp
  have h_unit : ‖ι.iso ((((θ ι).powTwist j).normQ ^ (Fintype.card (RankOneIndex p.z) - 1) : ℕ) :
      ℂ)‖ = 1 := by
    rw [Nat.cast_pow, map_pow, norm_pow, show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl,
      TauCeti.PrimePadicIso.norm_natCast_eq_one ι (hθ.coprime ι), one_pow]
  rw [h_value, map_mul, norm_mul, h_unit, one_mul]

/-- A copy of the private `liftDeterminant_one_div_eq` of
`Galois.Interface.New.OneLift.LiftVolumeHeight`. -/
private lemma liftDeterminant_one_div_eq'' {j : D.LiftIndex} {C : ℂ} {d : ℕ} (hC : C ≠ 0)
    (h_cancel : ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression (comparisonOp j) ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ d)
    (h_ratio : ∀ ϑ : D.Twist, heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0)
    (hΔ_ne : ∀ ϑ : D.Twist, (liftCompression (comparisonOp j) ϑ).det ≠ 0)
    (ξ : D.MFoldTwist) :
    D.liftDeterminant 1 j / D.liftDeterminant ξ j =
      (liftCompression (comparisonOp j) (ξ.powTwist j)).det /
          (liftCompression (comparisonOp j) 1).det *
        (heckeValueProd j (ξ.powTwist j) / heckeValueProd j 1)⁻¹ ^ d := by
  set ρ : ℂ := heckeValueProd j (ξ.powTwist j) / heckeValueProd j 1
  have h_twist : D.liftDeterminant ξ j * (liftCompression (comparisonOp j) (ξ.powTwist j)).det =
      C * ρ ^ d :=
    h_cancel (ξ.powTwist j)
  have h_trivial : D.liftDeterminant 1 j * (liftCompression (comparisonOp j) 1).det = C := by
    rw [liftDeterminant, mFoldTwist_one_pow]
    exact (h_cancel 1).trans (by simp [(div_ne_zero_iff.1 (h_ratio 1)).2])
  have hρ : ρ ≠ 0 := h_ratio (ξ.powTwist j)
  rw [eq_div_of_mul_eq (hΔ_ne _) h_twist, eq_div_of_mul_eq (hΔ_ne _) h_trivial, inv_pow]
  field [hΔ_ne, pow_ne_zero d hρ, hC]

/-- **The Hecke-value ratio without `Ω_j`.** For a family with small ratios whose main pairs for `j`
have the absolute rank-one target, the inverse Hecke ratio
`(heckeValueProd j (ξ_ι ^ j) / heckeValueProd j 1)⁻¹` divided by `Ω_j` has height at most
`10 m x₁ + k (5 B₀ + F₁)`: no `S₁`. -/
theorem heightLe_inv_heckeValueProd_div_div_untwistedMainConstant
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ) (j : D.LiftIndex)
    (h_rank : ∀ (p : D.CriticalPair) (hp : p.IsMainPair j), D.RankOneTargetAbs θ j p hp) :
    HeightLe (fun ι : PrimePadicIso ↦
        (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ / D.untwistedMainConstant j)
      (10 * D.m * D.x₁ + D.k * (5 * D.denominatorBudget + D.weightPrimeSum)) := by
  obtain ⟨e, B, q, s, hB, h_ram, h_eq⟩ := heckeValueProd_eq_mainPairs_mul (D := D) j
  let pA (a : D.mainPairPoints) : D.CriticalPair := (exchangePair j none).lowerPoint a
  have hpA (a : D.mainPairPoints) : (pA a).IsMainPair j :=
    isMainPair_lowerPoint_exchangePair_none j a.2
  let x (a : D.mainPairPoints) (ι : PrimePadicIso) : ℂ :=
    ((pA a).ratio ((θ ι).powTwist j))⁻¹ /
      (‖CriticalPair.trivialLift (hpA a).hasLiftRank TameChar.one‖ : ℂ) ^ 2
  have h_height_main : HeightLe (∏ a ∈ D.mainPairPoints.attach, x a)
      (∑ _a ∈ D.mainPairPoints.attach, (5 * D.denominatorBudget + D.weightPrimeSum)) :=
    .prod fun a _ ↦
      heightLe_inv_ratio_div_norm_trivialLift_sq_of_rankOneTargetAbs hθ (h_rank _ (hpA a))
  have h_height_ram : HeightLe (∏ b ∈ B, fun ι ↦ ((q b).ratio ((θ ι).powTwist j) (s b))⁻¹)
      (∑ _b ∈ B, D.x₁) :=
    .prod fun b _ ↦ hθ.height_le j _ _ (h_ram b)
  refine hθ.heightLe_of_eq_zpow_mul ((h_height_main.mul h_height_ram).pow 2) (le_of_eq ?_)
    fun ι h_ne ↦ ⟨-e, ?_⟩
  · have hk : (D.k : ℝ) = 2 * #D.mainPairPoints := by
      exact_mod_cast D.two_mul_card_mainPairPoints.symm
    simp only [sum_const, card_attach, nsmul_eq_mul, hB, hk, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have h_one : heckeValueProd j 1 ≠ 0 := fun h ↦ h_ne (by simp [h])
    have hΩ := untwistedMainConstant_ne_zero (D := D) j
    have h_prod_main : ∏ a ∈ D.mainPairPoints.attach, x a ι =
        (∏ a ∈ D.mainPairPoints, ((exchangePair j none).lowerPoint a).ratio
            ((θ ι).powTwist j))⁻¹ /
          ∏ a ∈ D.mainPairPoints.attach,
            (‖CriticalPair.trivialLift (hpA a).hasLiftRank TameChar.one‖ : ℂ) ^ 2 := by
      simp only [x, pA, prod_div_distrib, prod_inv_distrib]
      rw [prod_attach D.mainPairPoints fun a ↦ ((exchangePair j none).lowerPoint a).ratio
          ((θ ι).powTwist j)]
    rw [h_eq, mul_div_cancel_right₀ _ h_one,
      show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl, Pi.pow_apply, Pi.mul_apply,
      Finset.prod_apply, Finset.prod_apply, h_prod_main, untwistedMainConstant]
    simp only [zpow_neg, zpow_natCast, prod_inv_distrib]
    ring

/-- **(H)'s partial target gives `LiftHeights♭`**, without `heightLe_norm_trivialLift_sq`: the
twist-dependent clauses alone (G1 through `DetBudgetWeak`, G2 through `RankOneTargetAbs`, G3
through `HasSmallRatios`) bound `Z_j(1) / (Z_j(ξ_ι ^ j) Ω_j ^ d)`. -/
theorem PartialTargetAbs.liftHeightsFlat (h : D.PartialTargetAbs) : D.LiftHeightsFlat := by
  obtain ⟨θ, hθ, h_det, h_rank⟩ := h
  refine ⟨θ, hθ, fun j ↦ ?_⟩
  obtain ⟨β, hβ_sum, h_padic⟩ := h_det j
  have hΩ := untwistedMainConstant_ne_zero (D := D) j
  rw [D.targetDim_eq_finrank_goodForms_spaceW j]
  have hU : IsComparisonOperator j (comparisonOp j) := isComparisonOperator_comparisonOp j
  set d : ℕ := finrank ℂ (D.goodForms (D.spaceW j))
  obtain ⟨C, hC, h_cancel⟩ : ∃ C : ℂ, C ≠ 0 ∧ ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression (comparisonOp j) ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ d :=
    hU.exists_normDet_sq_mul_det_eq
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2
  let Δ (ϑ : D.Twist) : ℂ := (liftCompression (comparisonOp j) ϑ).det
  have h_ratio := heckeValueProd_div_ne_zero j
  have hΔ_ne (ϑ : D.Twist) : Δ ϑ ≠ 0 :=
    right_ne_zero_of_mul ((h_cancel ϑ).trans_ne (mul_ne_zero hC (pow_ne_zero d (h_ratio ϑ))))
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ (Δ 1)‖ ≤ exp (d * (3 * A)) := hU.norm_map_det_liftCompression_le σ
  have h_height : HeightLe (fun ι : PrimePadicIso ↦ Δ ((θ ι).powTwist j) / Δ 1)
      (d * (3 * A) + d * (D.r * D.denominatorBudget)) := by
    refine .of_mul_le (e := fun l : ℕ ↦ d * (D.r * β l)) (hΔ_ne 1) h_arch (fun ι ↦ ?_)
      fun T hT ↦ ?_
    · simpa only [mul_div_cancel₀ _ (hΔ_ne 1)] using h_padic ι
    · grw [← mul_sum, ← mul_sum, hβ_sum T hT]
  refine (h_height.mul ((heightLe_inv_heckeValueProd_div_div_untwistedMainConstant hθ j
    (h_rank j)).pow d)).mono ?_ fun ι ↦ le_of_eq (congrArg (fun z ↦ ‖ι.iso z‖) ?_)
  · -- The same absorption as `heightLe_liftDeterminant_ratio_of_detBudgetWeak`.
    have h_bound : 3 * A + D.r * D.denominatorBudget +
        (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount)) ≤
          D.k * (D.logB * D.denominatorBudget - D.directionAmount) := by
      simpa [A, mul_sub, add_sub] using D.le_of_hasLogBound
    have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
      rw [denominatorBudget, errorUnit]
      have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
      field_simp
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    linarith only [h_bound, h_budget]
  · rw [Pi.mul_apply, Pi.pow_apply, ← div_div, liftDeterminant_one_div_eq'' hC h_cancel h_ratio
      hΔ_ne (θ ι), div_pow]
    simp only [Δ, mul_div_assoc]

end New.Data

namespace New

/-- **Single-lift heights without the main term, for all data** (`New.Data.LiftHeightsFlat`). -/
def LiftHeightsExistFlat : Prop :=
  ∀ (P : Parameters) (D : Data P) [D.profile.IsFullScale], D.LiftHeightsFlat

/-- `LiftHeightsExist♭ ⇒ LiftHeightsExist`: the main term is supplied by the Galois-free constant. -/
theorem liftHeightsExist_of_flat (h : LiftHeightsExistFlat) : LiftHeightsExist :=
  fun P D _ ↦ (h P D).liftHeights

/-- (H) gives `LiftHeights♭` for all data, without the Galois-free factor. -/
theorem liftHeightsExistFlat_of_H (h : HypothesisH) : LiftHeightsExistFlat :=
  fun P D _ ↦ (Data.partialTargetAbs_of_H (h P D)).liftHeightsFlat

/-- **GRH, half-plane form, from `LiftHeights♭`.** -/
theorem grh_of_liftHeightsExistFlat (h : LiftHeightsExistFlat) :
    DirichletLNonvanishingRightOfHalf :=
  grh_of_liftHeightsExist (liftHeightsExist_of_flat h)

end New

namespace New.Data

open Finset Real Module

variable {P : Parameters} {D : Data P}

/-- **Theorem C♭.** Theorem C (`integral_forms_long`) from `LiftHeights♭`, with the two halves of
the main term on separate sides: for independent target forms `y_1, …, y_n` with
`n ≥ (1 - 4 / b²) d`, index at most `δ` and covolume at most `c`,
`d m k S₁ ≤ c + 2 δ + d m k F₁ + 3 d f a log⁴ b`. The `S₁` comes from `Ω_j` (Galois-free), the
`F₁` is the forced divisibility that the size side credits. -/
theorem integral_forms_long_flat (hflat : LiftHeightsExistFlat) {n : ℕ}
    {y : Fin n → D.targetForms} {δ c : ℝ} (hy : LinearIndependent ℂ y) [D.profile.IsFullScale]
    (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.m * D.k * D.weightJetSum) ≤
      c + 2 * δ + D.targetDim * (D.m * D.k * D.weightPrimeSum) +
        3 * D.targetDim * (D.f * D.a * D.logB ^ 4) := by
  have h := integral_forms_long (liftHeightsExist_of_flat hflat) hy hn hδ hc
  rw [mainAmount_eq_weightJetSum_sub] at h
  linarith only [h]

/-- **The comparison step of the main inequality, with the main term explicit.** If the size side
(Theorem A) gives covolume `n (m k S₁ - m k F₁ - m rem + E)` and Theorem C♭ holds for the same
family, then `n m rem ≤ d (4 E + 2 I)`: the `S₁` terms (`n m k S₁` against `d m k S₁`) and the `F₁`
terms (`n m k F₁` against `d m k F₁`) cancel up to `(d - n) m k (S₁ - F₁) = (d - n) mainAmount ≥ 0`.
This is the step `h_main_cancelled` of `star_inequality`, written as in `seed_surplus`. -/
theorem main_cancels_flat [D.profile.IsFullScale] {n : ℕ} {I : ℝ} (hn : (n : ℝ) ≤ D.targetDim)
    (hC : D.targetDim * (D.m * D.k * D.weightJetSum) ≤
      n * (D.m * D.k * D.weightJetSum - D.m * D.k * D.weightPrimeSum - D.m * D.totalRemainder +
          D.f * D.a * D.logB ^ 4) + 2 * (D.targetDim * I) +
        D.targetDim * (D.m * D.k * D.weightPrimeSum) +
        3 * D.targetDim * (D.f * D.a * D.logB ^ 4)) :
    n * (D.m * D.totalRemainder) ≤
      D.targetDim * (4 * (D.f * D.a * D.logB ^ 4) + 2 * I) := by
  have h_main : 0 ≤ ((D.targetDim : ℝ) - n) * D.mainAmount :=
    mul_nonneg (sub_nonneg.2 hn) D.mainAmount_nonneg
  have h_E : 0 ≤ ((D.targetDim : ℝ) - n) * (D.f * D.a * D.logB ^ 4) :=
    mul_nonneg (sub_nonneg.2 hn) (HasLogBound.pos D).le
  rw [mainAmount_eq_weightJetSum_sub] at h_main
  linear_combination hC + h_main + h_E

end New.Data

namespace New

/-- **The main inequality from `LiftHeights♭`** (`star_inequality` with `LiftHeightsExist♭`):
`m rem ≤ f a log⁵ b`. The twist hypothesis has no main term; Theorem C♭
(`New.Data.integral_forms_long_flat`) and `New.Data.main_cancels_flat` show where `S₁` and `F₁`
cancel. -/
theorem star_inequality_flat (hflat : LiftHeightsExistFlat) {P : Parameters} (D : Data P)
    [Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)] [D.profile.IsFullScale] :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 :=
  star_inequality (liftHeightsExist_of_flat hflat) D

end New
