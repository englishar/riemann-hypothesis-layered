module

import Mathlib.Data.Rat.Cast.OfScientific
public import Twist.New.Determinant.Twist.LongForms
public import Galois.Interface.New.OneLift.LiftVolumeHeight
public import Galois.Interface.New.OneLift.HeckeValues.TwistedValueHeights
import Strip.New.UpperBound.Size.Estimates
public import Twist.New.UpperBound.Objects.Rows
public import Galois.Interface.New.UpperBound.Size.Estimates

/-!
# The gateway of the conditional theorem: partial targets give single-lift heights

This file is steps P1–P3 of the conditional design (in our notes). It replaces the two
denominator fields of a regular family (`New.Data.IsRegularFamily`) by the weakest statements their
single consumers use, and shows that these, with small ratios, give the single-lift heights
`New.Data.LiftHeights` that Theorem C and the rest of the proof of GRH consume.

* P1, `New.Data.DetBudgetWeak`: an `ι`-adic bound on `det (pr U_{ξ^j})`. This is all that
  `ClearsProjection` is used for (`IsComparisonOperator.norm_padic_det_liftCompression_le`).
  `New.Data.IsRegularFamily.detBudgetWeak` derives it from a regular family.
* P2, `New.Data.RankOneTargetAbs`: an absolute lower bound on `‖φ_{ξ^j}‖²` for the lift of a main
  pair, with an `ι`-independent multiplier `c₀ c̄₀`. It replaces the test-form bound and the flat
  pair `q₂` of `New.Data.heightLe_inv_ratio`.
* P3, `New.Data.PartialTargetAbs`: small ratios, P1 for every `j` and P2 for every main pair, for one
  family of twists. `New.Data.PartialTargetAbs.liftHeights` gives `New.Data.LiftHeights`.

Every loss is in nats per rational prime: a loss `e l` means `‖ι y‖ ≤ exp (e l)` for every `ι` over
`l`, and a budget `B` means `∑_{l ∈ T} e l ≤ B` for every finite set `T` of primes.

No theorem of the Galois library is used: the file imports `Galois.Interface` modules for vocabulary
only, and nothing from `Galois.Proof`.
-/

@[expose] public section

namespace New.Data

open Finset Real Module Submodule LinearMap CriticalPair Exchange IsUltrametricDist

variable {P : Parameters} {D : Data P}
  [D.profile.IsFullScale]

/-! ### P2: the absolute rank-one target -/

variable (D) in
/-- **Absolute rank-one target** (P2) for the main pair `p` of `j`, along the family `θ`. There are
a number `c₀ ≠ 0`, whose conjugates have size at most `exp denominatorBudget`, and losses `γ l`
(nats per prime) with `∑_{l ∈ T} γ l ≤ 3 denominatorBudget` over every finite set of primes, such
that at every `ι` over `l`
`‖ι (c₀ c̄₀)‖ · (l ^ (-F(l)))² · exp (-γ l) ≤ ‖ι ‖φ_{(θ ι) ^ j}‖²‖`.
Here `φ_ϑ = trivialLift` is the theta lift of the character of `p` twisted by `ϑ`, and
`F(l) = D.localPrimeSumTotal l` is the forced divisibility of the derivatives. Compared with the
weak target of the earlier gateway there is no flat pair: the bound is on `‖φ‖²` itself. -/
def RankOneTargetAbs (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) (p : D.CriticalPair)
    (hp : p.IsMainPair j) : Prop :=
  ∃ (c₀ : ℂ) (γ : ℕ → ℝ), c₀ ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp D.denominatorBudget) ∧
    (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, γ l ≤ 3 * D.denominatorBudget) ∧
    ∀ ι : PrimePadicIso,
      ‖ι.iso (c₀ * star c₀)‖ * ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 *
          exp (-γ ι.prime) ≤
        ‖ι.iso ((‖CriticalPair.trivialLift hp.hasLiftRank ((θ ι).powTwist j)‖ : ℂ) ^ 2)‖

/-- The inverse squared norm of the twisted lift `φ_{(θ ι) ^ j}` of a main pair has height at most
`2 denominatorBudget + ∑ primeSum + 3 denominatorBudget`, given the absolute rank-one target. -/
lemma heightLe_inv_norm_trivialLift_sq_of_rankOneTargetAbs {θ : PrimePadicIso → D.MFoldTwist}
    {j : D.LiftIndex} {p : D.CriticalPair} {hp : p.IsMainPair j}
    (h : D.RankOneTargetAbs θ j p hp) :
    HeightLe (fun ι : PrimePadicIso ↦
        ((‖CriticalPair.trivialLift hp.hasLiftRank ((θ ι).powTwist j)‖ : ℂ) ^ 2)⁻¹)
      (2 * D.denominatorBudget + ∑ τ : D.Φ, D.primeSum (D.weight τ) τ +
        3 * D.denominatorBudget) := by
  obtain ⟨c₀, γ, hc₀_ne, hc₀_le, hγ_sum, h_main⟩ := h
  have hH : c₀ * star c₀ ≠ 0 := mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne)
  refine .of_mul_le (H := c₀ * star c₀) (α := D.denominatorBudget + D.denominatorBudget) hH
    (fun σ ↦ ?_) (fun l ↦ 2 • (D.localPrimeSumTotal l * log l) + γ l) (fun ι ↦ ?_)
    fun T hT ↦ ?_
  · rw [exp_add, map_mul]
    exact norm_mul_le_of_le (hc₀_le σ) (hc₀_le (.trans starRingAut σ))
  · set X : ℝ := 2 • (D.localPrimeSumTotal ι.prime * log ι.prime)
    set A : ℝ := ‖ι.iso (c₀ * star c₀)‖
    set N : ℝ := ‖ι.iso ((‖CriticalPair.trivialLift hp.hasLiftRank ((θ ι).powTwist j)‖ : ℂ) ^ 2)‖
    have h_exp : ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 = (exp X)⁻¹ := by
      rw [rpow_def_of_pos (mod_cast ι.fact_prime.out.pos), Real.exp_nsmul, ← inv_pow,
        ← Real.exp_neg, mul_neg, mul_comm]
    have hm : A * (exp X)⁻¹ * exp (-γ ι.prime) ≤ N := by
      have := h_main ι
      rwa [h_exp] at this
    have hA : A ≤ N * exp (X + γ ι.prime) := by
      have h_mul := mul_le_mul_of_nonneg_right hm (exp_pos (X + γ ι.prime)).le
      calc A = A * (exp X)⁻¹ * exp (-γ ι.prime) * exp (X + γ ι.prime) := by
            rw [exp_add, exp_neg]
            field_simp
        _ ≤ N * exp (X + γ ι.prime) := h_mul
    have hA_pos : 0 < A := by
      refine norm_pos_iff.2 fun h0 ↦ hH ?_
      simpa using h0
    have hN : 0 < N := by
      by_contra hN
      have hN0 : N = 0 := le_antisymm (not_lt.1 hN) (norm_nonneg _)
      rw [hN0, zero_mul] at hA
      linarith
    rw [map_mul, norm_mul, map_inv₀, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hN]
    linarith [hA, mul_comm N (exp (X + γ ι.prime))]
  · rw [sum_add_distrib]
    linarith only [D.sum_localPrimeSumTotal_mul_log_le T hT, hγ_sum T hT]

/-- **The inverse ratio from the absolute rank-one target.** Let `p = (ν, z)` be a main pair for
`j` with the absolute rank-one target (`RankOneTargetAbs`) along `θ`. Then the family over `ι` of
the inverse ratios `p.ratio ((θ ι) ^ j)⁻¹` has height at most `6 denominatorBudget -
directionAmount`, the constant of `New.Data.heightLe_inv_ratio` for regular families. Up to a power
of `N(Q)`, which is prime to `l`, the inverse ratio is `‖φ₁‖² / ‖φ‖²`. -/
theorem heightLe_inv_ratio_of_rankOneTargetAbs {θ : PrimePadicIso → D.MFoldTwist}
    {j : D.LiftIndex} {p : D.CriticalPair} {hp : p.IsMainPair j}
    (h : D.RankOneTargetAbs θ j p hp) :
    HeightLe (fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j))⁻¹)
      (6 * D.denominatorBudget - D.directionAmount) := by
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  have h_value (ι : PrimePadicIso) : (p.ratio ((θ ι).powTwist j))⁻¹ =
      (((θ ι).powTwist j).normQ ^ (Fintype.card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 /
          (‖CriticalPair.trivialLift h_rank ((θ ι).powTwist j)‖ : ℂ) ^ 2) := by
    have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
      simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
    rw [ratio_eq_algPart_div h_rank, inv_div, algPart, algPart, h_one, Nat.cast_one, one_pow,
      div_one, div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
  refine ((heightLe_norm_trivialLift_sq hp).mul
    (heightLe_inv_norm_trivialLift_sq_of_rankOneTargetAbs h)).mono ?_ fun ι ↦ ?_
  · rw [directionAmount, sum_sub_distrib]
    linarith only
  · rw [h_value ι, map_mul, norm_mul, map_natCast, div_eq_mul_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- For a family of twists with small ratios, a bound on the height of a family of numbers survives
multiplication by integer powers of the norms of the moduli (as
`New.Data.IsRegularFamily.heightLe_of_eq_zpow_mul`, which uses only `coprime`). -/
lemma HasSmallRatios.heightLe_of_eq_zpow_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ) (h_height : HeightLe y c)
    (hc : c ≤ c') (hy : ∀ ι : PrimePadicIso, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).normQ ^ k * y ι) :
    HeightLe y' c' := by
  choose! k hk using hy
  refine (h_height.rpow_mul _ (fun ι ↦ k ι) hθ.coprime).mono hc fun ι ↦ ?_
  by_cases h_zero : y' ι = 0
  · simp only [h_zero, map_zero, norm_zero, norm_nonneg]
  · rw [hk ι h_zero, Rat.cast_intCast, Real.rpow_intCast, Complex.ofReal_zpow,
      Complex.ofReal_natCast]

/-- **Hecke-value product from the absolute rank-one target.** As
`New.Data.heightLe_inv_heckeValueProd_div`, for a family with small ratios whose main pairs for `j`
have the absolute rank-one target: the inverse ratio of `heckeValueProd j` at `(θ ι) ^ j` and at
`1` has height at most `10 m x₁ + k (6 denominatorBudget - directionAmount)`. -/
theorem heightLe_inv_heckeValueProd_div_of_rankOneTargetAbs {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (j : D.LiftIndex)
    (h_rank : ∀ (p : D.CriticalPair) (hp : p.IsMainPair j), D.RankOneTargetAbs θ j p hp) :
    HeightLe (fun ι : PrimePadicIso ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹)
      (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount)) := by
  obtain ⟨e, A, B, p, q, s, hA : 2 * #A = D.k, hB : #B = 5 * D.m,
      h_main : ∀ a ∈ A, (p a).IsMainPair j, h_ram : ∀ b, (q b).IsRamified, h_eq⟩ :=
    exists_heckeValueProd_eq_mul_prod_ratio j
  have h_height_main : HeightLe (∏ a ∈ A, fun ι ↦ ((p a).ratio ((θ ι).powTwist j))⁻¹)
      (∑ _a ∈ A, (6 * D.denominatorBudget - D.directionAmount)) :=
    .prod fun a ha ↦ heightLe_inv_ratio_of_rankOneTargetAbs (h_rank _ (h_main a ha))
  have h_height_ram : HeightLe (∏ b ∈ B, fun ι ↦ ((q b).ratio ((θ ι).powTwist j) (s b))⁻¹)
      (∑ _b ∈ B, D.x₁) :=
    .prod fun b _ ↦ hθ.height_le j _ _ (h_ram b)
  refine hθ.heightLe_of_eq_zpow_mul ((h_height_main.mul h_height_ram).pow 2) (le_of_eq ?_)
    fun ι h_ne ↦ ⟨-e, ?_⟩
  · simp [← hA, hB]
    ring
  · have h_one : heckeValueProd j 1 ≠ 0 := fun h ↦ h_ne (by simp [h])
    rw [h_eq, mul_div_cancel_right₀ _ h_one,
      show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl]
    simp
    ring

/-! ### P1: the determinant budget -/

variable (D) in
/-- **Determinant budget** (P1) for the `j`-th powers of the family `θ`. There are losses `β l`
(nats per prime), with `∑_{l ∈ T} β l ≤ denominatorBudget` over every finite set of primes, such
that at every `ι` over `l` the compression `pr U_{(θ ι) ^ j} = liftCompression (comparisonOp j) _`
of the comparison operator to the lifts has `‖ι det‖ ≤ exp (d r β l)`, with `d` the dimension of the
good forms on `W_j` and `r = D.r`. This is the conclusion of
`IsComparisonOperator.norm_padic_det_liftCompression_le`, the only consumer of `ClearsProjection`. -/
def DetBudgetWeak (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) : Prop :=
  ∃ β : ℕ → ℝ, (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, β l ≤ D.denominatorBudget) ∧
    ∀ ι : PrimePadicIso, ‖ι.iso (liftCompression (comparisonOp j) ((θ ι).powTwist j)).det‖ ≤
      exp (finrank ℂ (D.goodForms (D.spaceW j)) * (D.r * β ι.prime))

/-- A regular family has the determinant budget for every `j`: `ClearsProjection` feeds
`IsComparisonOperator.norm_padic_det_liftCompression_le`. -/
lemma IsRegularFamily.detBudgetWeak {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) : D.DetBudgetWeak θ j := by
  obtain ⟨β, hβ_sum, hβ_denom⟩ := hθ.exists_denominator_bound j
  exact ⟨β, hβ_sum, fun ι ↦ (isComparisonOperator_comparisonOp j).norm_padic_det_liftCompression_le
    ((θ ι).powTwist j) ι (hθ.coprime ι) (hβ_denom ι).clearsProjection⟩

/-- A copy of the private `liftDeterminant_one_div_eq` of `Galois.Interface.New.OneLift.LiftVolumeHeight`. -/
private lemma liftDeterminant_one_div_eq' {j : D.LiftIndex} {C : ℂ} {d : ℕ} (hC : C ≠ 0)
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

/-- **The cost of one lift from the determinant budget** (P1). As
`New.Data.heightLe_liftDeterminant_ratio`, with `ClearsProjection` replaced by its single
consequence `DetBudgetWeak` and the denominators of main pairs by `RankOneTargetAbs`: for a family
with small ratios, `Z_j (1) / Z_j (ξ_ι ^ j)` has height at most
`d k (log b · denominatorBudget - directionAmount)`. -/
lemma heightLe_liftDeterminant_ratio_of_detBudgetWeak {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (j : D.LiftIndex)
    (h_rank : ∀ (p : D.CriticalPair) (hp : p.IsMainPair j), D.RankOneTargetAbs θ j p hp)
    (h_det : D.DetBudgetWeak θ j) :
    HeightLe (fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
      (D.targetDim * (D.k * (D.logB * D.denominatorBudget - D.directionAmount))) := by
  obtain ⟨β, hβ_sum, h_padic⟩ := h_det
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
  refine (h_height.mul ((heightLe_inv_heckeValueProd_div_of_rankOneTargetAbs hθ j h_rank).pow
    d)).mono ?_ fun ι ↦ ?_
  · have h_bound : 3 * A + D.r * D.denominatorBudget +
      (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount)) ≤
        D.k * (D.logB * D.denominatorBudget - D.directionAmount) := by
      simpa [A, mul_sub, add_sub] using D.le_of_hasLogBound
    rw [← mul_add, ← mul_add]
    gcongr
  · rw [liftDeterminant_one_div_eq' hC h_cancel h_ratio hΔ_ne (θ ι), Pi.mul_apply, Pi.pow_apply]

/-! ### P3: the partial target -/

variable (D) in
/-- **Partial target** (P3, the analogue of `PartialTargetWeak′` for this gateway): one family of
`m`-fold twists `θ ι`, one for each `ι`, with small ratios (`HasSmallRatios`), the determinant
budget (`DetBudgetWeak`) for every `j`, and the absolute rank-one target (`RankOneTargetAbs`) for
every main pair. -/
def PartialTargetAbs : Prop :=
  ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ (∀ j, D.DetBudgetWeak θ j) ∧
    ∀ (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j), D.RankOneTargetAbs θ j p hp

/-- **The gateway** (P3): a partial target gives the single-lift heights that Theorem C consumes. -/
theorem PartialTargetAbs.liftHeights (h : D.PartialTargetAbs) : D.LiftHeights := by
  obtain ⟨θ, hθ, h_det, h_rank⟩ := h
  refine ⟨θ, hθ, fun j hj ↦ ?_⟩
  have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
    rw [denominatorBudget, errorUnit]
    have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    field_simp
  rw [← h_budget, ← mul_sub]
  exact heightLe_liftDeterminant_ratio_of_detBudgetWeak hθ ⟨j, mem_Icc.1 hj⟩ (h_rank _) (h_det _)

end New.Data
