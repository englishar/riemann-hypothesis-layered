import Strip.New.UpperBound.Divisibility.ValuationAtLevel
import Strip.New.UpperBound.Size.ArchimedeanSize
import Strip.New.UpperBound.Size.Estimates
import Galois.Interface.New.OneLift.LiftVolumeHeight
import Galois.Interface.New.Congruences.LocalLoss.Basic
import Galois.Interface.New.OneLift.HeckeValues.TwistedValueHeights
import Galois.Proof.New.Congruences.GaloisRepresentations.RowsFromEigensystems

/-!
# Why each lift costs about `m`: the chain-cost ledger

This file is not part of the proof: nothing in the proof imports it. It collects, from the proof's
own definitions and lemmas, the per-lift charges that grow with the number `m` of lifts, the costs
behind the exponent `½` (`ABC.md`, Where the exponent ½ is set).

## Main results

* *The level prime `N`* (an artefact of paying `N` at every lift): `New.Data.levelLossPerLift_mem`,
  `New.Data.levelCharge_mem`, `New.Data.levelAllowedCharge_mem`, `New.Data.level_absorbs_all_lifts`,
  `New.Data.allowedLoss_N`. The charge is between `2 m²` and `60 m²` times `f (b + a/k) log b`.
* *The low Hodge–Tate weights* (a count): `New.Data.card_ladderEntries`,
  `New.Data.targetParameter_ladder`, `New.Selmer.low_weights_eq_m`. Exactly `m` entries of the row
  parameter are ladder entries, and they give the `m` low weights of every lift.
* *The sharpness multiplier*: `New.Data.k_mul_mainPairHeightBound`, which shows the `2 f m b` in
  `k · mainPairHeightBound`. That `m` is a majorant, not a cost
  (`Explanations.SharpnessMultiplier`).
* *The crystalline share*: `New.Data.defectBound_eq`, the factor `m / k` per unit rank.
* *The comparison carrier* (an upper bound): `New.Rows.card_carrierIndex`,
  `New.Rows.card_flatIndex`, `New.Rows.card_firstFactorIndex'`,
  `New.Rows.denominatorExponent_splittingV_le`, `New.Rows.chain_comparison_total`.
* *The budget on the RH profile*: `New.Data.m_sq_mem`, `New.Data.chain_costs_vs_errorUnit`.

## Scope

* Most statements are derived from the proof's definitions and lemmas. Two are arithmetic on
  constants typed here (`New.Rows.chain_comparison_total`, and the first conjunct of
  `New.Data.chain_costs_vs_errorUnit`); their docstrings say so.
* The ledger locates the costs; it does not show that any of them is necessary.
-/

open Real Finset

namespace New.Data

variable {P : Parameters} (D : Data P)

/-! ## The level prime `N` -/

/-- **Per lift, level prime.** The `N`-adic loss of one direct lift, `f b log N` (the factor
`N ^ (f b)` of `schrodingerOpAtN_directDatum_mem_raises`), lies between `m f b log b` and
`30 m f b log b`: it is linear in `m` because `log N` is. -/
theorem levelLossPerLift_mem :
    (D.f : ℝ) * D.b * Real.log D.N ∈
      Set.Icc ((D.m : ℝ) * (D.f * D.b * D.logB)) (30 * D.m * (D.f * D.b * D.logB)) := by
  obtain ⟨h1, h2⟩ := D.log_N_mem_Icc
  have hfb : (0 : ℝ) ≤ (D.f : ℝ) * D.b := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- **Whole chain, level prime.** The total `N`-adic loss `2 m f b log N` of the composite lift
(`gaugeLe_compositeLift_at_N`: gauges at most `N ^ (2 m f b)`) is between `2 m² f b log b` and
`60 m² f b log b`. -/
theorem levelCharge_mem :
    2 * (D.m : ℝ) * D.f * D.b * Real.log D.N ∈
      Set.Icc (2 * (D.m : ℝ) ^ 2 * D.f * D.b * D.logB) (60 * (D.m : ℝ) ^ 2 * D.f * D.b * D.logB) := by
  obtain ⟨h1, h2⟩ := D.levelLossPerLift_mem
  have hm : (0 : ℝ) ≤ D.m := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- **The level charge as actually charged.** `sum_allowedLoss_mul_log_le` charges
`allowedLoss N · log N = 2 m f (b + a/k) log N`, which lies between `2 m² f (b + a/k) log b` and
`60 m² f (b + a/k) log b`. (Of the `2 m f b` in the gauge exponent of `gaugeLe_compositeLift_at_N`,
`m f b` is the `m` direct lifts and `m f b` a one-off normalising scalar.) -/
theorem levelAllowedCharge_mem :
    2 * (D.m : ℝ) * D.f * (D.b + D.a / D.k) * Real.log D.N ∈
      Set.Icc (2 * (D.m : ℝ) ^ 2 * D.f * (D.b + D.a / D.k) * D.logB)
        (60 * (D.m : ℝ) ^ 2 * D.f * (D.b + D.a / D.k) * D.logB) := by
  obtain ⟨h1, h2⟩ := D.log_N_mem_Icc
  have hw : (0 : ℝ) ≤ 2 * D.m * D.f * (D.b + D.a / D.k) := by positivity
  constructor <;> nlinarith

/-- **Why every lift sees `m` low directions (the row parameter).** The row parameter of the chain
has `k - 1` entries `k/2 - 1 - i` and then entries `-κ_{s}`; among its first `r` entries exactly `m`
are of the second kind. This is definitional (`k := r + 1 - m`). -/
theorem card_ladderEntries :
    ((Finset.range D.r).filter fun i ↦ ¬ i + 1 < D.k).card = D.m := by
  have h := D.r_add_one
  have hk : 1 ≤ D.k := by
    have : 2 ≤ D.k := by
      have h100 := D.hundred_mul_m_add_nine_lt_k
      omega
    omega
  rw [show (Finset.range D.r).filter (fun i ↦ ¬ i + 1 < D.k) = Finset.Ico (D.k - 1) D.r by
    ext i; simp; omega]
  simp; omega

/-- The ladder entries of the row parameter are minus the shifted weights. -/
theorem targetParameter_ladder (v : D.Φ) {i : ℕ} (hi : ¬ i + 1 < D.k) :
    D.targetParameter v i = -D.shiftedWeight (2 * (i + 1 - D.k) + 1) v := by
  simp [targetParameter, hi]

/-- **Sharpness multiplier, per lift.** `k · mainPairHeightBound` contains `2 f m b`: the main pairs
(`k / 2` per lift, squared) each carry the test multiplier bound `c₀ ≤ exp (f m b / k)`; the factor `2` is the two test embeddings. That `m`
is a majorant of the exponent actually bounded in `norm_map_mul_intVacuum_le`, which is at most
`f (log b)² b / k` (`New.Data.sharpExponent_le`, in `Explanations.SharpnessMultiplier`). -/
theorem k_mul_mainPairHeightBound (hk : (D.k : ℝ) ≠ 0) :
    D.k * mainPairHeightBound D =
      2 * D.k * D.denominatorBudget + 2 * (D.f * D.m * D.b) + 6 * D.k * D.x ^ 34 + 2 * D.k * D.x₁ -
        D.k * D.directionAmount := by
  have hm : (D.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := D.ten_thousand_le_m; omega)
  unfold mainPairHeightBound
  field_simp
  ring

/-- **Why `log N ∝ m`.** The level must compensate the archimedean excess of the `m` lifts:
`m (s_∞(a) - s_main) - a log N ≤ 32 a log b` (`mul_jetSize_sub_mainPrimeSum_sub_le`), and the
lower end of the window for `log N` is at least `m log b` (`logLevelTarget_mem_Icc`). -/
theorem level_absorbs_all_lifts :
    D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * Real.log D.N ≤ 32 * (D.a * D.logB) ∧
      (D.m : ℝ) * D.logB ≤ D.logLevelTarget :=
  ⟨D.mul_jetSize_sub_mainPrimeSum_sub_le, D.logLevelTarget_mem_Icc.1⟩

/-- **Where the level charge is paid.** The allowed loss at `N`, which `sum_allowedLoss_mul_log_le`
charges against the error unit, is `2 m f (b + a/k)`. -/
theorem allowedLoss_N (hN : D.N ∉ D.smallNonsplitPrimes) :
    D.allowedLoss D.N = 2 * D.m * D.f * (D.b + D.a / D.k) := by
  simp [allowedLoss, hN]

/-! ## Crystalline loss: the factor `m / k` per unit rank -/

/-- The per-unit-rank defect at `l` is `10⁶ (m/k) (b v_l(M) + crystallineLoss)`: the factor `m / k`
is genuine on the crystalline term (through the structure field `IsMainSummandWeights.card_small_le`,
discharged in `isMainSummandWeights_descentPair`); on the `b v_l(M)` term it is slack (tame case). -/
theorem defectBound_eq (l : ℕ) :
    (Selmer.defectBound D l : ℝ) =
      10 ^ 6 * ((D.m : ℝ) / D.k * (D.natB * padicValNat l D.M + Selmer.crystallineLoss D.halfGap D.natB l)) := by
  simp [Selmer.defectBound]

end New.Data

namespace New.Selmer

variable {P : Parameters} {D : Data P}

/-- **Exactly `m` low Hodge–Tate weights per lift** (restating `countP_low_weights_descentPair`):
the jumps of the `j`-th descent pair at `σ` are `t/2 - ε (λ_q + w_j)`, `q < r`, and exactly `m` of
them have modulus `≤ B` once `2 m Δ ≤ B < w_j - t`. These are the `m` ladder entries of the row
parameter (`New.Data.card_ladderEntries`). -/
theorem low_weights_eq_m {j : ℕ} (hj : j ∈ D.LiftIndex) (σ : D.E →+* ℂ) {B : ℕ}
    (hB_ge : 2 * D.m * D.gap ≤ B)
    (hB_lt : B + D.t < D.liftWeight j (NumberField.InfinitePlace.mk σ)) :
    Multiset.countP (fun u : ℤ ↦ u.natAbs ≤ B)
      ((Multiset.range D.r).map fun q : ℕ ↦ (D.t / 2 - cmSign σ *
        (D.targetParameter (NumberField.InfinitePlace.mk σ) q +
          D.liftWeight j (NumberField.InfinitePlace.mk σ)) : ℤ)) = D.m :=
  countP_low_weights_descentPair hj σ hB_ge hB_lt

end New.Selmer

namespace New.Rows

open Data Fintype

variable {P : Parameters} {D : Data P}

/-! ## Comparison operator: the auxiliary spaces have `O(m)` coordinates -/

variable (D) in
/-- The carrier `S = E^{2m,m}` of the exchanges has `3 m` coordinates. -/
theorem card_carrierIndex : card D.CarrierIndex = 3 * D.m := by
  simp [CarrierIndex]; ring

variable (D) in
/-- The flat space `W♭ = E^{6m+1}`. -/
theorem card_flatIndex : card D.FlatIndex = 6 * D.m + 1 := by
  simp [FlatIndex]

/-- `V''` has rank `r + 9 m + 1` (`card_firstFactorIndex`). -/
theorem card_firstFactorIndex' (j : D.LiftIndex) : card (FirstFactorIndex j) = D.r + 9 * D.m + 1 :=
  card_firstFactorIndex j

/-- **Per lift, comparison operator, from the definitions.** The exponent of `M` in the denominator
of the gluing for lift `j` is at most `f · 3m · (b + a/x₁ + Δ + m Δ) + f t² Δ`. Here `Δ = 2 r⁸` is
polynomial in `x`, so this is `≈ 3 m f b`: the `3 m` divided coordinates of the carrier times the
column count of `μ⁺` (at most the lift weight), at each of the `f` places. The proof follows the first step of
`M_pow_denominatorExponent_sq_mul_le_exp`. -/
theorem denominatorExponent_splittingV_le [D.profile.IsFullScale] (j : D.LiftIndex) :
    (splittingV j 1).denominatorExponent ≤
      card D.Φ * (3 * D.m * (D.natB + D.offWeight + D.gap + D.m * D.gap)) +
        card D.Φ * (D.t * (D.t * D.gap)) := by
  have h_det (τ : NumberField.InfinitePlace D.E) :
      ∑ i ∈ range (card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ i ≤
        D.natB + D.offWeight + D.gap + D.m * D.gap := by
    grind [card_detIndex_eq_sum j τ, card_detIndex_le j τ]
  grw [DividedSplitting.denominatorExponent, h_det, colsMinus_le]
  simp only [sum_const, Finset.card_range, card_univ, smul_eq_mul]
  grw [card_secondFactorIndex_le D]
  simp [mul_add, ← Nat.succ_mul]

/-- **Arithmetic only** (not derived): adding the per-lift factor `3 f m b log² b` of
`normSqAt_comparisonOp_le` over the `m` lifts gives `3 m² f b log² b`. -/
theorem chain_comparison_total :
    ∑ _j ∈ range D.m, 3 * ((D.f : ℝ) * D.m * D.b * D.logB ^ 2) =
      3 * ((D.m : ℝ) ^ 2 * D.f * D.b * D.logB ^ 2) := by
  simp [sum_const, Finset.card_range]; ring

end New.Rows

namespace New.Data

variable {P : Parameters} (D : Data P)

/-! ## The quadratic total against the budget (RH profile) -/

/-- On the RH profile, `m² ≤ 4 x`. -/
theorem m_sq_mem (h : D.profile = .rh) : (D.x : ℝ) ≤ (D.m : ℝ) ^ 2 ∧ (D.m : ℝ) ^ 2 ≤ 4 * D.x := by
  have hm := D.m_mem
  rw [h] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have hsq : exp (D.logX / 2) ^ 2 = D.x := by
    show _ = exp D.logX
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [ExponentProfile.rh, Nat.cast_ofNat] at hm1 hm2
  have he := exp_pos (D.logX / 2)
  constructor <;> nlinarith

/-- **The level charge is tight against the budget on the RH profile.** (The first conjunct is
arithmetic on the typed constant `63`; the second is derived from `levelCharge_mem` and `m² ≥ x`.) The level-prime charge is at
least `2 m² f b log b ≥ 2 x f b log b = 2 f a log b`, and the quadratic chain costs
`63 m² f b log² b` (3 comparison + 60 level; the crystalline term is not included) are at most `252 f a log² b`. Against the error unit `f a log³ b`, the costs are
within a factor `log² b` of it from below and at most `252 / log b` of it from above. -/
theorem chain_costs_vs_errorUnit (h : D.profile = .rh) :
    63 * (D.m : ℝ) ^ 2 * D.f * D.b * D.logB ^ 2 ≤ 252 * (D.f * D.a * D.logB ^ 2) ∧
      2 * (D.f : ℝ) * D.a * D.logB ≤ 2 * (D.m : ℝ) * D.f * D.b * Real.log D.N := by
  obtain ⟨hm1, hm2⟩ := D.m_sq_mem h
  have ha : (D.a : ℝ) = D.x * D.b := D.cast_a
  have hfbL : (0 : ℝ) ≤ D.f * D.b * D.logB ^ 2 := by positivity
  have hL : (0 : ℝ) < D.logB := HasLogBound.pos D
  have hfbL1 : (0 : ℝ) ≤ D.f * D.b * D.logB := by positivity
  obtain ⟨hc1, -⟩ := D.levelCharge_mem
  refine ⟨by rw [ha]; nlinarith, ?_⟩
  rw [ha]; nlinarith

end New.Data
