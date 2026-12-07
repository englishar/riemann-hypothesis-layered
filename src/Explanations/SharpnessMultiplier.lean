import Galois.Interface.New.Derivatives.Sharpness.BoundAttained

/-!
# The sharpness multiplier has a bound with no `m`

This file is not part of the proof: nothing in the proof imports it. It backs one remark of `ABC.md`
(Where the exponent ½ is set): not every visible factor of `m` in the per-lift charges is a cost.

The proof bounds the test multiplier `c₀` of the sharpness argument by `exp (f m b / k)`
(`New.Data.norm_map_mul_intVacuum_le`), and so charges `k · mainPairHeightBound ⊇ 2 f m b` per lift
(`New.Data.k_mul_mainPairHeightBound` in `Explanations.LiftCost`). The exponent that proof actually
bounds, `12 f log M + 2 f ⌈6b/k⌉ log (2b + ⌈6b/k⌉) + 12 C q₁²`, is at most `f (log b)² b / k`, which has
no `m`; over the `k` main pairs and two test embeddings that is `2 f b (log b)²` per lift.

## Main results

* `New.Data.sharpExponent_le`: the exponent bound, with no `m`.
* `New.Data.norm_map_mul_intVacuum_le_sharp`: `New.Data.norm_map_mul_intVacuum_le` with
  `exp (f (log b)² b / k)` in place of `exp (f m b / k)`.
* `New.Data.two_mul_k_mul_sharp_bound`: per lift, `2 k · f (log b)² b / k = 2 f b (log b)²`.
* `New.Data.hundred_mul_logB_sq_le_m`: `100 (log b)² ≤ m`, so the new bound is the smaller one.

## Scope

* The proof as written is unchanged: it still uses the bound with `m`, which is within its budget.
* This removes one visible factor of `m`; it does not move the exponent, which the other costs
  (crystalline loss, comparison operator, level prime) already set.
-/

open Real Finset Fintype

namespace New.Data

open CMLattice Parameters QuadField

variable {P : Parameters} (D : Data P)

/-- **The sharpness exponent has no `m`.** The exponent bounded in
`norm_map_mul_intVacuum_le` is at most `f (log b)² b / k`. -/
theorem sharpExponent_le :
    12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log (2 * D.b + D.lossFactorCount) +
      12 * (P.constantBound * D.q₁ ^ 2) ≤ D.f * (D.logB ^ 2) / D.k * D.b := by
  rw [lossFactorCount]
  exact D.le_of_hasLogBound (by scale_grind D)

/-- `100 (log b)² ≤ m`: the bound of `sharpExponent_le` is below the proof's `f m b / k`. -/
theorem hundred_mul_logB_sq_le_m : 100 * D.logB ^ 2 ≤ D.m := D.le_of_hasLogBound

/-- **The sharper multiplier bound.** `norm_map_mul_intVacuum_le` with `exp (f (log b)² b / k)`
in place of `exp (f m b / k)`; the proof is the same, with `sharpExponent_le` at the last step. -/
theorem norm_map_mul_intVacuum_le_sharp {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (y : Fin 12 × Unit → 𝔸f D.E) (σ : ℂ ≃+* ℂ) :
    ‖σ ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) *
      intVacuum D.twelveSpace (finVec y))‖ ≤ exp (D.f * (D.logB ^ 2) / D.k * D.b) := by
  -- as in `norm_map_mul_intVacuum_le`: the vacuum and each loss product are bounded by
  -- exponentials, and their exponents add up
  set lossBase : ℝ := 2 * D.b + D.lossFactorCount with h_lossBase
  have h_vac : ‖σ (intVacuum D.twelveSpace (finVec y))‖ ≤
      exp (12 * (P.constantBound * D.q₁ ^ 2)) := by
    have h_const : (P.vacuumBoundConst : ℝ) ≤ P.constantBound := by
      rw [Parameters.constantBound, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    refine (norm_ringEquiv_intVacuum_le (V := D.twelveSpace) σ).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unique (α := Unit), mul_one,
      ← exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; gcongr)
  have h_loss (τ : D.Φ) : (D.lossProduct (l τ) : ℝ) ≤ lossBase ^ D.lossFactorCount := by
    refine (Nat.cast_le.2 (Nat.ascFactorial_le_pow_add _ _)).trans ?_
    rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
    rw [Nat.cast_add]
    exact add_le_add ((Nat.cast_le.2 tsub_le_self).trans
      ((hl τ).trans (weight_add_x_pow_le_two_mul_b D τ))) le_rfl
  have h_int : ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) : ℝ) ≤
      exp (12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase) := by
    have h_lossBase_pos : 0 < lossBase := by positivity
    calc _ ≤ (D.M : ℝ) ^ (D.f * 12) * ∏ _τ : D.Φ, (lossBase ^ D.lossFactorCount) ^ 2 := by
          push_cast
          gcongr with τ _
          exact h_loss τ
      _ = exp (Real.log D.M) ^ (D.f * 12) *
            (exp (Real.log lossBase) ^ D.lossFactorCount) ^ (2 * D.f) := by
          rw [exp_log (Nat.cast_pos.2 (NeZero.pos D.M)), exp_log h_lossBase_pos, Finset.prod_const,
            Finset.card_univ, ← pow_mul]
      _ = _ := by
          simp only [← exp_natCast_mul, ← exp_add]
          congr 1
          push_cast
          ring
  rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
  exact (mul_le_mul h_int h_vac (norm_nonneg _) (exp_nonneg _)).trans
    (by rw [← exp_add]; exact Real.exp_le_exp.2 (D.sharpExponent_le))

/-- **Per lift.** Over the `k` main pairs and the two test embeddings, the sharper bound charges
`2 f b (log b)²`, with no `m`. -/
theorem two_mul_k_mul_sharp_bound :
    2 * D.k * (D.f * (D.logB ^ 2) / D.k * D.b) = 2 * D.f * D.b * D.logB ^ 2 := by
  have hk : (D.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 D.k_pos.ne'
  field_simp

end New.Data
