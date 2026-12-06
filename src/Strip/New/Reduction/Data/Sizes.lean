module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
public import Strip.New.Reduction.Data.AdmissibleData
import Strip.New.Reduction.Data.LevelAndTwists

/-!
# Sizes of the data

This file proves size estimates for admissible data `D : Data P`: for the scales, the ranks, the
field and the primes. The table recalls the main sizes, including those proved in the imported
files. Each quantity has bounds `exp l ≤ F` and `|F| ≤ exp l'` that instance search finds and
carries through sums, products and powers; `le_of_hasLogBound` proves `F ≤ G` by comparing the upper
exponent of `F` with the lower exponent of `G`, using the inequalities between the scales.

| quantity | size proved | degree in `x` |
|---|---|---|
| `s`, `l₀` | `s ≤ 32 log x`, `27 s < l₀ ≤ 81 s` | `0` |
| `log x₁`, `log b` | `(log x₁)⁶ ≤ log b`, `(log b)¹⁰⁰ ≤ x` | `≤ 1 / 100` |
| `m` | `[√x, 2 √x]` | `1 / 2` |
| `k`, `r`, `t` | `r` in `[e⁵⁰ x^3, 3 e⁵⁰ x^3]`, `k ≤ r ≤ 2 k`, `t = 5 r` | `3` |
| `n_m` | `k + m (t + 1)` | `7 / 2` |
| `2 ^ s`, `f`, `q₁` | `x¹¹ ≤ m ^ 22 = 2 ^ s ≤ f ≤ q₁ ≤ x¹²` | `11`; the upper bound is rounded up |
| `rootDisc`, `1 / Ω` | `[x¹⁰, x¹²]`, `[1, x¹³]` | `11`; the bounds are rounded |
| the gap `Δ = D.gap` | `2 r⁸` (`2 r¹⁰` at `strip34`) | `24` (`35`) |
| `x₁` | `x ^ 1000 ≤ x₁` | at least `1000` |
| `b`, `a = x b`, the weights `κ` | `x₁ ^ 100 ≤ b`, `a / x₁ ≤ κ ≤ b` | |
| `M = p₀ p₁` | `[b²⁰, b²²]` | |
| `N` | `log N` in `[m log b, 30 m log b]` | |

The table is for RH. In general `2 ^ s = m ^ c` with `c = D.profile.towerMul` (`22` for RH and the
strip `6/7`, `16` for the strip `5/6`), and `log 2 ^ s ≈ D.logT = c logM`.

Notions from other files:
* `Data P`: admissible data over the parameters `P`; among its fields are the logarithms `logX`,
  `logX₁`, `logB` of the scales `x`, `x₁`, `b`, the numbers `m`, `r`, `towerExp` (the `s` of the
  table), the primes `levelPrime 0`, `levelPrime 1` and the level `N`.
* `D.E`: the CM field `K(ζ_{q₁})` over `K = ℚ(√-d)`, with `D.f` infinite places and root
  discriminant `rd_E = D.rootDisc`.
* `P.bigOmega s`: the real number `Ω = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`.
-/

@[expose] public section

open TauCeti.OneSidedBound (l₀ towerDeg)

namespace New.Data

open Real Set Parameters

variable {P : Parameters} (D : Data P)

/-! ### Scales and the exponent of the tower -/

/-- The exponent `s = D.towerExp` of the tower of admissible data `D`, for which `2 ^ s = m ^ c`
with `m = D.m ≥ 2` and `c = D.profile.towerMul ≥ 10`, is not zero. -/
lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  obtain ⟨e, -, hs⟩ := D.exists_m_eq_two_pow
  have hc : 10 ≤ D.profile.towerMul := D.profile_isStandard.towerMul_bounds.2.2.2.2
  rw [hs]
  positivity

/-- The scales `x₁` and `b` of admissible data satisfy `x₁ ^ (3 l₀²) ≤ √b`, where `l₀` is the least
power of `3` above `27 s` and `s` is the exponent of the tower. -/
lemma x₁_pow_le_sqrt_b : D.x₁ ^ (3 * l₀ D.towerExp ^ 2) ≤ √D.b := by
  have hl₀_le : (l₀ D.towerExp : ℝ) ≤ 81 * D.towerExp :=
    mod_cast TauCeti.OneSidedBound.l₀_le D.towerExp_ne_zero
  have h_logX₁_pos : 0 < D.logX₁ := HasLogBound.pos D
  rw [x₁, b, ← exp_natCast_mul, ← exp_half, exp_le_exp]
  push_cast
  -- By sizes: `s ≤ 32 log x`, `log x ≤ log x₁`, `(log x₁) ^ 6 ≤ log b`, and `log x₁` is large.
  calc 3 * (l₀ D.towerExp : ℝ) ^ 2 * D.logX₁ ≤ 3 * (81 * D.towerExp) ^ 2 * D.logX₁ := by gcongr
    _ ≤ D.logB / 2 := D.le_of_hasLogBound

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-- The rank `m = D.m` and the exponent `s = D.towerExp` of the field `E = P.E s` of the data `D`
satisfy `m ^ c = 2 ^ s`, `c = D.profile.towerMul`. -/
lemma m_pow_eq_two_pow_towerExp : D.m ^ D.profile.towerMul = 2 ^ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  rw [hm, hs, pow_mul]

/-- The number `m` of successive theta lifts of admissible data, a power of `2`, satisfies
`m ^ (27 c) ≤ 2 ^ l₀`. Here `s = D.towerExp` is the exponent with `m ^ c = 2 ^ s`,
`c = D.profile.towerMul`, and `l₀ = l₀ s` is the least power of `3` above `27 s`. -/
lemma m_pow_le_two_pow_l₀ : D.m ^ (27 * D.profile.towerMul) ≤ 2 ^ l₀ D.towerExp :=
  calc D.m ^ (27 * D.profile.towerMul) = (D.m ^ D.profile.towerMul) ^ 27 := by
        rw [← pow_mul, mul_comm]
    _ = 2 ^ (27 * D.towerExp) := by rw [m_pow_eq_two_pow_towerExp, ← pow_mul, mul_comm]
    _ ≤ 2 ^ l₀ D.towerExp :=
      Nat.pow_le_pow_right two_pos (TauCeti.OneSidedBound.lt_l₀ D.towerExp).le

/-- The modulus `q₂ s = (q₀ d) ^ (s + 6)` is at most `x ^ (33 q₀ d)`. Here `q₀`, a multiple of
`18480`, and the prime `d` with `K = ℚ(√-d)` are the fixed parameters, `s` is the exponent of the
tower and `x = exp logX` is the length of the prime sum. -/
lemma q₂_le : (P.q₂ D.towerExp : ℝ) ≤ D.x ^ (33 * (P.q₀ * P.d)) := by
  have h_exponent : (D.towerExp + 6 : ℝ) ≤ 33 * D.logX := by
    linarith [D.towerExp_le, D.constantBound_le, D.mul_log_logB_le_logX,
      (le_constantBound (P := P)).1]
  refine pow_le_of_le_log (exp_pos D.logX) ?_
  calc log (P.q₂ D.towerExp : ℝ) = (D.towerExp + 6 : ℝ) * log (P.q₀ * P.d) := by
        simp [q₂, log_pow]
    _ ≤ (D.towerExp + 6 : ℝ) * (P.q₀ * P.d) :=
      mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
    _ ≤ 33 * D.logX * (P.q₀ * P.d) :=
      mul_le_mul_of_nonneg_right h_exponent (by positivity)
    _ = ((33 * (P.q₀ * P.d) : ℕ) : ℝ) * log D.x := by
      rw [log_exp]
      push_cast
      ring

/-! ### Weights

The bounds `a / x₁ ≤ κ ≤ b` and `κ + x⁴² ≤ 2 b` for the weight `κ = D.weight σ` are the imported
lemmas `weight_mem_Icc`, `weight_le_b` and `weight_add_x_pow_le_two_mul_b`; those for the sequence
`D.shiftedWeight` are `shiftedWeight_mem_Icc` and `log_shiftedWeight_le`. -/

/-! ### Primes, levels and the number `Ω`

The bound `b²⁰ ≤ M ≤ b²²` is `M_mem_Icc`; the range for the level is `logLevelTarget_mem_Icc`,
`log_N_mem_Icc_logLevelTarget` and `log_N_mem_Icc`. How the three primes split in `E` is in
`New.Parameters.star_mem_iff_notMem`, `New.Parameters.intValuation_eq_of_mul_star` and
`New.Data.q_eq_levelPrime`. -/

/-- Each of the two prime factors `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` of the number
`M = p₀ p₁` of admissible data exceeds `b²` and is smaller than the prime `N` (the level). -/
lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N :=
  ⟨D.lt_of_hasLogBound, D.lt_of_hasLogBound⟩

/-- For the exponent `s = D.towerExp` of admissible data, the real number
`Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E` is at most `1`. Here `γ` is Euler's
constant, `χ_K` the quadratic character of `K = ℚ(√-d)` and `rd_E` the root discriminant of the
field `E = P.E s`, a cyclotomic extension of `K`. -/
lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by
  -- Instance search knows the upper bound `|Ω| ≤ exp 0`.
  simpa using le_of_abs_le (D.hasLogUpper_iff.1
    (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))

/-- For admissible data `D` over the parameters `P`, `20 log b ≤ log (M / Ω) ≤ 23 log b`. -/
lemma log_M_div_bigOmega_mem_Icc :
    log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  have h_lower : D.b ^ 20 ≤ D.M / P.bigOmega D.towerExp :=
    D.M_mem_Icc.1.trans (le_div_self (by positivity) bigOmega_pos D.bigOmega_le_one)
  -- By sizes: `M ≤ b²²` and `1 / Ω ≤ x¹³`.
  have h_upper : D.M / P.bigOmega D.towerExp ≤ D.b ^ 23 := D.le_of_hasLogBound
  constructor
  · simpa using log_le_log (by positivity) h_lower
  · simpa using log_le_log (HasLogBound.pos D) h_upper

/-- For admissible data `D`, `log (M rd_E / 2π)` lies between `19 log b` and `23 log b`.
Here `M = D.M` is the product of the two principal-level primes, `rd_E = D.rootDisc` is the root
discriminant, and `log b = D.logB`. -/
lemma log_M_mul_rootDisc_mem_Icc :
    log (D.M * D.rootDisc / (2 * π)) ∈ Icc (19 * D.logB) (23 * D.logB) :=
  log_mul_div_two_pi_mem_Icc D.le_of_hasLogBound D.M_mem_Icc
    ⟨one_le_rootDiscr D.E, D.le_of_hasLogBound⟩

end New.Data
