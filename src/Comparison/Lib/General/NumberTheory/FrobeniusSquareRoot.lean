module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Frobenius on a square root

Let `p` be an odd prime and `R` a commutative ring in which `p = 0`. If `x ∈ R` is a square root of
an integer `D`, then `x ^ p = (D / p) x`: the Frobenius multiplies a square root of `D` by the
Legendre symbol. This is Euler's criterion `D ^ ((p - 1) / 2) ≡ (D / p)` carried into `R`.

At a prime `p` inert in `ℚ(√D)` the symbol is `-1`, so the Frobenius acts on `ℤ[√D] / p` as the
conjugation `√D ↦ -√D`. Both uses of "Frobenius = conjugation" in this development start here:
* the Siegel determinant (`SiegelZeros.Radicands.θ_pow_sub_mem`), for `D = d` and `D = e`;
* the CM field `ℚ(√-d)` of the strips (`New.QuadField.chiK_eq_pow_of_sq_eq_neg` and
  `New.QuadField.eq_map_betaK_pow_iff`), for `D = -d`, where quadratic reciprocity then rewrites
  `(-d / p)` as `(p / d)`.

## Main results

* `New.intCast_pow_div_two_eq_of_natCast_eq_zero`: a congruence `D ^ (p / 2) ≡ c` modulo `p`
  holds in `R`.
* `New.pow_prime_eq_mul_of_sq_eq`: if `x ^ 2 = D` and `D ^ (p / 2) ≡ c` modulo `p`, then
  `x ^ p = c x`.
* `New.pow_prime_eq_legendreSym_mul`: if `x ^ 2 = D`, then `x ^ p = (D / p) x`.
-/

@[expose] public section

namespace New

variable {R : Type*} [CommRing R] {p : ℕ}

/-- Let `R` be a commutative ring in which `p = 0`. If `D ^ (p / 2) ≡ c` modulo `p` for integers
`D` and `c`, then `D ^ (p / 2) = c` in `R`. -/
lemma intCast_pow_div_two_eq_of_natCast_eq_zero (hpR : (p : R) = 0) {D c : ℤ}
    (h : (D : ZMod p) ^ (p / 2) = c) : (D : R) ^ (p / 2) = c := by
  -- `p` divides `D ^ (p / 2) - c`, and `p = 0` in `R`.
  have h_zmod : ((D ^ (p / 2) - c : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [h, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h_zmod
  have h_R : ((D ^ (p / 2) - c : ℤ) : R) = 0 := by
    rw [ht]
    push_cast
    rw [hpR, zero_mul]
  push_cast at h_R
  exact sub_eq_zero.1 h_R

/-- **Frobenius on a square root.** Let `p` be an odd prime and `R` a commutative ring in which
`p = 0`. If `x ^ 2 = D` and `D ^ (p / 2) ≡ c` modulo `p`, then `x ^ p = c x`. -/
lemma pow_prime_eq_mul_of_sq_eq [Fact p.Prime] (hp2 : p ≠ 2) (hpR : (p : R) = 0) {D c : ℤ}
    {x : R} (hx : x ^ 2 = D) (h : (D : ZMod p) ^ (p / 2) = c) : x ^ p = c * x := by
  -- `p = 2 (p / 2) + 1`, so `x ^ p = (x ^ 2) ^ (p / 2) x`.
  have h_odd : p = 2 * (p / 2) + 1 := by
    have := Nat.odd_iff.1 ((Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2)
    omega
  rw [h_odd, pow_succ, pow_mul, hx, intCast_pow_div_two_eq_of_natCast_eq_zero hpR h]

/-- **Frobenius on a square root**, with the Legendre symbol. Let `p` be an odd prime and `R` a
commutative ring in which `p = 0`. If `x ^ 2 = D`, then `x ^ p = (D / p) x`. -/
lemma pow_prime_eq_legendreSym_mul [Fact p.Prime] (hp2 : p ≠ 2) (hpR : (p : R) = 0) {D : ℤ}
    {x : R} (hx : x ^ 2 = D) : x ^ p = legendreSym p D * x :=
  pow_prime_eq_mul_of_sq_eq hp2 hpR hx (legendreSym.eq_pow p D).symm

end New
