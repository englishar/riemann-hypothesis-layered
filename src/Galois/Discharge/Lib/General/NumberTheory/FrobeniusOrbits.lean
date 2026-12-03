module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import Strip.Lib.Adelic.Adeles.Basic
public import Strip.Lib.General.NumberTheory.FrobeniusOrbits
import all Strip.Lib.General.NumberTheory.FrobeniusOrbits

/-! # `Strip.Lib.General.NumberTheory.FrobeniusOrbits`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.NumberTheory.FrobeniusOrbits`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.NumberTheory.FrobeniusOrbits` for the overview. -/

@[expose] public section

/-!
## Residue fields at self-conjugate places of a CM field

A count of the fixed points of an involution of a finite field, applied to the residue fields at
the finite places of a CM field `E` fixed by complex conjugation. If `E` has a primitive root of
unity of order `5040`, its integers contain a square root `i` of `-1` with `star i = -i`, and an `ω`
with `ω + star ω = 1` and `ω * star ω` even.
-/

section InertResidue

open Nat NumberField New HasPrimitiveRoot5040 FiniteField Ideal Quotient selfAdjoint

/-- In a CM field `E` only finitely many places of prime norm are fixed by complex conjugation. -/
lemma New.finite_prime_q_star_eq (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    {w : FinPlace E | w.q.Prime ∧ star w = w}.Finite := by
  -- Such a place divides `y - ȳ` for every integer `y` of `E`, as `y` is congruent to a rational
  -- integer, and `y - ȳ ≠ 0` for some `y`.
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, y - star y ≠ 0 := by
    by_contra! h_fixed
    have h_int (z : 𝓞 E) : IsCMField.complexConj E z = z :=
      congrArg (algebraMap (𝓞 E) E) (sub_eq_zero.1 (h_fixed z)).symm
    have h_conj : starRingEnd E = RingHom.id E :=
      IsFractionRing.ringHom_ext (A := 𝓞 E) h_int
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x ↦ RingHom.congr_fun h_conj x)
  have h_divisors : {w : FinPlace E | y - star y ∈ w.asIdeal}.Finite := by
    simp [← dvd_span_singleton, finite_factors, hy]
  refine h_divisors.subset fun w ⟨hq_prime, hw⟩ ↦ ?_
  have : Fact w.q.Prime := ⟨hq_prime⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n • (1 : 𝓞 E ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal y :=
    mem_zmultiples_of_prime_card (p := w.q)
      (by rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]) one_ne_zero
  have h_mem : y - n ∈ w.asIdeal := Ideal.Quotient.eq.1 (by simp [← hn])
  have h_star_mem : star (y - n) ∈ w.asIdeal := mem_star_place.1 (by rwa [hw])
  simpa using w.asIdeal.sub_mem h_mem h_star_mem

end InertResidue

/-! ## Frobenius on the roots of polynomials over a finite field -/

namespace New

open Polynomial FiniteField Nat Multiset

attribute [local instance low] Fintype.ofFinite

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- If `P` over `k` and `Q` over a finite extension `k'` are irreducible with a common root,
the degree of `Q` is the degree of `P` divided by its gcd with `[k' : k]`. -/
lemma natDegree_eq_div_gcd_of_common_root (k' : Type*) [Field k'] [Finite k'] [Algebra k k']
    [Algebra k' K] {P : k[X]} {Q : k'[X]} (hP : Irreducible P) (hQ : Irreducible Q)
    {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) :
    Q.natDegree = P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') := by
  have h_iterate :
      (fun y : K ↦ y ^ Nat.card k)^[Module.finrank k k'] = fun y ↦ y ^ Nat.card k' := by
    funext y
    rw [pow_iterate, ← Module.natCard_eq_pow_finrank (K := k) (V := k')]
  rw [← minimalPeriod_frobenius_of_root hQ hxQ, ← h_iterate,
    Function.minimalPeriod_iterate_eq_div_gcd Module.finrank_pos.ne',
    minimalPeriod_frobenius_of_root hP hxP]

end New
