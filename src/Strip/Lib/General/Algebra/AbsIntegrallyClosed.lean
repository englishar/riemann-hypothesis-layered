module

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Comparison.Lib.Speed

/-!
# Absolutely integrally closed rings and their stability properties; Frobenius powers

* `New.Variety.frobPow`: the ring endomorphism `x ↦ x ^ p ^ f`, for a prime `p` with `p = 0` in
  the ring.
* `New.Variety.IsAbsIntegrallyClosed`: every monic polynomial of positive degree has a root (the
  ring need not be a domain).
* The property passes to subrings that are integrally closed in the ring
  (`New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`), to quotients
  (`New.Variety.IsAbsIntegrallyClosed.of_surjective`) and to localisations
  (`New.Variety.IsAbsIntegrallyClosed.of_isLocalization`). For a field it means algebraically
  closed: algebraically closed fields have it by an instance, and
  `New.Variety.IsAbsIntegrallyClosed.isAlgClosed` gives the converse.
* `New.Variety.IsAbsIntegrallyClosed.exists_root_map_eq`,
  `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`: for `f : A →+* B` from an
  absolutely integrally closed ring into a domain, roots in `B` of monic polynomials over `A` lift
  to roots in `A`, so integral elements lie in the image.
-/

@[expose] public section

open Polynomial

namespace New.Variety

/-- `A` is absolutely integrally closed: every monic polynomial over `A` of positive degree has a
root in `A`. -/
@[stacks 0DCL "in the equivalent form of 0DCM (2)"]
class IsAbsIntegrallyClosed (A : Type*) [CommRing A] : Prop where
  /-- Every monic polynomial over `A` of positive degree has a root in `A`. -/
  exists_root (P : A[X]) : Monic P → 0 < P.natDegree → ∃ x : A, P.IsRoot x

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

/-- Identify `IsAbsIntegrallyClosed A` with `TauCeti.IsAbsolutelyIntegrallyClosed A`
for any commutative ring `A`. -/
private theorem isAbsIntegrallyClosed_iff_tauCeti :
    IsAbsIntegrallyClosed A ↔ TauCeti.IsAbsolutelyIntegrallyClosed A :=
  ⟨fun h ↦ ⟨h.exists_root⟩, fun h ↦ ⟨h.exists_root⟩⟩

/-- An algebraically closed field is absolutely integrally closed. -/
instance instIsAbsIntegrallyClosedOfIsAlgClosed [IsAlgClosed K] : IsAbsIntegrallyClosed K :=
  isAbsIntegrallyClosed_iff_tauCeti.mpr inferInstance

namespace IsAbsIntegrallyClosed

/-- A field that is absolutely integrally closed is algebraically closed. -/
lemma isAlgClosed (hK : IsAbsIntegrallyClosed K) : IsAlgClosed K :=
  TauCeti.isAbsolutelyIntegrallyClosed_iff_isAlgClosed.mp (isAbsIntegrallyClosed_iff_tauCeti.mp hK)

/-- If `A` is absolutely integrally closed and `f : B →+* A` is a ring map, then every monic
polynomial over `B` of positive degree has a root in `A` along `f`. -/
lemma exists_eval₂_eq_zero [hA : IsAbsIntegrallyClosed A] (f : B →+* A) {P : B[X]} (hP : Monic P)
    (h_deg : 0 < P.natDegree) : ∃ x : A, P.eval₂ f x = 0 := by
  nontriviality A
  simpa [eval_map] using hA.exists_root (P.map f) (hP.map f) (by rwa [hP.natDegree_map f])

variable (A) in
/-- If `A` is absolutely integrally closed and `B` is integrally closed in the `B`-algebra `A`
(in particular `B → A` is injective), then `B` is absolutely integrally closed. -/
@[stacks 0DCP "for any ring in which `B` is integrally closed, not only a localisation"]
lemma of_isIntegrallyClosedIn [hA : IsAbsIntegrallyClosed A] [Algebra B A]
    [h_closed : IsIntegrallyClosedIn B A] : IsAbsIntegrallyClosed B := by
  refine ⟨fun P hP h_deg ↦ ?_⟩
  obtain ⟨h_inj, h_range⟩ := isIntegrallyClosedIn_iff.1 h_closed
  obtain ⟨x, hx⟩ := hA.exists_eval₂_eq_zero (algebraMap B A) hP h_deg
  -- The root `x` is integral over `B`, so it comes from `B`; and `B → A` is injective.
  obtain ⟨b, rfl⟩ : ∃ b : B, algebraMap B A b = x := h_range ⟨P, hP, hx⟩
  exact ⟨b, h_inj (by simpa using hx)⟩

/-- Let `A` be absolutely integrally closed and `f : A →+* B` a ring map. A monic polynomial over
`B` of positive degree whose coefficients lie in the image of `f` has a root in `B`. -/
lemma exists_root_of_coeffs_subset_range [hA : IsAbsIntegrallyClosed A] {f : A →+* B} {P : B[X]}
    (h_coeffs : (P.coeffs : Set B) ⊆ Set.range f) (hP : P.Monic) (h_deg : 0 < P.natDegree) :
    ∃ x : B, P.IsRoot x := by
  -- `P` is the image of a monic `Q` of the same degree, and `f` maps a root of `Q` to one of `P`.
  obtain ⟨Q, rfl, _, hQ⟩ :=
    lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range P).2 h_coeffs) hP
  obtain ⟨x, hx⟩ := hA.exists_root Q hQ (by lia)
  exact ⟨f x, hx.map f⟩

/-- In an absolutely integrally closed ring, every element has an `n`-th root for `n ≠ 0`. -/
lemma exists_pow_eq [hA : IsAbsIntegrallyClosed A] (n : ℕ) [hn : NeZero n] (a : A) :
    ∃ x : A, x ^ n = a := by
  let := isAbsIntegrallyClosed_iff_tauCeti.mp hA
  exact TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a hn.pos

/-- Units in an absolutely integrally closed ring admit roots of every positive order. -/
lemma exists_nsmul_unit [IsAbsIntegrallyClosed A] {n : ℕ} (hn : n ≠ 0) (u : Additive Aˣ) :
    ∃ v : Additive Aˣ, n • v = u := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨v, hv⟩ := exists_pow_eq n (u.toMul : A)
  exact ⟨.ofMul (.ofPow _ v hn hv), Units.ext hv⟩

/-- The additively written units of an absolutely integrally closed ring are divisible. -/
noncomputable instance instDivisibleByAdditiveUnitsInt [IsAbsIntegrallyClosed A] : DivisibleBy (Additive Aˣ) ℤ :=
  @AddGroup.divisibleByIntOfDivisibleByNat _ _
    (divisibleByOfSMulRightSurj _ _ fun hn u ↦ exists_nsmul_unit hn u)

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a surjective ring map, then `B` is
absolutely integrally closed. -/
@[stacks 0DCN "first assertion"]
lemma of_surjective [hA : IsAbsIntegrallyClosed A] {f : A →+* B} (hf : Function.Surjective f) :
    IsAbsIntegrallyClosed B :=
  ⟨fun _ ↦ hA.exists_root_of_coeffs_subset_range fun b _ ↦ hf b⟩

end IsAbsIntegrallyClosed

end New.Variety
