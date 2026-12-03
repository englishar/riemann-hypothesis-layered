module

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Strip.Lib.Speed
public import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import all Strip.Lib.General.Algebra.AbsIntegrallyClosed

/-! # `Strip.Lib.General.Algebra.AbsIntegrallyClosed`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.Algebra.AbsIntegrallyClosed`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Algebra.AbsIntegrallyClosed` for the overview. -/

@[expose] public section

open Polynomial

namespace New.Variety

/-- The ring endomorphism `x ↦ x ^ p ^ f` of a commutative ring `B` in which the prime `p` is
zero. -/
@[simps! -fullyApplied]
def frobPow {p : ℕ} {B : Type*} [Fact (Nat.Prime p)] [CommRing B] (h : (p : B) = 0) (f : ℕ) :
    B →+* B :=
  -- The map is additive because the mixed terms of the binomial expansion are multiples of `p`.
  RingHom.mk' (powMonoidHom (p ^ f)) (by simp [add_pow_prime_pow_eq Fact.out, h])

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

namespace IsAbsIntegrallyClosed

/-- A nonempty directed union of absolutely integrally closed subrings is absolutely integrally
closed. The coefficients of a monic polynomial all occur in one member of the family. -/
lemma iSup_of_directed {ι : Type*} [Nonempty ι] {S : ι → Subring A}
    (hS : Directed (· ≤ ·) S) (h_closed : ∀ i, IsAbsIntegrallyClosed (S i)) :
    IsAbsIntegrallyClosed (⨆ i, S i : Subring A) := by
  classical
  let U : Subring A := ⨆ i, S i
  refine ⟨fun (P : U[X]) ↦ ?_⟩
  choose stage h_stage using fun x : U ↦ (Subring.mem_iSup_of_directed hS).mp x.property
  obtain ⟨i, hi⟩ := hS.finset_le (P.coeffs.image stage)
  have h_coeffs (x : U) (hx : x ∈ P.coeffs) : (x : A) ∈ S i :=
    hi (stage x) (Finset.mem_image_of_mem stage hx) (h_stage x)
  exact (h_closed i).exists_root_of_coeffs_subset_range (f := Subring.inclusion (le_iSup S i))
    fun x hx ↦ ⟨⟨x, h_coeffs x hx⟩, rfl⟩

/-- In a nonzero absolutely integrally closed ring `A`, for `n > 1` and any `c`, `b` in `A`, the
equation `x ^ n - c * x = b` has a solution `x` in `A`. -/
lemma exists_pow_sub_mul_eq [hA : IsAbsIntegrallyClosed A] [Nontrivial A] (n : ℕ)
    [hn : Fact (1 < n)] (c b : A) : ∃ x : A, x ^ n - c * x = b := by
  -- The solutions are the roots of a monic polynomial of degree `n > 1`.
  let P : A[X] := X ^ n - (C c * X + C b)
  have hP : P.IsMonicOfDegree n :=
    (isMonicOfDegree_X_pow A n).sub (natDegree_linear_le.trans_lt hn.out)
  have h_deg : 0 < P.natDegree := (zero_lt_one.trans hn.out).trans_eq hP.natDegree_eq.symm
  simpa [P, ← sub_sub, sub_eq_zero] using hA.exists_root P hP.monic h_deg

/-- A localization `B` of an absolutely integrally closed ring `A` at a submonoid is absolutely
integrally closed. -/
@[stacks 0DCN "second assertion"]
lemma of_isLocalization [hA : IsAbsIntegrallyClosed A] (S : Submonoid A) [Algebra A B]
    [IsLocalization S B] : IsAbsIntegrallyClosed B := by
  let := isAbsIntegrallyClosed_iff_tauCeti.mp hA
  exact isAbsIntegrallyClosed_iff_tauCeti.mpr
    (TauCeti.IsAbsolutelyIntegrallyClosed.of_isLocalization S)

/-! ### Maps to a domain -/

/-- Let `A` be absolutely integrally closed, `f : A →+* B` a ring map to a domain, and `P` a monic
polynomial over `A`. Every root `x` in `B` of the image of `P` is `f a` for some root `a` of `P`
in `A`. -/
lemma exists_root_map_eq [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    {P : A[X]} (hP : Monic P) (hx : P.eval₂ f x = 0) : ∃ a : A, P.IsRoot a ∧ f a = x := by
  let := isAbsIntegrallyClosed_iff_tauCeti.mp hA
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.mp (TauCeti.IsAbsolutelyIntegrallyClosed.splits hP)
  rw [hP.leadingCoeff, C_1, one_mul] at hs
  -- The product of the images of the linear factors vanishes in the domain `B`.
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ s, x = f a := by
    simpa [hs, eval₂_multiset_prod, Multiset.map_map, Function.comp_def, sub_eq_zero] using hx
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  exact ⟨a, by rw [hs]; simp [Polynomial.IsRoot], hax.symm⟩

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a ring map to a domain, then every
element of `B` that is integral along `f` lies in the image of `f`. -/
lemma mem_range_of_isIntegralElem [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    (hx : f.IsIntegralElem x) : x ∈ f.range := by
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨a, -, rfl⟩ := hA.exists_root_map_eq hP hPx
  exact ⟨a, rfl⟩

end IsAbsIntegrallyClosed

end New.Variety
