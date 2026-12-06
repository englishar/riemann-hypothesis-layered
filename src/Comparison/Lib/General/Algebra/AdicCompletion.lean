module

public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Jacobson.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
public import Comparison.Lib.Speed
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-! # `p`-adic places of `ℂ` and the valuation ring of `ℂ_p`

* `New.PadicField F p`, a normed field `F` that is a normed algebra over `ℚ_[p]`, with the
  instances for `ℂ_[p]` and `PadicAlgCl p`; `‖(p : F)‖ = p⁻¹` and `‖(n : F)‖ = 1` for `n` coprime
  to `p`;
* `New.PadicPlace p`, a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`, its conjugate, and the valuation
  ring `embValRing` of the complex numbers of norm at most `1` at `ιₚ`;
* `New.valRingCp p`, the ring of integers of `ℂ_[p]` (the elements of norm at most `1`), with its
  instances: a valuation ring, local, integrally closed, with fraction field `ℂ_[p]` and residue
  field of characteristic `p`;
* `New.smul_algebraMap_eq_algebraMap_smul`, the equivariance of `A → R` for a monoid acting on `A`
  and on the `A`-algebra `R`.

The Galois layer has its own file of this name, on adic completeness. -/

@[expose] public section

noncomputable section

namespace New

open Ideal Padic

/-! ### Normed fields over `ℚ_[p]` -/

/-- A normed field F that is a normed algebra over Q_p, not necessarily complete; the prime p is
read off from F (an `outParam`). -/
class PadicField (F : Type*) (p : outParam ℕ) [Fact p.Prime] [NormedField F] extends
  NormedAlgebra ℚ_[p] F

/-- A p-adic place of ℂ: a choice of ring homomorphism ιₚ from ℂ to C_p. -/
class PadicPlace (p : outParam ℕ) [Fact p.Prime] where
  /-- A ring homomorphism from ℂ to ℂ_p. -/
  ιₚ : ℂ →+* ℂ_[p]

export PadicPlace (ιₚ)

/-- The conjugate of a p-adic place of ℂ: precompose its embedding with complex conjugation. -/
abbrev PadicPlace.conj {l : ℕ} [Fact l.Prime] (j : PadicPlace l) : PadicPlace l :=
  ⟨j.ιₚ.comp (starRingEnd ℂ)⟩

/-- The valuation ring O_ι ⊂ ℂ of complex numbers whose image under ι : ℂ → ℂ_p has absolute
value at most 1. -/
noncomputable abbrev embValRing {p : ℕ} [Fact p.Prime] [ι : PadicPlace p] : ValuationSubring ℂ :=
  ((NormedField.valuation (K := ℂ_[p])).comap ιₚ).valuationSubring

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

noncomputable instance instPadicFieldPadicComplex : PadicField ℂ_[p] p where

noncomputable instance instPadicFieldPadicAlgCl : PadicField (PadicAlgCl p) p where

/-- The prime `p`, viewed in a `p`-adic field `F`, has norm `p⁻¹`. -/
lemma norm_p_eq_inv : ‖(p : F)‖ = (↑p)⁻¹ := by
  simpa using norm_algebraMap' F (p : ℚ_[p])

/-- The ring of integers of `ℂ_p`: the elements of norm at most one. It has the same elements as
Mathlib's `PadicComplexInt p`; here membership is the inequality `‖x‖ ≤ 1` by definition. -/
noncomputable def valRingCp (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] :=
  (NormedField.valuation (K := ℂ_[p])).integer

/-- An element `x : ℂ_[p]` lies in `valRingCp p` if and only if its norm is at most 1. -/
@[simp]
lemma mem_valRingCp {x : ℂ_[p]} : x ∈ valRingCp p ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- The canonical algebra map from `valRingCp p` to `ℂ_[p]` is the identity inclusion. -/
@[simp]
lemma valRingCp.algebraMap_apply (x : valRingCp p) : algebraMap (valRingCp p) ℂ_[p] x = x := rfl

/-- Divisibility `x ∣ y` in `valRingCp p` is equivalent to the norm inequality `‖y‖ ≤ ‖x‖`. -/
lemma valRingCp.dvd_iff_norm_le {x y : valRingCp p} : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ :=
  (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).dvd_iff_le

instance instValuationRingSubtypePadicComplexMemSubringValRingCp : ValuationRing (valRingCp p) :=
  inferInstanceAs (ValuationRing (NormedField.valuation (K := ℂ_[p])).integer)

instance instIsFractionRingSubtypePadicComplexMemSubringValRingCp : IsFractionRing (valRingCp p) ℂ_[p] :=
  inferInstanceAs (IsFractionRing (NormedField.valuation (K := ℂ_[p])).integer ℂ_[p])

instance instIsLocalRingSubtypePadicComplexMemSubringValRingCp : IsLocalRing (valRingCp p) := ValuationRing.isLocalRing (valRingCp p)

/-- The residue field of the valuation ring of `ℂ_[p]` has characteristic `p`, since `‖p‖ < 1`. -/
instance instCharPResidueFieldSubtypePadicComplexMemSubringValRingCp : CharP (IsLocalRing.ResidueField (valRingCp p)) p := by
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
  rw [← map_natCast (IsLocalRing.residue (valRingCp p)), IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  simpa [isUnit_iff_dvd_one, valRingCp.dvd_iff_norm_le] using PadicComplex.norm_p_lt_one p

instance instIsIntegrallyClosedSubtypePadicComplexMemSubringValRingCp : IsIntegrallyClosed (valRingCp p) :=
  inferInstanceAs (IsIntegrallyClosed (NormedField.valuation (K := ℂ_[p])).integer)

/-- A natural number prime to `p` has norm one in every normed field over `ℚ_[p]`. -/
lemma _root_.Nat.Coprime.norm_natCast_eq_one (h_coprime : p.Coprime n) (F : Type*)
    [NormedField F] [PadicField F p] : ‖(n : F)‖ = 1 := by
  simpa [norm_natCast_eq_one_iff.mpr h_coprime] using norm_algebraMap' F (n : ℚ_[p])

end New

namespace New

section RingActions

open Ideal MulSemiringAction AdicCompletion IsLocalization Algebra algebraMap

variable (M : Type*) {R : Type*} {S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S) {π : R}

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A R]
  (i : R →+* B) (f : M → B →+* B) (m : M)

/-! ### Actions of a monoid by ring endomorphisms -/

variable {M} [SMul M A]

/-- Let `M` act on `A` and on the `A`-algebra `R`. If `m • (a • r) = (m • a) • (m • r)`, then the
algebra map `A → R` is equivariant. -/
@[simp]
lemma smul_algebraMap_eq_algebraMap_smul [SMulDistribClass M A R] (a : A) :
    m • (a : R) = ↑(m • a) :=
  (algebraMap.smul' m a R).symm

end RingActions

end New

end
