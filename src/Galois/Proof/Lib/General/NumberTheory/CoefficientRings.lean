module

import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Length
import TauCeti.Topology.Algebra.Valued.Integer
public import Galois.Proof.Lib.General.Algebra.AdicCompletion
public import Galois.Proof.Lib.General.Algebra.FittingIdealsAndLengths
public import Galois.Interface.Lib.General.NumberTheory.CoefficientRings

/-!
# Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules

The coefficient rings over which ℓ-adic lattices are taken, and, for modules over a local ring with
finite residue field, a comparison of length with cardinality.

* `New.length_le_of_card_le`, `New.length_le_of_card_dvd`: an inequality of cardinalities (the
  smaller module being finite) or a divisibility of cardinalities gives an inequality of lengths.
* `New.CoeffRing ℓ`: the rings of integers O of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ. Each is
  a finite ℤ_ℓ-module, compact, and a discrete valuation ring with divisibility read from the norm
  (`New.CoeffRing.dvd_iff_norm_le`).
* `New.CoeffRing.eventually_mem`: an element of norm at most 1 lies in all sufficiently large
  coefficient rings. That the rings are directed by inclusion is an instance.

Two imported notions occur in the statements:

* `New.ThePrime ℓ`: the class saying that ℓ is prime, which fixes the prime ℓ in scope;
* `New.DVR O`: O is an integral domain and a discrete valuation ring.
-/

@[expose] public section

namespace New

open PadicInt IsDiscreteValuationRing NeZero IsLocalRing Module IntermediateField Finite Nat

/-- A natural number prime to `ℓ` is a unit in every `ℤ_[ℓ]`-algebra. -/
lemma isUnit_natCast_of_not_dvd {ℓ n : ℕ} [Fact ℓ.Prime] {O : Type*} [Semiring O]
    [Algebra ℤ_[ℓ] O] (hn : ¬ℓ ∣ n) : IsUnit (n : O) := by
  simpa only [map_natCast] using
    (PadicInt.isUnit_natCast_iff.mpr hn).map (algebraMap ℤ_[ℓ] O)

variable {R X Y : Type*} [CommRing R]

/-- The residue field of a discrete valuation ring with finite quotients is finite, as the quotient
by its nonzero maximal ideal. -/
instance instFiniteResidueFieldOfHasFiniteQuotients_lib [IsDomain R] [IsDiscreteValuationRing R] [Ring.HasFiniteQuotients R] :
    Finite (ResidueField R) :=
  Ring.HasFiniteQuotients.finiteQuotient (not_a_field R)

section LocalRingLength

variable [IsLocalRing R] [Finite (ResidueField R)] [AddCommGroup Y] [Module R Y]

/-- Over a local ring `R` with finite residue field, an infinite module `Y` has infinite length. -/
lemma length_eq_top_of_infinite [Infinite Y] : length R Y = ⊤ := by
  by_contra h_length
  -- the cardinality of `Y` would be a power of the size of the residue field, hence not `0`
  have h_card : Nat.card Y ≠ 0 := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h_length
    rw [TauCeti.natCard_eq_pow_of_length_eq hn.symm]
    exact pow_ne_zero _ Nat.card_pos.ne'
  exact h_card Nat.card_eq_zero_of_infinite

variable [AddCommGroup X] [Module R X]

/-- Let `R` be a local ring with finite residue field, and let `X` and `Y` be `R`-modules. If `X`
is finite and `#X ≤ #Y`, then `length R X ≤ length R Y`. The inequality forces `Y` to be finite
too, since `Nat.card X` is positive and `Nat.card` is `0` for an infinite type. -/
lemma length_le_of_card_le [Finite X] (h_card : Nat.card X ≤ Nat.card Y) :
    length R X ≤ length R Y := by
  have : Finite Y := Nat.finite_of_card_ne_zero (Nat.card_pos.trans_le h_card).ne'
  have : IsArtinian R X := isArtinian_of_finite
  have : IsNoetherian R X := isNoetherian_of_finite R X
  have : IsArtinian R Y := isArtinian_of_finite
  have : IsNoetherian R Y := isNoetherian_of_finite R Y
  -- both cardinalities are powers of the size of the residue field: compare the exponents
  rw [TauCeti.natCard_eq_pow_length_toNat (A := R) (M := X),
    TauCeti.natCard_eq_pow_length_toNat (A := R) (M := Y),
    pow_le_pow_iff_right₀ Finite.one_lt_card] at h_card
  rw [← ENat.natCast_toNat (length_ne_top (R := R) (M := X)),
    ← ENat.natCast_toNat (length_ne_top (R := R) (M := Y))]
  exact_mod_cast h_card

/-- Let `R` be a local ring with finite residue field, and let `X` and `Y` be `R`-modules. If
`Nat.card X` divides `Nat.card Y`, then `length R X ≤ length R Y`. Since `Nat.card` is `0` for an
infinite type, the hypothesis says that either `Y` is infinite, or both modules are finite and
`#X` divides `#Y`. -/
lemma length_le_of_card_dvd (h_card : Nat.card X ∣ Nat.card Y) :
    length R X ≤ length R Y := by
  cases finite_or_infinite Y
  · have : Finite X := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' h_card)
    exact length_le_of_card_le (Nat.le_of_dvd Nat.card_pos h_card)
  · simp [length_eq_top_of_infinite (R := R) (Y := Y)]

end LocalRingLength

variable (ℓ : ℕ) [ThePrime ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

/-- In a coefficient ring `O`, an element `x` is a unit if and only if
`‖x.val‖ = 1`. -/
lemma CoeffRing.isUnit_iff_norm_eq_one (x : ↑O) : IsUnit x ↔ ‖x.val‖ = 1 := by
  simp [isUnit_iff_dvd_one, dvd_iff_norm_le, le_antisymm_iff]

/-- For a finite set s in ℚ̄_ℓ, some coefficient ring (the ring of integers of a finite Galois
extension of ℚ_ℓ inside ℚ̄_ℓ) contains all elements of ℚ_ℓ(s) of norm at most 1. -/
lemma CoeffRing.exists_mem_of_mem_adjoin (s : Finset (PadicAlgCl ℓ)) :
    ∃ O : CoeffRing ℓ, ∀ x ∈ adjoin ℚ_[ℓ] s, ‖x‖ ≤ 1 → x ∈ O.val :=
  -- the integers of the Galois closure of `ℚ_[ℓ](s)`, which contains that field
  ⟨⟨_, .adjoin ℚ_[ℓ] s, rfl⟩, fun _ hx h_norm ↦ ⟨h_norm, le_normalClosure _ hx⟩⟩

/-- The coefficient rings are directed by inclusion. -/
instance instIsDirectedOrderCoeffRing : IsDirectedOrder (CoeffRing ℓ) :=
  -- `CoeffRing ℓ` is the range of a monotone map on the lattice of finite Galois extensions
  have h_mono : Monotone fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
      K.toSubalgebra.restrictScalars ℤ_[ℓ] := fun _ _ h_le ↦ h_le
  (monotone_const.inf h_mono).directed_le.directedOn_range.isDirectedOrder

/-- An element of ℚ̄_ℓ of norm at most 1 lies in all sufficiently large coefficient rings: the
rings of integers of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ, ordered by inclusion. -/
lemma CoeffRing.eventually_mem {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, x ∈ O.val := by
  obtain ⟨O, hO⟩ := exists_mem_of_mem_adjoin {x}
  exact (Filter.eventually_ge_atTop O).mono fun O' h_le ↦
    h_le (hO x (subset_adjoin _ _ (by simp)) hx)

end New
