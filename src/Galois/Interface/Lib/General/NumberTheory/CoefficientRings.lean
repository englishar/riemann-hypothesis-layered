module

import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.Length
import TauCeti.Topology.Algebra.Valued.Integer
public import Galois.Interface.Lib.General.Algebra.AdicCompletion
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Galois.Interface.Lib.General.Algebra.FittingIdealsAndLengths

/-! # `Galois.Proof.Lib.General.NumberTheory.CoefficientRings`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.General.NumberTheory.CoefficientRings`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.General.NumberTheory.CoefficientRings` for the overview. -/

@[expose] public section

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open PadicInt IsDiscreteValuationRing NeZero IsLocalRing Module IntermediateField Finite Nat

variable {R X Y : Type*} [CommRing R]

variable (ℓ : ℕ) [ThePrime ℓ]

/-- The coefficient rings at ℓ: the ℤ_ℓ-subalgebras of ℚ̄_ℓ that are the ring of integers of some
finite Galois extension K of ℚ_ℓ inside ℚ̄_ℓ, that is, the elements of K of norm at most 1. -/
abbrev CoeffRing : Type :=
  Set.range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.toSubsemiring, fun r : ℤ_[ℓ] ↦
        (norm_algebraMap' (PadicAlgCl ℓ) (r : ℚ_[ℓ])).trans_le r.property⟩ ⊓
      K.toSubalgebra.restrictScalars ℤ_[ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

instance instFaithfulSMulPadicIntPadicAlgCl_lib : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ) := .trans ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)

/-- A coefficient ring O is cut out by some finite Galois extension K of ℚ_ℓ: its elements are
those of K of norm at most 1. -/
lemma CoeffRing.exists_mem_iff (O : CoeffRing ℓ) :
    ∃ K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField := by
  obtain ⟨_, K, rfl⟩ := O
  exact ⟨K, fun x ↦ Iff.rfl⟩

/-- The elements of a coefficient ring have norm at most 1. -/
@[simp]
lemma CoeffRing.norm_le_one (x : ↑O) : ‖x.val‖ ≤ 1 :=
  (CoeffRing.exists_mem_iff O).elim fun _ hK ↦ ((hK x.val).mp x.prop).1

/-- An element of ℚ̄_ℓ of norm at most 1 is integral over ℤ_ℓ. -/
lemma isIntegral_padicInt_of_norm_le_one {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    IsIntegral ℤ_[ℓ] x := by
  let y : Valued.integer (PadicAlgCl ℓ) := ⟨x, Valued.integer.mem_iff.mpr hx⟩
  have h_inclusion : (Valued.integer (PadicAlgCl ℓ)).subtype.comp
      (TauCeti.PadicAlgCl.padicIntToInteger ℓ) = algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) :=
    RingHom.ext TauCeti.PadicAlgCl.coe_padicIntToInteger
  rw [IsIntegral, ← h_inclusion]
  exact (TauCeti.PadicAlgCl.isIntegral_padicIntToInteger y).map
    (Valued.integer (PadicAlgCl ℓ)).subtype

/-- A coefficient ring O, the ring of integers of a finite Galois extension of ℚ_ℓ inside ℚ̄_ℓ, is
a finite ℤ_ℓ-module. -/
instance instFinitePadicIntSubtypePadicAlgClMemSubalgebraValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_lib : Module.Finite ℤ_[ℓ] O := by
  -- `O` lies in the image of the integral closure of `ℤ_[ℓ]` in `K`, which is a finite module
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  have h_fin : Module.Finite ℤ_[ℓ] (integralClosure ℤ_[ℓ] K.toIntermediateField) :=
    IsIntegralClosure.finite ℤ_[ℓ] ℚ_[ℓ] K (integralClosure ℤ_[ℓ] K)
  let incl : integralClosure ℤ_[ℓ] K.toIntermediateField →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ :=
    (K.val.restrictScalars ℤ_[ℓ]).comp (integralClosure ℤ_[ℓ] K).val
  refine .of_fg ((h_fin.fg_top.map incl.toLinearMap).of_le (S := O.val.toSubmodule) fun x hx ↦ ?_)
  obtain ⟨h_norm, h_mem⟩ := (hK x).mp hx
  exact ⟨⟨⟨x, h_mem⟩, coe_isIntegral_iff.mp (isIntegral_padicInt_of_norm_le_one h_norm)⟩,
    trivial, rfl⟩

/-- In a coefficient ring, x divides y exactly when the norm of y is at most the norm of x. -/
lemma CoeffRing.dvd_iff_norm_le (x y : ↑O) : x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := by
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  refine ⟨?_, fun h_le ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    simp [mul_le_of_le_one_right, norm_le_one]
  · -- the quotient `y / x` has norm at most `1` and lies in the field `K`
    have h_mem (z : ↑O) : z.val ∈ K.toIntermediateField := ((hK z).mp z.prop).2
    have h_norm : ‖y.val / x.val‖ ≤ 1 := by simpa using div_le_one_of_le₀ h_le (norm_nonneg _)
    have h_quot : y.val / x.val ∈ O.val := (hK _).mpr ⟨h_norm, div_mem (h_mem y) (h_mem x)⟩
    have h_zero (hx : x.val = 0) : y.val = 0 := by simpa [hx] using h_le
    exact ⟨⟨y.val / x.val, h_quot⟩, Subtype.ext (mul_div_cancel_of_imp' h_zero).symm⟩

/-- A coefficient ring O is a discrete valuation ring (`New.DVR O`: a domain and a DVR): it is a
Noetherian valuation ring, and it is not a field. -/
instance instDVRSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars : DVR O :=
  have : IsNoetherianRing O := .of_finite ℤ_[ℓ] O
  have h_total (x y : ↑O) : x ∣ y ∨ y ∣ x := by simp [CoeffRing.dvd_iff_norm_le, le_total]
  have : ValuationRing O := ValuationRing.iff_dvd_total.2 ⟨h_total⟩
  -- the maximal ideal of `O` lies over that of `ℤ_[ℓ]`, which is not zero
  { not_a_field' := Ideal.ne_bot_of_liesOver_of_ne_bot (not_a_field ℤ_[ℓ]) _ }

/-- The action of ℤ_ℓ on ℚ̄_ℓ is continuous, ℤ_ℓ being the unit ball `PadicInt.subring ℓ` of ℚ_ℓ. -/
instance instContinuousSMulPadicIntPadicAlgCl_lib : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ) := (subring ℓ).continuousSMul (PadicAlgCl ℓ)

/-- A coefficient ring O is compact, being finite over the compact ring ℤ_ℓ. -/
instance instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_lib : CompactSpace O := compactSpace ℤ_[ℓ] O

end New
