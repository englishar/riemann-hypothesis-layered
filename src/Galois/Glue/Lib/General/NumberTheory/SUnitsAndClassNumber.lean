module

import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.House
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
public import Strip.Lib.General.NumberTheory.SUnitsAndClassNumber

/-! # `Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber`: `Galois.Glue` part

The `Galois.Glue`-layer declarations of `Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber` for the overview. -/

@[expose] public section

/-! ## Dirichlet's S-unit theorem -/

namespace New

open NumberField IsDedekindDomain Module WithZero Algebra Units Subgroup

variable {K : Type*} [Field K] [NumberField K] {S : Set (FinPlace K)}

/-- Dirichlet's `S`-unit theorem: for a finite set `S` of finite places (nonzero primes of `𝓞 K`),
the group of `S`-units is finitely generated, and its rank plus one is `#S` plus the number of
infinite places. -/
lemma SUnit.dirichlet_unit_theorem (hS : S.Finite) :
    Module.Finite ℤ (Additive (S.unit K)) ∧
    finrank ℤ (Additive (S.unit K)) + 1 = S.ncard + Fintype.card (InfinitePlace K) := by
  have : Finite S := hS.to_subtype
  refine ⟨Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr inferInstance), ?_⟩
  rw [TauCeti.finrank_sUnits_numberField, NumberField.Units.rank, Nat.card_coe_set_eq,
    Nat.add_right_comm, Nat.sub_add_cancel Fintype.card_pos, add_comm]

end New
