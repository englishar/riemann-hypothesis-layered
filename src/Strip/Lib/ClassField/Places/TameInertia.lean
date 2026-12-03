module

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Topology.Algebra.Valued.ResidueField
public import Mathlib.Analysis.Complex.Cardinality
public import TauCeti.NumberTheory.Padics.Cardinality
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
import Strip.Lib.ClassField.Places.LocalFields

/-! # `Galois.Discharge.Lib.ClassField.Places.TameInertia`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.ClassField.Places.TameInertia`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.ClassField.Places.TameInertia` for the overview. -/

@[expose] public section

namespace New

open Polynomial IsSepClosed MulAction Subgroup Cohomology Set QuotientGroup Finset

variable {Γ k Ω : Type*} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {π : kˣ} (hπ : IsUniformizer A π.val) {s : Γ} (hs : s ∈ inertiaGroup Γ A)
  {n : ℕ} (hn : A.valuation n = 1) {y : Ω} (hy : y ^ n = algebraMap k Ω π)

namespace Cohomology

/-! ### Inertia and roots of order prime to the residue characteristic -/

/-- For `s` in inertia and a unit `w` of `A`, `s • w / w ≡ 1` modulo the maximal ideal. -/
lemma valuation_smul_div_sub_one_lt_one (hs : s ∈ inertiaGroup Γ A) {w : Ω} (hw : A w = 1) :
    A (s • w / w - 1) < 1 := by
  have hw_ne : w ≠ 0 := by aesop
  obtain ⟨-, h_frob⟩ := hs
  simpa [div_sub_one hw_ne, hw] using h_frob w

/-- If `n` is a unit of `A` and `y ^ n = π`, then `y ≠ 0` and `n ≠ 0`. -/
lemma ne_zero_of_tame_root {n : ℕ} (hn : A.valuation n = 1) {y : Ω}
    (hy : y ^ n = algebraMap k Ω π) : y ≠ 0 ∧ NeZero n := by
  have n_ne : n ≠ 0 := by aesop
  exact ⟨by rintro rfl; simpa [n_ne] using hy.symm, ⟨n_ne⟩⟩

end Cohomology

end New
