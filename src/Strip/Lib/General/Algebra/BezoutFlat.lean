module

import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.TotallySplit
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Strip.Lib.ClassField.Local.PadicClosure
public import Mathlib.Analysis.Complex.Cardinality
public import TauCeti.NumberTheory.Padics.Cardinality
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

/-! # `Galois.Discharge.Lib.PadicComparison.Descent.TestCategory`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.PadicComparison.Descent.TestCategory`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.PadicComparison.Descent.TestCategory` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Variety

section ReductionModP

open PrimeSpectrum CategoryTheory TensorProduct Ideal Function Module LinearMap WittVector
  Flat AlgebraTensorModule LocallyConstant Nat ZMod IsSMulRegular
  AlgebraicGeometry.StructureSheaf

variable (M S : Type _) {S' Λ : Type*} [CommRing M] [CommRing S] [CommRing S'] [Algebra M S]
  [AddCommGroup Λ] {f : S →+* S'} {p : ℕ}

/-! ### Reduction modulo an integer, flatness and torsion -/

variable {S M M' L : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M']
  [Module S M'] [AddCommGroup L] [Module S L] (f : M →ₗ[S] M') {m : ℕ}

/-- Over a Bézout domain, a torsion-free module is flat. -/
instance instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib [IsDomain S] [IsBezout S] [IsTorsionFree S L] : Flat S L := by
  rwa [flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]

end ReductionModP

end New.Variety

end
