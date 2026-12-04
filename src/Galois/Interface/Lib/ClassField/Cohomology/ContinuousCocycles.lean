module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.SimpleRing.Principal
public import Strip.Lib.ClassField.Places.GaloisDefs
public import Strip.Lib.ClassField.Cohomology.ContinuousCocycles

/-! # `Strip.Lib.ClassField.Cohomology.ContinuousCocycles`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Cohomology.ContinuousCocycles`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Cohomology.ContinuousCocycles` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Submodule DistribMulAction

variable {R G M H N : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)
  [Group H] [TopologicalSpace H] [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [DiscreteTopology N] {ρ' : Representation R H N} (φ : H →ₜ* G) (u : M →ₗ[R] N)

variable {ρ}

/-! ### Representations given by a homomorphism -/

variable (R) in
/-- The `R`-linear representation of a monoid `G` on `M` obtained from a homomorphism `χ : G →* S`
into a monoid `S` acting `R`-linearly on `M`: `g` acts as `χ g`. -/
abbrev actionRep (M : Type*) [AddCommMonoid M] [Module R M] {G S : Type*} [Monoid G] [Monoid S]
    [DistribMulAction S M] [SMulCommClass S R M] (χ : G →* S) : Representation R G M :=
  (toModuleEnd R M).comp χ

end New
end
