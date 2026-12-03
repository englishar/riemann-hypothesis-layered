module

import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.TransversalWord
import Mathlib.GroupTheory.IndexNormal
import Strip.Lib.General.Groups.ProfiniteCharacters
public import Galois.Discharge.Lib.ClassField.Cohomology.ContinuousCocycles
public import Strip.Lib.ClassField.Cohomology.ShapiroCorestriction

/-! # `Strip.Lib.ClassField.Cohomology.ShapiroCorestriction`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Cohomology.ShapiroCorestriction`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Cohomology.ShapiroCorestriction` for the overview. -/

@[expose] public section

noncomputable section

/-! ## Reduction to steps of prime index and corestriction of cocycles -/

section SylowReduction

open QuotientGroup QuotientAddGroup Subgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {M : DiscreteModule R Γ} [CompactSpace Γ]

/-- The group `Y ≤ Z¹(Γ, M)` of cocycles contains every coboundary and a corestriction of each
cocycle in `Y' ≤ Z¹(U, M)`, for an open subgroup `U` of `Γ`. -/
structure HoldsCorestrictions (U : OpenSubgroup Γ) (Y' : AddSubgroup (Z1 (M.restrictTo U).ρ))
    (Y : AddSubgroup (Z1 M.ρ)) : Prop where
  /-- Every coboundary `g ↦ g m - m` lies in `Y`. -/
  coboundary_mem : ∀ m : M.V, M.coboundary m ∈ Y
  /-- Each `y ∈ Y'` is the Shapiro image (restrict to `U`, evaluate at the trivial coset) of a
  cocycle `F` with values in the functions `Γ ⧸ U → M` whose sum over `Γ ⧸ U` lies in `Y`. -/
  exists_corestriction :
    ∀ y ∈ Y', ∃ F : ↥(Z1 (M.funModule U).ρ), M.shapiroZ1 U F = y ∧ (M.sum U).mapZ1 F ∈ Y

end New.DiscreteModule

end SylowReduction

end
