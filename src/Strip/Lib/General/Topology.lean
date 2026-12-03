module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Separation.Connected
import TauCeti.NumberTheory.Padics.PrincipalUnits
public import Strip.Lib.Speed

/-! # `Galois.Discharge.Lib.General.Topology`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.General.Topology`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.General.Topology` for the overview. -/

@[expose] public section

open Set Topology in
/-- The image of a closed discrete set under a closed map is discrete. -/
lemma New.isDiscrete_image_of_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} (hS : IsDiscrete S) (h_closed : IsClosed S) (hf : IsClosedMap f) :
    IsDiscrete (f '' S) := by
  -- Each subset of the image is the image of a closed subset of S.
  refine isDiscrete_iff_forall_mem_exists_isClosed.2 fun t ht ↦ ⟨t, ?_, inter_eq_left.2 ht⟩
  rw [← inter_eq_right.mpr ht, ← image_inter_preimage]
  exact hf _ (isClosed_of_subset_discrete_closed inter_subset_left hS h_closed)

/-! ## Open subgroups, a tube lemma, and congruence modulo a principal ideal -/

/-- The subgroup U of G is an open subset of G. -/
@[to_additive /-- The additive subgroup U of G is an open subset of G. -/]
protected abbrev Subgroup.IsOpen {G : Type*} [Group G] [TopologicalSpace G] (U : Subgroup G) :
    Prop := IsOpen (X := G) U

/-- Tube lemma for a jointly continuous f: if W is a neighbourhood of f(x₀, y) for each y in a
compact set K, then f(x, y) ∈ W for all y in K and all x near x₀. -/
lemma IsCompact.eventually_forall_mem {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set Y} {x₀ : X} (hK : IsCompact K) (f : X → Y → Z) (W : Set Z)
    (h_nhds : ∀ y ∈ K, W ∈ nhds (f x₀ y)) (hf : Continuous f.uncurry := by fun_prop) :
    ∀ᶠ x : X in nhds x₀, ∀ y ∈ K, f x y ∈ W :=
  hK.eventually_forall_of_forall_eventually fun y hy ↦ hf.continuousAt (h_nhds y hy)

/-- For a compact topological group `Γ`, a compact space `Y`, and a discrete space `X`,
a continuous map `f : Γ × Y → X` satisfies `f (u, y) = f (1, y)` for all `y` on some open
normal subgroup of `Γ`. -/
lemma New.exists_openNormalSubgroup_apply_eq {Γ Y X : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [DiscreteTopology X] {f : Γ × Y → X} (hf : Continuous f) :
    ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U, ∀ y : Y, f (u, y) = f (1, y) := by
  -- Project the clopen set of failures to `Γ`. The projection is open and, since `Y` is compact,
  -- closed, so its complement is a clopen neighbourhood of `1`.
  have h_bad : IsClopen {p : Γ × Y | f p ≠ f (1, p.snd)} :=
    (isClopen_discrete {x : X × X | x.fst ≠ x.snd}).preimage (hf.prodMk (by fun_prop))
  have h_good : IsClopen (Prod.fst '' {p : Γ × Y | f p ≠ f (1, p.snd)})ᶜ :=
    ⟨(isOpenMap_fst _ h_bad.isOpen).isClosed_compl,
      (isClosedMap_fst_of_compactSpace _ h_bad.isClosed).isOpen_compl⟩
  simpa [Set.subset_def] using
    IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one h_good (by simp)

/-- Two elements x and y have the same class modulo the principal ideal (a) if and only if a divides
x − y. -/
lemma Ideal.mk_span_eq_iff_dvd_sub {R : Type*} [CommRing R] {a x y : R} :
    Quotient.mk (span {a}) x = Quotient.mk (span {a}) y ↔ a ∣ x - y :=
  Quotient.eq.trans mem_span_singleton
