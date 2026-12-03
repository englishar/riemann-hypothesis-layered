module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.SimpleRing.Principal
public import Strip.Lib.ClassField.Places.GaloisDefs
public import Galois.Glue.Lib.ClassField.Cohomology.ContinuousCocycles

/-! # `Strip.Lib.ClassField.Cohomology.ContinuousCocycles`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Cohomology.ContinuousCocycles`, split out of it in the layered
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

/-- For an `R`-module `M` and a character `χ : G →* Rˣ`, the representation of `G` on `M` in which
`g` acts as the scalar `χ g`. -/
def charRep (M : Type*) [AddCommGroup M] [Module R M] (χ : G →* Rˣ) : Representation R G M :=
  actionRep R M ((Units.coeHom R).comp χ)

end New

namespace New.DiscreteModule

variable {R Γ : Type} {G : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G]
  [TopologicalSpace G] (M A : DiscreteModule R Γ)

variable {M} {N P : DiscreteModule R Γ} (ι : M.Hom N) (π : N.Hom P) (φ : G →ₜ* Γ)

/-! ### Short exact sequences -/

/-- The equivariant maps `ι : M → N` and `π : N → P` form a short exact sequence. That is, `ι` is
injective, `π` is surjective, and the kernel of `π` is the image of `ι`. -/
def IsShortExact : Prop := (⇑ι).Injective ∧ (⇑ι).Exact π ∧ (⇑π).Surjective

variable {ι π} (W : Submodule R A.V) (h : ∀ (g : Γ), W ≤ Submodule.comap (A.ρ g) W)

/-- A short exact sequence of discrete `Γ`-modules stays short exact after restriction along a
continuous homomorphism `φ : G → Γ`. -/
lemma IsShortExact.restrictAlong (h_exact : IsShortExact ι π) :
    (M.restrictAlong φ).IsShortExact (N := N.restrictAlong φ) (P := P.restrictAlong φ)
      ⟨ι.toLinearMap, fun g : G ↦ ι.isIntertwining' (φ g)⟩
      ⟨π.toLinearMap, fun g : G ↦ π.isIntertwining' (φ g)⟩ :=
  h_exact

/-- A Γ-stable R-submodule W of a discrete Γ-module A, as a discrete Γ-module with the
restricted action. -/
abbrev submodule : DiscreteModule R Γ := of (A.ρ.subrepresentation W h)

/-- For a Γ-stable R-submodule W of a discrete Γ-module A, the quotient A ⧸ W as a discrete
Γ-module, with the action induced on cosets. -/
abbrev quotient : DiscreteModule R Γ :=
  of (A.ρ.quotient W h)
    -- The action on cosets is continuous, as `Γ × A → Γ × (A ⧸ W)` is an open quotient map.
    ((IsOpenQuotientMap.id.prodMap W.isOpenQuotientMap_mkQ).continuous_comp_iff.mp
      (W.mkQL.cont.comp A.continuous))
    (discrete := discreteTopology_iff_forall_isOpen.mpr fun s ↦
      (W.isOpenQuotientMap_mkQ.isQuotientMap.isOpen_preimage (s := s)).mp (isOpen_discrete _))

/-- For a `Γ`-stable submodule `W` of `A`, the inclusion and the quotient map form a short exact
sequence `0 → W → A → A ⧸ W → 0` of discrete `Γ`-modules. -/
lemma isShortExact_submodule (W : Submodule R A.V)
    (hW_stable : ∀ g : Γ, W ≤ Submodule.comap (A.ρ g) W) :
    (A.submodule W hW_stable).IsShortExact (P := A.quotient W hW_stable)
      ⟨W.subtype, fun _ : Γ ↦ rfl⟩ ⟨W.mkQ, fun _ : Γ ↦ rfl⟩ :=
  ⟨W.injective_subtype, LinearMap.exact_subtype_mkQ W, W.mkQ_surjective⟩

end New.DiscreteModule

/-!
## Counting continuous 1-cocycles along exact sequences

* `New.DiscreteModule.Hom.mapZ1`: the map on continuous 1-cocycles given by an equivariant map.
* `New.DiscreteModule.card_eq_mul_of_exact`: for an exact sequence of groups `0 → A → B → C`, a
  subgroup `W` of `B` has as many elements as its preimage in `A` times its image in `C`.
* `New.DiscreteModule.Hom.card_eq_card_comap_mul_card_map`: the same count for a group `W` of
  continuous 1-cocycles of `N`, along `0 → Z¹(M) → Z¹(N) → Z¹(P)` for `0 → M → N → P` exact.

Cardinalities are `Nat.card`, which is `0` on infinite types.
-/

section CocycleCounts

open Function Set AddSubgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  {M N P : DiscreteModule R Γ} (ι : M.Hom N) {π : N.Hom P}

/-- For a morphism ι: M → N of Γ-modules, the map on continuous 1-cocycles Z¹(M) → Z¹(N) given
by composing with ι. -/
abbrev Hom.mapZ1 : New.Z1 M.ρ →+ New.Z1 N.ρ :=
  pairMapZ1 (ContinuousMonoidHom.id Γ) ι.toLinearMap ι.isIntertwining

/-- Let `f : A → B` be injective and `g : B → C` have kernel the image of `f`. Then for every
additive subgroup `W` of `B`, the cardinality of `W` is that of its preimage under `f` times that of
its image under `g`. -/
lemma card_eq_mul_of_exact {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ B)
    (g : B →+ C) (hf : Injective f) (h_exact : Exact f g) (W : AddSubgroup B) :
    Nat.card W = Nat.card (comap f W) * Nat.card (map g W) := by
  -- The kernel of `g` on `W` is `W` met with the range of `f`, a copy of `comap f W`; its
  -- index in `W` is the order of the image.
  have h_ker : Nat.card (comap f W) = Nat.card (g.ker.addSubgroupOf W) := by
    rw [← card_map_of_injective hf, map_comap_eq, h_exact.addMonoidHom_ker_eq,
      ← addSubgroupOf_map_subtype, card_subtype]
  rw [h_ker, ← relIndex_ker, relIndex, card_mul_index]

/-- In a short exact sequence `0 → M → N → P → 0` of discrete `Γ`-modules, given by `ι : M → N` and
`π : N → P`, the number of elements of `N` is that of `M` times that of `P`. -/
lemma IsShortExact.card_eq_card_mul_card {ι : M.Hom N} (h : M.IsShortExact ι π) :
    Nat.card N = Nat.card M * Nat.card P := by
  obtain ⟨h_inj, h_exact, h_surj⟩ : Injective ι ∧ Exact ι π ∧ Surjective π := h
  -- Count along `W = ⊤`: its preimage is all of `M` and, as `π` is onto, its image all of `P`.
  have h_card : Nat.card (⊤ : AddSubgroup N) =
      Nat.card (comap (ι : M →+ N) ⊤) * Nat.card (map (π : N →+ P) ⊤) :=
    card_eq_mul_of_exact (ι : M →+ N) (π : N →+ P) h_inj h_exact ⊤
  rwa [comap_top, map_top_of_surjective (π : N →+ P) h_surj, card_top, card_top, card_top] at h_card

/-- For an injective equivariant map `ι : M → N`, a function `f : Γ → M` is a continuous 1-cocycle
as soon as `ι ∘ f` is one. -/
private lemma mem_Z1_of_injective_of_comp_mem_Z1 (hι : Injective ι) (f : Γ → M)
    (hf : ⇑ι ∘ f ∈ New.Z1 N.ρ) : f ∈ New.Z1 M.ρ := by
  obtain ⟨hf_cont, hf_cocycle⟩ : Continuous (⇑ι ∘ f) ∧
      ∀ g g' : Γ, ι (f (g * g')) = ι (f g) + N.ρ g (ι (f g')) := hf
  refine ⟨?_, fun g g' ↦ hι ?_⟩
  · -- `M` is discrete, and each fibre of `f` is a fibre of `ι ∘ f` since `ι` is injective.
    exact (((IsLocallyConstant.iff_continuous _).2 hf_cont).desc f ⇑ι hι).continuous
  · simpa [ι.isIntertwining] using hf_cocycle g g'

/-- Let `ι : M → N` be injective and `π : N → P` have kernel the image of `ι`. Then for every
additive subgroup `W` of the continuous 1-cocycles of `N`, the cardinality of `W` is that of its
preimage in the cocycles of `M` times that of its image in the cocycles of `P`. -/
lemma Hom.card_eq_card_comap_mul_card_map (hι : Injective ι) (h_exact : Exact ι π)
    (W : AddSubgroup (New.Z1 N.ρ)) :
    Nat.card W = Nat.card (comap ι.mapZ1 W) * Nat.card (map π.mapZ1 W) := by
  -- Injectivity and exactness pass from `M → N → P` to the cocycles.
  have h_inj_Z1 : Injective ⇑ι.mapZ1 := fun a b h_eq ↦
    Subtype.ext (funext fun x ↦ hι (congrFun (congrArg Subtype.val h_eq) x))
  have h_exact_Z1 : Exact ⇑ι.mapZ1 ⇑π.mapZ1 := by
    refine fun c ↦ ⟨fun h_zero ↦ ?_, ?_⟩
    · -- If `π ∘ c = 0`, every value of `c` comes from `M`, and the chosen preimages form a cocycle.
      have h_pt (x : Γ) : ∃ m : M, ι m = (c : Γ → N) x :=
        (h_exact _).mp (congrFun (congrArg Subtype.val h_zero) x)
      choose f hf using h_pt
      have h_comp : ⇑ι ∘ f = (c : Γ → N) := funext hf
      have hf_mem : f ∈ New.Z1 M.ρ :=
        mem_Z1_of_injective_of_comp_mem_Z1 ι hι f (by simp [h_comp])
      exact ⟨⟨f, hf_mem⟩, Subtype.ext h_comp⟩
    · -- A cocycle `ι ∘ a` goes to `π ∘ ι ∘ a = 0`.
      rintro ⟨a, rfl⟩
      ext x
      exact h_exact.apply_apply_eq_zero ((a : Γ → M) x)
  exact card_eq_mul_of_exact ι.mapZ1 π.mapZ1 h_inj_Z1 h_exact_Z1 W

end New.DiscreteModule

end CocycleCounts

end
