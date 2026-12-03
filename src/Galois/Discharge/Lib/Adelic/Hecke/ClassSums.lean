module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.DoubleCoset.Mass
public import Strip.Lib.Adelic.Hecke.Basic
public import Strip.Lib.Adelic.QuotientMeasure.Basic
public import Galois.Glue.Lib.Adelic.Hecke.ClassSums

/-! # `Strip.Lib.Adelic.Hecke.ClassSums`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Adelic.Hecke.ClassSums`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Hecke.ClassSums` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Smooth and unitary representations and the mean over a compact subgroup

Averaging a smooth representation over a compact subgroup, without Haar measure: the mean is the
finite average `New.classIntegral` of a function that is fixed by a subgroup of finite index.

* `New.map_compactMean_of_const`: a semilinear map that is constant on the `H`-orbit of `x` takes
  the same value at the mean of `x`.
* `New.map_compactMean_of_factor`: the case of `φ ∘ ρ g` with `φ` invariant under a subgroup `K`
  and `H ⊆ (g⁻¹ K g) · Stab x`.
-/

section CompactMean

open Subgroup Topology ComplexOrder DoubleCoset Module

namespace New

section Unitary

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

variable {ρ} in
/-- For a `ρ`-invariant scalar product `B`, the adjoint of `ρ g` is `ρ g⁻¹`. -/
lemma IsUnitary.adjoint_eq_inv {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (g : G) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  rw [← hB.map_map_eq g x, ρ.self_inv_apply]

end Unitary

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V} [TopologicalSpace G]

attribute [local instance] New.instModuleRat_lib

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

variable {ρ H}

/-! ### Properties of the mean -/

/-- Vectors in one `H`-orbit have the same mean over `H`. -/
@[simp] lemma compactMean_apply {h : G} (hh : h ∈ H) (x : V) :
    compactMean ρ H (ρ h x) = compactMean ρ H x :=
  calc _ = classIntegral ⊥ ⊤ fun p : H × H ↦ ρ (p.1⁻¹ * p.2) (ρ h x) :=
        map_compactMean (.id V) 1 1 (by simp)
    _ = compactMean ρ H x := (map_compactMean (.id V) 1 ⟨h, hh⟩ (by simp)).symm

/-- If `φ` is `K`-invariant and `H ⊆ (g⁻¹ K g) · Stab x`, then `φ ∘ ρ g` takes the same value on `x`
and on its mean over `H`. -/
lemma map_compactMean_of_factor {K : Subgroup G} {φ : V →ₗ[ℂ] W} {g : G}
    (hφ : ∀ k ∈ K, ∀ z : V, φ (ρ k z) = φ z)
    (h_factor : ∀ k ∈ H, ∃ u : G, g * u * g⁻¹ ∈ K ∧ ρ (u⁻¹ * k) x = x) :
    φ (ρ g (compactMean ρ H x)) = φ (ρ g x) := by
  refine map_compactMean_of_const (φ ∘ₗ ρ g) fun k hk ↦ ?_
  obtain ⟨u, hu, h_fix⟩ := h_factor k hk
  -- `g * k = (g * u * g⁻¹) * g * (u⁻¹ * k)`; the first factor lies in `K`, the last fixes `x`.
  calc φ (ρ g (ρ k x)) = φ (ρ (g * u * g⁻¹) (ρ g (ρ (u⁻¹ * k) x))) := by simp
    _ = φ (ρ g x) := by rw [hφ _ hu, h_fix]

@[simp] lemma compactMean_eq_self (x : V) (hx : x ∈ levelSpace ρ H 1) : compactMean ρ H x = x :=
  map_compactMean_of_const .id fun k hk ↦ by simpa using hx ⟨k, hk⟩

/-- For `ρ` smooth with invariant scalar product `B`, the mean of `ρ` over a compact subgroup `H`
is self-adjoint for `B`. -/
lemma IsUnitary.compactMean_adjoint {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (x y : V) :
    B (compactMean ρ H x) y = B x (compactMean ρ H y) := by
  -- Both sides equal `B` of the two means: in each variable, `B` against an `H`-fixed vector is
  -- constant on `H`-orbits.
  have h_right : ∀ h ∈ H, B (compactMean ρ H x) (ρ h y) = B (compactMean ρ H x) y := fun h hh ↦ by
    rw [← hB.map_map_eq h _ y, apply_compactMean hh]
  have h_left : ∀ h ∈ H, B (ρ h x) (compactMean ρ H y) = B x (compactMean ρ H y) := fun h hh ↦ by
    rw [← hB.map_map_eq h x, apply_compactMean hh]
  calc B (compactMean ρ H x) y = B (compactMean ρ H x) (compactMean ρ H y) :=
        (map_compactMean_of_const (B (compactMean ρ H x)) h_right).symm
    _ = B x (compactMean ρ H y) := map_compactMean_of_const (B.flip (compactMean ρ H y)) h_left

end New

end CompactMean

end
