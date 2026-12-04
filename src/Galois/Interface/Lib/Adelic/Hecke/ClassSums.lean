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
public import Twist.Lib.Adelic.Hecke.ClassSums

/-! # `Strip.Lib.Adelic.Hecke.ClassSums`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.Hecke.ClassSums`, split out of it in the layered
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

/-- The sesquilinear form `B` is positive definite and invariant under `ρ`. -/
structure IsUnitary (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  /-- `B x x` is a positive real number for `x ≠ 0`. -/
  pos (x : V) (hx : x ≠ 0) : 0 < B x x
  /-- Every `ρ g` preserves `B`. -/
  map_map_eq (g : G) (x y : V) : B (ρ g x) (ρ g y) = B x y

end Unitary

end New

end CompactMean

/-!
## Commutation, integrality and a bound for class sums

Under `New.HasFiniteType`, the class sum commutes with a second class sum and with multiplication by
a constant.
-/

namespace New

open HasFiniteType Finset Nat

variable {G G' W : Type*} [Group G] [Group G'] {Γ K : Subgroup G} {Γ' K' : Subgroup G'}
  [AddCommMonoid W] [Module ℚ W] [TopologicalSpace G] [TopologicalSpace G'] [HasFiniteType Γ K]
  [HasFiniteType Γ' K'] {A : Type*} [Semiring A] [Algebra ℚ A]

/-- Class sums over `Γ \ G / K` and over `Γ' \ G' / K'` commute. -/
lemma classSum_comm (f : G → G' → W) :
    classSum Γ K (fun g : G ↦ classSum Γ' K' (f g)) =
      classSum Γ' K' fun g' : G' ↦ classSum Γ K fun g : G ↦ f g g' := by
  simpa only [classSum, finsum_eq_sum_of_fintype, smul_sum, smul_smul, mul_comm] using sum_comm

@[simp] lemma classSum_mul (a : A) (f : G → A) :
    classSum Γ K f * a = classSum Γ K fun g : G ↦ f g * a := by
  simp only [classSum, finsum_eq_sum_of_fintype, sum_mul, smul_mul_assoc]

end New

end
