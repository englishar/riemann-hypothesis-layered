module

import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.CategoryTheory.Shift.Basic
public import Comparison.Lib.Speed
public import Galois.Interface.Lib.Adelic.Hecke.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-! # `Strip.Lib.Adelic.Hecke.Basic`: `Galois.Proof` part

The `Galois.Proof`-layer declarations of `Strip.Lib.Adelic.Hecke.Basic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Hecke.Basic` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Coset sums, transport and composition of Hecke operators

* `New.heckeFun_comp`, `New.heckeFun_comp_inv_mul`: transport of `New.heckeFun` along a group
  homomorphism, and its behaviour under left translation.
* `New.heckeFun_mem_levelSpace`: when the image under an operator lies in a level space.
-/

section HeckeBasic

open Set Function HasFiniteSupport DoubleCoset QuotientGroup Finset

variable {A : Type*}
  {G W W' : Type*} [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {π : Representation A G W} (K K' : Subgroup G) {χ' : K' →* A} (f : G → A) {v : W}
  {G' : Type*} [Group G']

variable {K K' f}

/-- Let `f` live on finitely many cosets `g K`. A linear map `L` that intertwines `π g` and `π' g`
at `v` for all `g` intertwines the two operators of `f` at `v`. -/
lemma map_heckeFun (L : W →ₗ[A] W') (h : HasFiniteCosets K f)
    {π' : Representation A G W'} (hL : ∀ g : G, L (π g v) = π' g (L v)) :
    L (heckeFun π K f v) = heckeFun π' K f (L v) := by simp [heckeFun_eq_sum_toFinset h, hL]

end HeckeBasic

end New

end
