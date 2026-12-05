module

import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.CategoryTheory.Shift.Basic
public import Comparison.Lib.Speed
public import Twist.Lib.Adelic.Hecke.Basic

/-! # `Strip.Lib.Adelic.Hecke.Basic`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.Hecke.Basic`, split out of it in the layered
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

/-- Let `f (g * k) = f g` for `k ∈ K`. If `f` lives on finitely many cosets `g K`, so does its left
translate `g ↦ f (x⁻¹ * g)`. -/
lemma HasFiniteCosets.comp_inv_mul (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (x : G) :
    HasFiniteCosets K (fun g : G ↦ f (x⁻¹ * g)) := by
  -- The cosets where the translate lives are carried by `x⁻¹` to cosets where `f` lives.
  have h_value (q : G ⧸ K) : f (x⁻¹ • q).out = f (x⁻¹ * q.out) := by
    obtain ⟨k, hk⟩ := mk_out_eq_mul K (x⁻¹ * q.out)
    rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, hk, hf]
  refine (hf_fin.preimage (MulAction.injective x⁻¹).injOn).subset fun q hq ↦ ?_
  simpa [h_value] using hq

/-- Let `f` and `f'` live on finitely many cosets `g K`, let `f` be right `K`-invariant, and let `v`
be fixed by `K`. Applying the operator of `f` and then that of `f'` to `v` is the same as applying
the operator of `x ↦ ∑ f' g * f (g⁻¹ * x)`. The sum runs over the chosen representatives `g` of the
cosets where `f'` is nonzero. -/
lemma heckeFun_heckeFun (hf_fin : HasFiniteCosets K f) (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) {f' : G → A} (h' : HasFiniteCosets K f') :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : G ↦ ∑ q ∈ h'.toFinset, f' q.out * f (q.out⁻¹ * x)) v := by
  -- Each `π q.out (heckeFun π K f v)` is the operator of a left translate of `f` applied to `v`;
  -- then exchange the two sums.
  have h_linear : heckeFun π K (fun x : G ↦ ∑ q ∈ h'.toFinset, f' q.out * f (q.out⁻¹ * x)) =
      ∑ q ∈ h'.toFinset, f' q.out • heckeFun π K (fun x : G ↦ f (q.out⁻¹ * x)) := by
    simp [heckeFun, sum_smul, finsum_sum_comm, fun_smul_left (hf_fin.comp_inv_mul hf _),
      fun_smul_right, ← smul_smul, ← smul_finsum']
  rw [heckeFun_eq_sum_toFinset h', h_linear]
  simp [heckeFun_comp_inv_mul hf_fin hf hv]

end HeckeBasic

end New

end
