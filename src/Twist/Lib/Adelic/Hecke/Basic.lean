module

import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import Mathlib.RepresentationTheory.Coinduced
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.CategoryTheory.Shift.Basic
public import Comparison.Lib.Speed
public import Strip.Lib.Adelic.Hecke.Basic

/-! # `Strip.Lib.Adelic.Hecke.Basic`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Hecke.Basic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Hecke.Basic` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Level spaces, Hecke operators, class sums and volumes

The sums are Mathlib's `finsum`, which is zero when the support is infinite. Since `Nat.card` of an
infinite group is zero, a class with infinite stabiliser has weight zero.
-/

section HeckeDefs

open DoubleCoset MeasureTheory Subgroup IsLocallyConstant

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

variable {A G W} (π : Representation A G W) (Γ K H : Subgroup G)

/-- The Hecke operator of the double coset KgK: the sum of π(h) over chosen representatives h of
the cosets hK in KgK (zero if there are infinitely many). -/
def heckeCoset (g : G) : Module.End A W := heckeFun π K ((doubleCoset g K K).indicator 1)

end HeckeDefs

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

/-- On a vector fixed by `J`, the operator of `J t J` is the sum over any family `r` in `J t J` that
meets each coset `j t J` exactly once. -/
lemma heckeCoset_eq_sum {R ι : Type*} [CommSemiring R] [Module R W]
    {J : Subgroup G} {t : G} {ρ : Representation R G W} {y : W} (hy : y ∈ levelSpace ρ J)
    {s : Finset ι} {r : ι → G}
    (h_mem : ∀ a ∈ s, r a ∈ doubleCoset t J J)
    (h_inj : ∀ a ∈ s, ∀ b ∈ s, (r a)⁻¹ * r b ∈ J → a = b)
    (h_cover : ∀ j ∈ J, ∃ a ∈ s, (r a)⁻¹ * (j * t) ∈ J) :
    heckeCoset ρ J t y = ∑ a ∈ s, ρ (r a) y := by
  -- The indicator of `J t J` is right `J`-invariant, and the cosets `r a J` cover its support.
  have h_right (g : G) (k : J) : (doubleCoset t J J).indicator (1 : G → R) (g * k) =
      (doubleCoset t J J).indicator 1 g := by
    classical simp [Set.indicator_apply, mul_mem_doubleCoset_iff_of_mem k.property]
  have h_all (g : G) (hg : (doubleCoset t J J).indicator (1 : G → R) g ≠ 0) :
      ∃ a ∈ s, (r a : G ⧸ J) = g := by
    obtain ⟨j, hj, l, hl, rfl⟩ := mem_doubleCoset.1 (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨a, ha, h_coset⟩ := h_cover j hj
    exact ⟨a, ha, QuotientGroup.eq.2 (by simpa only [mul_assoc] using mul_mem h_coset hl)⟩
  rw [heckeCoset, (heckeFun_eq_sum h_right hy
    (fun a ha b hb h_eq ↦ h_inj a ha b hb (QuotientGroup.eq.1 h_eq)) h_all).2]
  exact sum_congr rfl fun a ha ↦ by simp [Set.indicator_of_mem (h_mem a ha)]

end HeckeBasic

end New

end
