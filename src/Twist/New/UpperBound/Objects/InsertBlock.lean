module

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Finset.Slice
public import Strip.Lib.DiscreteSeries.Theta.BlockRule
public import Strip.New.UpperBound.Objects.InsertBlock
public import Twist.Lib.DiscreteSeries.Theta.BlockRule

/-! # `Strip.New.UpperBound.Objects.InsertBlock`: `Twist` part

The `Twist`-layer declarations of `Strip.New.UpperBound.Objects.InsertBlock`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.InsertBlock` for the overview. -/

@[expose] public section

namespace New

open Fintype Finset

namespace CentreSystem

/-- Dropping centres keeps the separation: if `X` is separated with gap h, then so is the system
with the same data and a subset C of the centres. -/
lemma IsSeparated.subset {ι : Type} {X : CentreSystem ι} {h : ℕ} (hX : X.IsSeparated h)
    {C : Finset ι} (hC : C ⊆ X.centres) : IsSeparated { X with centres := C } h where
  length_mod_two c hc := hX.length_mod_two c (hC hc)
  odd_add_card := hX.odd_add_card
  stem_far c hc := hX.stem_far c (hC hc)
  block_far c hc c' hc' := hX.block_far c (hC hc) c' (hC hc')

variable {ι : Type} [DecidableEq ι] {X : CentreSystem ι} {h : ℕ} {B : Finset ι} {c : ι} {y : ℤ}

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {l : HCParam s} {l' : HCParam t} {σ : ℤˣ}

/-- Let X have separation h, let B be a set of its centres, c a centre outside B that is up, B' = B
∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of ranks n, n', where λ_B is the
stem with the blocks of B, lowered by ½ or 0. If h ≥ 500(n + n')³, then −l and −l' satisfy the block
rule with γ = −c + ⌈n/2⌉, γ' = −c + ⌈n'/2⌉: both have the gap 500(n + n')³, the shifted entries of
−l' are those of −l and a block centred at 0, and the coordinates of a common shifted entry have
equal signs if it is positive and opposite signs if it is negative. -/
theorem IsParam.isBlockRule_neg_insert_of_up {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_up : X.isUp c = true) :
    IsBlockRule (-X.center c + ((card n : ℤ) + 1) / 2) (-X.center c + ((card n' : ℤ) + 1) / 2)
      (-l) (-l') := by
  subst h_insert
  obtain ⟨h_entries, h_signs⟩ := hl.image_eq_union_and_sign_ne_iff hl' hX hB hc hcB
  rw [isBlockRule_iff_of_character_conj (hl.card_le_card_insert hl' hcB) rfl rfl]
  refine ⟨((hl.hasGap hX hB).mono h_gap).neg,
    ((hl'.hasGap hX (insert_subset hc hB)).mono h_gap).neg, ?_, fun x r h_eq ↦ ?_⟩
  · have h_neg : (univ.image fun r : n' ↦ l' r + (card n : ℤ) % 2).image Neg.neg =
        (univ.image fun x : n ↦ l x + (card n' : ℤ) % 2).image Neg.neg ∪
          centeredBlock (-X.center c) (card n' - card n) := by
      rw [h_entries, image_union, image_neg_centeredBlock]
    simpa only [image_image, Function.comp_def, neg_add, sub_eq_add_neg, Pi.neg_apply,
      centeredBlock] using h_neg
  · change -l x - (card n' : ℤ) % 2 = -l' r - (card n : ℤ) % 2 at h_eq
    change s x ≠ t r ↔ -l x - (card n' : ℤ) % 2 < 2 * -X.center c
    -- For an up centre, c counts for the entries above it.
    simp only [h_signs x r (by omega), CountsFor, h_up, ite_eq_left]
    omega

end CentreSystem

end New
