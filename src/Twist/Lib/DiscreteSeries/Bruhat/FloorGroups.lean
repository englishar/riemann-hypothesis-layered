module

import Mathlib.Order.CompletePartialOrder
public import Strip.Lib.Adelic.Witt.WittTheorem
public import Strip.Lib.DiscreteSeries.Bruhat.FloorGroups

/-! # `Strip.Lib.DiscreteSeries.Bruhat.FloorGroups`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Bruhat.FloorGroups`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.Lib.DiscreteSeries.Bruhat.FloorGroups` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors.FloorGroups

open Matrix BesselIndex Sum Subgroup Ring Fintype

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

/-! ### Inclusions, monotonicity and extreme cases -/

/-- In the fixer `H_ϱ` of all hyperbolic pairs, `Q_{ϱ+1}` cuts out the fixer `H_{ϱ+1}` of these
pairs and of `z`. -/
lemma partialUnitriangularGroup_inf_floorGroup_last :
    partialUnitriangularGroup (𝔰.top + 1) ⊓ floorGroup 𝔰.top = T.floorGroup 𝔰.n := by
  ext g
  rw [mem_inf, mem_partialUnitriangularGroup, mem_floorGroup, mem_floorGroup]
  refine ⟨?_, fun hf ↦ ⟨fun i j hij hj ↦ hf i j ?_, fun i j hj ↦ hf i j (hj.trans
    (Nat.lt_succ_self _))⟩⟩
  · rintro ⟨hp, hf⟩ i j hj
    obtain hlt | heq := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · exact hf i j hlt
    · have h_top : 𝔰.top = 𝔰.ϱ := rfl
      have hjj := floorOf_level_cases j
      by_cases hi : floorOf i < 𝔰.top
      · exact floorGroup_apply_row hf i j hi (by lia)
      · have hii := floorOf_level_cases i
        exact hp i j (by lia) (.inl ⟨hj, by lia⟩)
  · exact hj.elim And.left fun hn ↦ absurd hn (Nat.lt_irrefl _)

/-- For `s` in the step `𝒩_l = floorUnipotent l` and `a ≠ l`, the entry of `s` just above the
diagonal at the frame vectors `(a, a + 1)` vanishes. -/
lemma floorUnipotent_superdiag_eq_zero (a : Fin 𝔰.ϱ) (hs : s ∈ floorUnipotent l) (hl : l ≠ a) :
    s.val (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) = 0 := by
  obtain ⟨h_floor, h_unipotent⟩ := mem_inf.1 hs
  rw [← one_apply_ne (α := A) (besselFrame_injective.ne a.castSucc_lt_succ.ne)]
  obtain h_lt | h_gt := hl.symm.lt_or_gt
  · -- The row `a` has floor below `l`.
    exact apply_eq_one_apply_of_mem_floorGroup h_floor _ _
      (.inl (by simp only [besselFrame_castSucc, floorOf, h_lt, Fin.is_lt, and_self]))
  · -- Both indices are given the middle level `ϱ`.
    refine mem_unipotentBelow.1 h_unipotent _ _ ?_
    simp only [floorOf_besselFrame, level_besselFrame, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> lia

/-! ### Conjugation and projections -/

/-- A Weyl element depends only on the parameters of the pairs it exchanges. -/
lemma weylElem_eq_of_agree {q : ℕ → Aˣ} (h : ∀ a < l, p a = q a) :
    (weylElem l p : T.G) = weylElem l q := by
  ext i k
  by_cases floorOf k < l <;> simp [weylElem, weylOn, *]

/-- The Weyl element of length `l` does not depend on the parameter `p l`. -/
@[simp]
lemma weylElem_update (c : Aˣ) : (weylElem l (Function.update p l c) : T.G) = weylElem l p :=
  weylElem_eq_of_agree fun _ ha ↦ Function.update_of_ne ha.ne ..

/-- The diagonal entry `b` of the frame Gram matrix of `σ τ⁻¹`, that is the hermitian product of
`f_b` and `σ τ⁻¹ f_b`, is the hermitian product of `σ⁻¹ f_b = orbitPoint b σ` and
`τ⁻¹ f_b = orbitPoint b τ` (for isometries `σ τ : T.G` and `b : Fin 𝔰.n`), where `f_b` is the frame
vector number `b`. -/
lemma frameGram_eq_form_orbitPoint :
    T.frameGram (σ * τ⁻¹).val b b = star (orbitPoint b σ) ⬝ᵥ T.splitGram *ᵥ orbitPoint b τ := by
  -- Move both vectors by the isometry `σ`, which takes `orbitPoint b σ` to the frame vector.
  rw [← U.form_mulVec_mulVec σ, orbitPoint_eq_iff.1 rfl, orbitPoint, mulVec_mulVec, mulVec_mulVec]
  simp only [frameGram, coe_mul, InvMemClass.coe_inv, Units.val_mul, coe_units_inv,
    submatrix_apply, Pi.star_single, star_one, mul_assoc, mulVec_single, MulOpposite.op_one,
    one_smul, single_dotProduct, col_apply, one_mul]

/-- The hermitian product of `e_a` with its image `c e*_a` under the Weyl element of floor `a`
is `c`. -/
lemma frameGram_floorWeyl (c : Aˣ) :
    T.frameGram (floorWeyl a c : T.G).val a.castSucc a.castSucc = c := by
  simp only [frameGram, floorWeyl, submatrix_apply, besselFrame_castSucc, mul_weylOn_apply]
  simp [level, splitGram_eq_ite_oppositeIndex]

end New.Floors.FloorGroups

end
