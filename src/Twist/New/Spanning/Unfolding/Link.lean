module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
import TauCeti.LinearAlgebra.Matrix.Rank
public import Strip.New.Spanning.Unfolding.Terms
import Strip.Lib.Adelic.Unitary.GramMatrix
import Twist.Lib.DiscreteSeries.Bruhat.BigCell
public import Strip.New.Spanning.Unfolding.Link

/-! # `Strip.New.Spanning.Unfolding.Link`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Unfolding.Link`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Unfolding.Link` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Invariance of links and cells under the unipotent group

A vector `t` is orthogonal to `A` and `γ A` iff the coordinates at the `e*_a` of `t` and `γ⁻¹ t`
vanish. This describes the link in coordinates and gives its invariance under `besselU`.
-/

section StableCells
open Matrix Fin Fintype New.Floors FloorGroups Sum Function

namespace New

variable {F : Type*} [CommRing F] [StarRing F] {𝔰 : Shape} {T : Shape.Form 𝔰 F}

/-- The link in coordinates: a pair `p = (y, y')` of middle vectors is in the link of `γ` iff,
for some `a`, `γ` maps the vector with blocks `(a, y', 0)` to a vector with last two blocks
`(y, 0)`. -/
lemma mem_link {γ : T.G} {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → F} :
    p ∈ link γ ↔ ∃ a : Fin 𝔰.ϱ → F, (γ.val.val *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0))) ∘ inr = p ∘ inl ⊕ᵥ 0 := by
  constructor
  · rintro ⟨t, h_orth, rfl⟩
    obtain ⟨ht, hγt⟩ := orthogonal_isotropicFramePair_iff.1 h_orth
    -- The blocks of `γ⁻¹ t` are a free one, the second member of the pair, and `0`.
    have h_blocks : (fun a : Fin 𝔰.ϱ ↦ (γ⁻¹.val.val *ᵥ t) (inl a)) ⊕ᵥ
        ((linkMatrix γ *ᵥ t) ∘ inr ⊕ᵥ 0) = γ⁻¹.val.val *ᵥ t := by
      ext (a | b | a)
      exacts [rfl, by simp, (hγt a).symm]
    refine ⟨fun a ↦ (γ⁻¹.val.val *ᵥ t) (inl a), ?_⟩
    rw [mulVecLin_apply, h_blocks]
    ext (b | a) <;> simp [ht]
  · rintro ⟨a, ha⟩
    refine ⟨γ.val.val *ᵥ (a ⊕ᵥ (p ∘ inr ⊕ᵥ 0)), orthogonal_isotropicFramePair_iff.2
      ⟨fun a' ↦ congrFun ha (inr a'), by simp⟩, ?_⟩
    ext (b | b)
    exacts [by simpa using congrFun ha (inl b), by simp]

/-! ### The big cell -/

/-- Over a field `A` with involution, let `T.splitGram` be hermitian and invertible, with isometry
group `T.G`. Let `σ` fix the hyperbolic planes, and let `w_p = weylElem 𝔰.ϱ p` send `e_a` to
`p a • e*_a`. Let `t = T.frameGram σ 𝔰.top 𝔰.top` be the product of the last frame vector `z` with
`σ z`, and let `d` be the product of the first `ϱ` units of `p`. Let `T.frameGram (w_p σ)` be the
matrix of products of the frame `(e₁, …, e_ϱ, z)` with its image under `w_p σ`. Then `frameDisc N`
of this matrix, that is `|D_{ϱ+1}|² - N² |D_ϱ|²` in its leading minors `D_l`, equals
`d d̄ (t t̄ - N²)`. -/
theorem Filling.frameDisc_weylElem_mul {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    {σ : T.G} {p : ℕ → Aˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ) (N : A) :
    let t : A := T.frameGram σ 𝔰.top 𝔰.top
    let d : A := ∏ a : Fin 𝔰.ϱ, (p a).val
    frameDisc N (T.frameGram (weylElem 𝔰.ϱ p * σ).val) = d * star d * (t * star t - N ^ 2) := by
  intro t d
  -- The matrix is diagonal, with entries `p a` and `t`.
  have h_det : (T.frameGram (weylElem 𝔰.ϱ p * σ).val).det = d * t := by
    rw [frameGram_weylElem_mul hσ]
    simp [prod_univ_castSucc, d, t]
  have h_minor : leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) 𝔰.top.castSucc = d := by
    rw [frameGram_weylElem_mul hσ]
    simp [leadingMinor, submatrix_diagonal, castLE_injective, snoc, d]
  rw [frameDisc, h_det, h_minor, star_mul']
  ring

/-- Over a field with involution, let `T.splitGram` be hermitian and invertible. Let `ρ` fix the
hyperbolic planes, and let `w_r = weylElem 𝔰.ϱ r` send `e_a` to `r a • e*_a`. The link of `w_r ρ` is
the graph of the middle block of `ρ`: a pair lies in it if and only if its first member is the image
of the second under this block. -/
lemma Filling.mem_link_weylElem_mul_iff {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    {ρ : T.G} (hρ : ρ ∈ floorGroup 𝔰.ϱ) (r : ℕ → Aˣ)
    {v : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → A} :
    v ∈ link (weylElem 𝔰.ϱ r * ρ) ↔ ρ.val.val.toBlocks₂₂.toBlocks₁₁ *ᵥ (v ∘ inr) = v ∘ inl := by
  -- `mem_link` asks for an `a` with one block of `w_r ρ` sending it to `0`: `a = 0` will do.
  have h_ker (M : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) A) : ∃ a, M *ᵥ a = 0 := ⟨0, mulVec_zero M⟩
  rw [mem_link, coe_weylElem_mul hρ]
  simp [← elim_add_add, elim_eq_iff, h_ker, fromBlocks_mulVec]

/-- Over a field with involution, let `T.splitGram` be hermitian and invertible. Let `σ`, `τ` fix
the hyperbolic planes, and let `w_p = weylElem 𝔰.ϱ p` send `e_a` to `p a • e*_a`. Then `w_p σ` and
`w_q τ` have the same link exactly when `σ = τ`. -/
theorem Filling.link_weylElem_mul_eq_iff {A : Type} [Field A] [StarRing A] {T : 𝔰.Form A}
    {σ τ : T.G} {p q : ℕ → Aˣ} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hτ : τ ∈ floorGroup 𝔰.ϱ) :
    link (weylElem 𝔰.ϱ p * σ) = link (weylElem 𝔰.ϱ q * τ) ↔ σ = τ := by
  -- The link of `w_p σ` is the graph of the middle block of `σ`, and this block determines `σ`.
  constructor
  · intro h_link
    have h_mid : σ.val.val.toBlocks₂₂.toBlocks₁₁ = τ.val.val.toBlocks₂₂.toBlocks₁₁ := by
      refine ext_iff_mulVec.2 fun b ↦ ?_
      -- The pair of `τ b` and `b` lies in the link of `w_q τ`, hence in that of `w_p σ`.
      have h_mem : (τ.val.val.toBlocks₂₂.toBlocks₁₁ *ᵥ b) ⊕ᵥ b ∈ link (weylElem 𝔰.ϱ p * σ) := by
        simp [h_link, mem_link_weylElem_mul_iff hτ]
      simpa using (mem_link_weylElem_mul_iff hσ p).1 h_mem
    refine mul_left_cancel (a := weylElem 𝔰.ϱ p) (Subtype.ext (Units.ext ?_))
    rw [coe_weylElem_mul hσ, coe_weylElem_mul hτ, h_mid]
  · rintro rfl
    ext v
    simp [mem_link_weylElem_mul_iff, hσ]

end New

end StableCells

end
