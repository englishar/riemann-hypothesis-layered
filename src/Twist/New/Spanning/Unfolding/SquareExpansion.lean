module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Real.Sqrt
public import Strip.New.Spanning.RemainingTerms.Size
public import Strip.New.Spanning.Unfolding.Climbing
import Strip.Lib.Adelic.Unitary.CongruenceLevels
import Strip.New.Spanning.RemainingTerms.Sum
public import Strip.New.Spanning.Unfolding.SquareExpansion
public import Twist.New.Spanning.Unfolding.Climbing

/-! # `Strip.New.Spanning.Unfolding.SquareExpansion`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Unfolding.SquareExpansion`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Unfolding.SquareExpansion` for the overview. -/

@[expose] public section

namespace New

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

/-- Let `ϱ > 0`, so that the first frame vector `e₁` is orthogonal to the frame. If `g` maps `e₁` to
a multiple of itself, then the leading minors of positive size of `frameGram g`, the matrix of the
products of the frame with its image under `g`, vanish. -/
lemma leadingMinor_frameGram_eq_zero {R : Type} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
    (hϱ : 0 < 𝔰.ϱ) {g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R}
    (hg : ∀ j : 𝔰.BesselIndex, j ≠ 𝔰.besselFrame 0 → g j (𝔰.besselFrame 0) = 0)
    {l : Fin (𝔰.ϱ + 2)} (hl : 0 < l.val) : leadingMinor (T.frameGram g) l = 0 := by
  have h_orth (b : Fin (𝔰.ϱ + 1)) : T.splitGram (𝔰.besselFrame b) (𝔰.besselFrame 0) = 0 := by
    rw [show 𝔰.besselFrame 0 = .inl ⟨0, hϱ⟩ from besselFrame_castSucc ⟨0, hϱ⟩]
    cases b using Fin.lastCases <;> simp [splitGram]
  have h_col (b : Fin (𝔰.ϱ + 1)) : T.frameGram g b 0 = 0 := by
    rw [Shape.Form.frameGram, submatrix_apply, Matrix.mul_apply,
      Fintype.sum_eq_single (𝔰.besselFrame 0)
      fun j hj ↦ by rw [hg j hj, mul_zero], h_orth, zero_mul]
  exact det_eq_zero_of_column_eq_zero ⟨0, hl⟩ fun a ↦ h_col (Fin.castLE l.is_le a)

/-- A real function `β` of positive type on a group, that is, with `β (a⁻¹ b) = ⟪u a, u b⟫` for
vectors `u a` of an inner product space, is largest at `1`. -/
lemma le_apply_one_of_inner_eq {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : G → ℝ} {u : G → V}
    (h_posType : ∀ a b : G, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) (s : G) : β s ≤ β 1 := by
  have h_norm (a : G) : ‖u a‖ ^ 2 = β 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h_posType, inv_mul_cancel, RCLike.re_to_complex, ofReal_re]
  calc β s = RCLike.re ⟪u 1, u s⟫_ℂ := by simp [h_posType]
    _ ≤ ‖u 1‖ * ‖u s‖ := re_inner_le_norm (u 1) (u s)
    _ ≤ β 1 := by linarith [two_mul_le_add_sq ‖u 1‖ ‖u s‖, h_norm 1, h_norm s]

open scoped Classical in
/-- The sum of `β` over the elements of a subgroup `H` with the property `p`, read in the whole
group. -/
lemma sum_subgroup_filter {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (p : G → Prop)
    (β : G → ℝ) : ∑ s : H with p s.val, β s.val = ∑ s : G with s ∈ H ∧ p s, β s := by
  rw [← filter_filter, sum_filter, sum_filter p, sum_subtype (p := (· ∈ H)) _ (by simp)]

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

namespace Filling

/-! ### Terms of cell rank `0` and scalar cosets -/

/-- An element `s` of `ζ` times the reduction of the Bessel subgroup is not open (`IsOpenElement`):
at every chosen place the leading minor of size `1` of the products of the frame with its image
under `s` vanishes. -/
lemma InScalarCoset.not_isOpenElement {ζ : Ô E} {s : S.ResidueGL} (hs : S.InScalarCoset ζ s) :
    ¬S.IsOpenElement s := by
  rintro ⟨w, hw⟩
  obtain ⟨t, ht, h_eq⟩ : ∃ t ∈ S.reducedImage besselS, ∀ (i : Fin 2) (v : S.chosenPlaces i),
    (s i v).val = New.reduceAt (v : FinPlace E) ζ • (t i v).val := hs
  have hϱ : 0 < 𝔰.ϱ := pos_of_gt S.ten_pow_five_le_varrho
  have h_col (j : 𝔰.BesselIndex) (hj : j ≠ 𝔰.besselFrame 0) :
      (s 0 w).val j (𝔰.besselFrame 0) = 0 := by
    simp [h_eq, apply_besselFrame_zero_of_mem_reducedImage ht, hj]
  exact hw ⟨1, Nat.succ_lt_succ hϱ⟩ (leadingMinor_frameGram_eq_zero _ hϱ h_col one_pos)

lemma inScalarCoset_one {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) : S.InScalarCoset 1 s :=
  ⟨s, hs, by simp⟩

end Filling

end New
