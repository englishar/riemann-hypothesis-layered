module

import Mathlib.Algebra.Order.Star.Real
public import Strip.New.Spanning.RemainingTerms.FrameParts
import Strip.New.Spanning.Unfolding.ReducedPoints

/-!
# The isotropic round of the count of frames, at `n³`

Take near terms of one cell rank `j` and one matrix of products `Z`, whose frames have one part in
`X₀` after moves. This file bounds their number by `b ^ (274 n³ f) · [M δ] ^ n`, where `δ` is the
leading minor of order `j` of `Z`. The first `ϱ` rows `A` of the frames are reduced modulo
`M · Mat(𝒪) · L`, where `L` is the first `j` rows of `Z` padded by zero rows: the reduced rows are
integral and short at every infinite place (`exists_isotropicRows_sub_mul_norm_le`), because the
frame acts boundedly on the kernel of `L`. Two terms with the same reduced rows differ by `M X L`
with `X` integral, and after a colouring of `X` modulo a lattice of index at most `[δ]` an integral
skew-hermitian `σ` with `M σ P = M X L` (`P` the first `ϱ` rows of `Z`) gives a move between them.

## Main results

* `New.Filling.norm_coeff_le_norm_sum_frameVector_of_mem_boxedPoints` (Lemma A): at a boxed point
  the coefficients of a combination of the frame vectors are at most `b ^ (36 n)` times its length.
* `New.Filling.sum_smul_frameVector_eq_complex`: the complex-linear extension of
  `New.Filling.sum_smul_frameVector_eq`.
* `New.Filling.IsNear.norm_rows_mulVec_le` (Lemma B): on the kernel of `L` the first `ϱ` rows of
  the (moved) frame are bounded by `b ^ (97 n)`.
* `New.Filling.exists_sub_mul_norm_le_of_ker` (Lemma C): duality in `ℂⁿ`.
* `New.Filling.IsFrameSet.encard_le_of_framePartX₀_eq'`: the count.
-/

@[expose] public section

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise Finset

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

section LemmaA

/-- The Gram–Schmidt matrix of the frame at any point is unitriangular, so has determinant `1`. -/
lemma det_gramSchmidtMatrix (y : 𝔰.G₁) : (gramSchmidtMatrix y).det = 1 := by
  rw [det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ ↦ ?_
    simp [gramSchmidtMatrix, RealPlace.unitriangularMatrix]
  · intro a b hba
    have hba' : b < a := hba
    simp only [gramSchmidtMatrix, RealPlace.unitriangularMatrix, of_apply]
    rw [dif_neg (not_lt.2 hba'.le), if_neg hba'.ne']

/-- **Lemma A.** Let `y` be boxed and `v` an infinite place. Each coefficient of a complex
combination of the frame vectors `(y v)⁻¹ f_l` is at most `b ^ (36 n)` times the length of the
combination, where `b = S.b` and `n = ϱ + 1`. -/
lemma norm_coeff_le_norm_sum_frameVector_of_mem_boxedPoints [S.IsAdmissible]
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.boxedPoints) (v : InfinitePlace E)
    (x : Fin (𝔰.ϱ + 1) → ℂ) (a : Fin (𝔰.ϱ + 1)) :
    ‖x a‖ ≤ S.b ^ (36 * 𝔰.n) * ‖∑ l, x l • frameVector (y v) l‖ := by
  have hb : 1 ≤ S.b := S.one_le_b
  have hb0 : 0 ≤ S.b := by linarith
  set G : 𝔰.FrameMatrix := gramSchmidtMatrix (y v)
  set w : EuclideanSpace ℂ 𝔰.BesselIndex := ∑ l, x l • frameVector (y v) l
  -- The combination in the orthogonal vectors.
  have h_sum : w = ∑ c, (G *ᵥ x) c • orthoFrame (y v) c := by
    simp only [w, frameVector_eq_sum_orthoFrame (y v), Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm]
  have h_coord (c : Fin (𝔰.ϱ + 1)) : ‖(G *ᵥ x) c‖ ≤ S.b ^ (6 * 𝔰.n + 2) * ‖w‖ := by
    have h_ne : orthoFrame (y v) c ≠ 0 := orthoFrame_ne_zero (y v) c
    have h_pos : 0 < ‖orthoFrame (y v) c‖ := norm_pos_iff.2 h_ne
    have h_inner : inner ℂ (orthoFrame (y v) c) w =
        (G *ᵥ x) c * (‖orthoFrame (y v) c‖ ^ 2 : ℂ) := by
      rw [h_sum, inner_sum, Finset.sum_eq_single c]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      · intro d _ hdc
        rw [inner_smul_right, inner_orthoFrame_eq_zero_of_ne (y v) (Ne.symm hdc), mul_zero]
      · simp
    have h_le : ‖(G *ᵥ x) c‖ * ‖orthoFrame (y v) c‖ ^ 2 ≤ ‖orthoFrame (y v) c‖ * ‖w‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (orthoFrame (y v) c) w
      rw [h_inner, norm_mul] at this
      simpa [norm_pow] using this
    have h_lower : (S.b ^ (6 * 𝔰.n + 2))⁻¹ ≤ ‖orthoFrame (y v) c‖ :=
      (norm_orthoFrame_mem_Icc (y v) c (inCut_of_mem_boxedPoints hy v)).1
    have h_le' : ‖(G *ᵥ x) c‖ * ‖orthoFrame (y v) c‖ ≤ ‖w‖ := by
      have := h_le
      rw [sq, ← mul_assoc] at this
      exact le_of_mul_le_mul_right (by linarith) h_pos
    have hbp : 0 < S.b ^ (6 * 𝔰.n + 2) := by positivity
    calc ‖(G *ᵥ x) c‖ = ‖(G *ᵥ x) c‖ * (S.b ^ (6 * 𝔰.n + 2))⁻¹ * S.b ^ (6 * 𝔰.n + 2) := by
          field_simp
      _ ≤ ‖(G *ᵥ x) c‖ * ‖orthoFrame (y v) c‖ * S.b ^ (6 * 𝔰.n + 2) := by gcongr
      _ ≤ ‖w‖ * S.b ^ (6 * 𝔰.n + 2) := by gcongr
      _ = _ := mul_comm _ _
  have h_entry (i k : Fin (𝔰.ϱ + 1)) : ‖G i k‖ ≤ S.b ^ 26 :=
    isResidueDomain_residueDomain.norm_gramSchmidtMatrix_le hy.1 v i k
  have h_cramer : x a = ∑ i, G.adjugate a i * (G *ᵥ x) i := by
    change x a = (G.adjugate *ᵥ G *ᵥ x) a
    rw [mulVec_mulVec, adjugate_mul, det_gramSchmidtMatrix, one_smul, one_mulVec]
  have h_exponent : 1 + ((2 + 26) * 𝔰.ϱ + (6 * 𝔰.n + 2)) ≤ 36 * 𝔰.n := by
    have : 𝔰.n = 𝔰.ϱ + 1 := rfl
    omega
  calc ‖x a‖ ≤ ∑ i, ‖G.adjugate a i‖ * ‖(G *ᵥ x) i‖ := by
        rw [h_cramer]
        exact norm_sum_le_of_le _ fun i _ ↦ norm_mul_le _ _
    _ ≤ ∑ _ : Fin (𝔰.ϱ + 1), S.b ^ ((2 + 26) * 𝔰.ϱ) * (S.b ^ (6 * 𝔰.n + 2) * ‖w‖) := by
      gcongr with i
      · exact norm_adjugate_le_pow h_entry a i
      · exact h_coord i
    _ ≤ S.b ^ (1 + ((2 + 26) * 𝔰.ϱ + (6 * 𝔰.n + 2))) * ‖w‖ := by
      grw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, S.succ_le_b]
      exact le_of_eq (by ring)
    _ ≤ _ := by grw [pow_le_pow_right₀ hb h_exponent]

end LemmaA

section LemmaB

/-- **Complex-linear extension of `sum_smul_frameVector_eq`.** For complex coefficients `x`, the
combination `∑ (x k / s k) • frameVector ((γ⁻¹ y) v) k`, with `s = S.basisScale v` on the frame, is
`(y v)⁻¹` applied to the vector `i ↦ ((Φ v (γ f)) x) i / s i`. Proved by linear extension from
the basis vectors, which are images of vectors over `E`. -/
lemma sum_smul_frameVector_eq_complex (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁)
    (v : InfinitePlace E) (x : Fin (𝔰.ϱ + 1) → ℂ) :
    ∑ k : Fin (𝔰.ϱ + 1), (x k / S.basisScale v (𝔰.besselFrame k)) •
        frameVector (((S.ratToInf γ)⁻¹ * y) v) k =
      .toLp 2 ((((y v)⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        fun i : 𝔰.BesselIndex ↦
          (((frameImage γ.val.val).map (Φ v)) *ᵥ x) i / S.basisScale v i) := by
  classical
  -- Both sides are `ℂ`-linear in `x`; on the basis vector `Pi.single k 1` they are the images of
  -- the vector `Pi.single k 1` over `E`, where `sum_smul_frameVector_eq` applies.
  have h_basis (k : Fin (𝔰.ϱ + 1)) :
      ∑ l : Fin (𝔰.ϱ + 1), ((Pi.single k (1 : ℂ) : Fin (𝔰.ϱ + 1) → ℂ) l /
          S.basisScale v (𝔰.besselFrame l)) • frameVector (((S.ratToInf γ)⁻¹ * y) v) l =
        .toLp 2 ((((y v)⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
          fun i : 𝔰.BesselIndex ↦
            (((frameImage γ.val.val).map (Φ v)) *ᵥ Pi.single k 1) i /
              S.basisScale v i) := by
    have h := sum_smul_frameVector_eq γ y v (Pi.single k 1)
    have h_single (l : Fin (𝔰.ϱ + 1)) :
        Φ v ((Pi.single k (1 : E) : Fin (𝔰.ϱ + 1) → E) l) =
          (Pi.single k (1 : ℂ) : Fin (𝔰.ϱ + 1) → ℂ) l := by
      by_cases hl : l = k
      · subst hl; simp
      · simp [Pi.single_apply, hl]
    have h_vec : (fun i : 𝔰.BesselIndex ↦ Φ v ((frameImage γ.val.val *ᵥ Pi.single k 1) i)) =
        ((frameImage γ.val.val).map (Φ v)) *ᵥ Pi.single k 1 := by
      funext i
      simp [mulVec_single]
    simp only [h_single] at h
    rw [h]
    congr 2
    funext i
    rw [← h_vec]
  -- Decompose `x` in the standard basis.
  have hx : x = ∑ k, x k • (Pi.single k (1 : ℂ) : Fin (𝔰.ϱ + 1) → ℂ) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have h_lhs : ∑ l : Fin (𝔰.ϱ + 1), (x l / S.basisScale v (𝔰.besselFrame l)) •
        frameVector (((S.ratToInf γ)⁻¹ * y) v) l =
      ∑ k, x k • ∑ l : Fin (𝔰.ϱ + 1), ((Pi.single k (1 : ℂ) : Fin (𝔰.ϱ + 1) → ℂ) l /
          S.basisScale v (𝔰.besselFrame l)) • frameVector (((S.ratToInf γ)⁻¹ * y) v) l := by
    simp [Finset.smul_sum, smul_smul, Pi.single_apply, div_eq_mul_inv]
  rw [h_lhs]
  simp_rw [h_basis]
  simp only [← WithLp.toLp_smul, ← WithLp.toLp_sum]
  congr 1
  simp_rw [← mulVec_smul]
  rw [← Matrix.mulVec_sum]
  congr 1
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    map_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Pi.single_apply, Finset.sum_ite_eq']
  ring

/-- The frame `f` read at an infinite place is the frame over `ℂ`. -/
lemma map_frameImage_one (v : InfinitePlace E) :
    (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).map (Φ v) = frameImage 1 := by
  ext r l
  simp [Matrix.one_apply, apply_ite (Φ v)]

/-- Let `γ` have cell rank `j`, let `Y` be the first `j` rows of `Z = S.frameProducts γ` completed
by rows of `1`, and let `w k` (for `k ≥ j`) satisfy `f w k = γ' f · adj Y e_k`. For a complex `x`
killed by the first `j` rows of `Z` at `v`, the vector `γ' f x` at `v` is `f W` for
`W = δ⁻¹ ∑_{k ≥ j} x k Φ (w k)`, with `δ = det Y`. -/
private lemma map_frameImage_mulVec_eq {γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E}
    {j : Fin (𝔰.ϱ + 2)} {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (v : InfinitePlace E) {w : Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → E}
    (hw : ∀ k : Fin (𝔰.ϱ + 1), j.val ≤ k.val →
      frameImage 1 *ᵥ w k = frameImage γ' *ᵥ (paddedLeading j Z).adjugate.col k)
    (hδ : (paddedLeading j Z).det ≠ 0) {x : Fin (𝔰.ϱ + 1) → ℂ}
    (hx : ∀ i : Fin (𝔰.ϱ + 1), i.val < j.val → ∑ l, Φ v (Z i l) * x l = 0) :
    (frameImage γ').map (Φ v) *ᵥ x = (frameImage 1).map (Φ v) *ᵥ
      fun l ↦ (Φ v (paddedLeading j Z).det)⁻¹ *
        ∑ k, (if j.val ≤ k.val then x k else 0) * Φ v (w k l) := by
  classical
  set Y := paddedLeading j Z
  set x' : Fin (𝔰.ϱ + 1) → ℂ := fun k ↦ if j.val ≤ k.val then x k else 0
  have hx' (k : Fin (𝔰.ϱ + 1)) : x' k = ∑ i, Φ v (Y k i) * x i := by
    by_cases hk : j.val ≤ k.val
    · simp only [x', hk, if_true, Y, paddedLeading, of_apply, not_lt.2 hk, if_false]
      simp [apply_ite (Φ v), Finset.sum_ite_eq]
    · simp only [x', hk, if_false, Y, paddedLeading, of_apply, not_le.1 hk, if_true]
      exact (hx k (not_le.1 hk)).symm
  have h_rec (m : Fin (𝔰.ϱ + 1)) :
      Φ v Y.det * x m = ∑ k, Φ v (Y.adjugate m k) * x' k := by
    simp_rw [hx', Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have h_adj : ∀ i, ∑ k, Φ v (Y.adjugate m k) * Φ v (Y k i) =
        Φ v ((Y.adjugate * Y) m i) := by
      intro i
      simp [Matrix.mul_apply, map_sum]
    simp_rw [← Finset.sum_mul, h_adj, adjugate_mul]
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite (Φ v)]
  have hδ0 : Φ v Y.det ≠ 0 := (map_ne_zero _).2 hδ
  funext r
  simp only [mulVec, dotProduct, map_apply]
  -- Expand the right side.
  have h_col (k : Fin (𝔰.ϱ + 1)) :
      x' k * ∑ l, Φ v (frameImage 1 r l) * Φ v (w k l) =
        x' k * ∑ m, Φ v (frameImage γ' r m) * Φ v (Y.adjugate m k) := by
    by_cases hk : j.val ≤ k.val
    · congr 1
      have h := congrFun (hw k hk) r
      simp only [mulVec, dotProduct] at h
      have h' := congrArg (Φ v) h
      simpa [map_sum, Y] using h'
    · simp [x', hk]
  calc ∑ m, Φ v (frameImage γ' r m) * x m
      = ∑ m, Φ v (frameImage γ' r m) *
          ((Φ v Y.det)⁻¹ * ∑ k, Φ v (Y.adjugate m k) * x' k) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← h_rec]; field_simp
    _ = (Φ v Y.det)⁻¹ * ∑ k, x' k * ∑ m, Φ v (frameImage γ' r m) * Φ v (Y.adjugate m k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = (Φ v Y.det)⁻¹ * ∑ k, x' k * ∑ l, Φ v (frameImage 1 r l) * Φ v (w k l) := by
        simp_rw [h_col]
    _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring

/-- **Lemma B.** Let `γ` be near of cell rank `j`, `u` a unipotent element fixing the frame, and `v`
an infinite place. If the complex `x` is killed by the first `j` rows of the matrix of products at
`v` and has entries of norm at most `B`, the first `ϱ` rows of the frame of `u γ` send it to numbers
of norm at most `b ^ (97 n) B`. -/
lemma IsNear.norm_rows_mulVec_le [S.IsAdmissible] {γ u : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h_near : S.IsNear γ) (h_cell : S.HasCellRank j γ) (hu : u ∈ besselU0)
    (v : InfinitePlace E) {x : Fin (𝔰.ϱ + 1) → ℂ}
    (hx : ∀ i : Fin (𝔰.ϱ + 1), i.val < j.val → ∑ l, Φ v (S.frameProducts γ i l) * x l = 0)
    {B : ℝ} (hB : ∀ k, ‖x k‖ ≤ B) (a : Fin 𝔰.ϱ) :
    ‖∑ l, Φ v (frameImage (u * γ).val.val (.inl a) l) * x l‖ ≤ S.b ^ (97 * 𝔰.n) * B := by
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  set Y := paddedLeading j (S.frameProducts γ)
  have h_w (k : Fin (𝔰.ϱ + 1)) : ∃ w : Fin (𝔰.ϱ + 1) → E, j.val ≤ k.val →
      frameImage 1 *ᵥ w = frameImage γ.val.val *ᵥ Y.adjugate.col k := by
    by_cases hk : j.val ≤ k.val
    · obtain ⟨w, hw⟩ := h_cell.exists_frameImage_one_mulVec_eq hk
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose w hw using h_w
  have h_fix : frameImage (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) = frameImage 1 := by
    simpa using frameImage_mul_of_mem_besselU0 (γ := 1) hu
  have hw' (k : Fin (𝔰.ϱ + 1)) (hk : j.val ≤ k.val) :
      frameImage 1 *ᵥ w k = frameImage (u * γ).val.val *ᵥ Y.adjugate.col k := by
    rw [hw k hk, frameImage_mul, ← mulVec_mulVec, ← hw k hk, ← frameImage_mulVec, h_fix]
  set W : Fin (𝔰.ϱ + 1) → ℂ := fun l ↦ (Φ v Y.det)⁻¹ *
    ∑ k, (if j.val ≤ k.val then x k else 0) * Φ v (w k l)
  have hδ : Y.det ≠ 0 := by rw [det_paddedLeading]; exact h_cell.leadingMinor_ne_zero
  have h_moved := map_frameImage_mulVec_eq (γ' := (u * γ).val.val) v hw' hδ hx
  have h_orig := map_frameImage_mulVec_eq (γ' := γ.val.val) v hw hδ hx
  rw [map_frameImage_one] at h_moved h_orig
  -- The row `a` of the moved frame applied to `x` is `W a`.
  have h_row : ∑ l, Φ v (frameImage (u * γ).val.val (.inl a) l) * x l = W a.castSucc := by
    have h := congrFun h_moved (.inl a)
    simp only [mulVec, dotProduct, map_apply] at h
    rw [h, ← dotProduct, ← mulVec, frameImage_one_mulVec]
    simp [Fin.init, W, Y]
  rw [h_row]
  -- Bound `W` at the boxed point `y`, comparing with `x` at the boxed point `γ⁻¹ y`.
  obtain ⟨y, hy, hγy⟩ := h_near
  let s (i : Fin (𝔰.ϱ + 1)) : ℂ := S.basisScale v (𝔰.besselFrame i)
  have h_same : ∑ i, (W i / s i) • frameVector (y v) i =
      ∑ i, (x i / s i) • frameVector (((S.ratToInf γ)⁻¹ * y) v) i := by
    have h1 := sum_smul_frameVector_eq_complex (1 : S.G E) y v W
    have h2 := sum_smul_frameVector_eq_complex γ y v x
    simp only [map_one, inv_one, one_mul, OneMemClass.coe_one, Units.val_one,
      map_frameImage_one] at h1
    rw [h1, h2, h_orig]
  have hz_box : ((S.ratToInf γ)⁻¹ * y) v ∈ frameBox S.frameBoxRadius :=
    mem_frameBox_of_mem_boxedPoints hγy v
  have h_coeff : ‖W a.castSucc‖ / ‖s a.castSucc‖ ≤ S.b ^ (36 * 𝔰.n) *
      (B * S.b ^ (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n)) / ‖s a.castSucc‖ :=
    calc _ ≤ S.b ^ (36 * 𝔰.n) * ‖∑ i, (W i / s i) • frameVector (y v) i‖ := by
          rw [← norm_div]
          exact norm_coeff_le_norm_sum_frameVector_of_mem_boxedPoints hy v
            (fun i ↦ W i / s i) _
      _ ≤ _ := by
        grw [h_same, norm_sum_div_basisScale_smul_frameVector_le hz_box v hB a.castSucc,
          ← mul_div_assoc]
  rw [div_le_div_iff_of_pos_right (norm_pos_iff.2 (S.basisScale_ne_zero v _))] at h_coeff
  have h_exponent : 36 * 𝔰.n + (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n) ≤ 97 * 𝔰.n := by
    have : 𝔰.n = 𝔰.ϱ + 1 := rfl
    omega
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  calc ‖W a.castSucc‖ ≤ S.b ^ (36 * 𝔰.n) * (B * S.b ^ (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n)) := h_coeff
    _ = S.b ^ (36 * 𝔰.n + (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n)) * B := by ring
    _ ≤ _ := by grw [pow_le_pow_right₀ hb h_exponent]

end LemmaB

section LemmaC

/-- **Lemma C (duality).** Let `Q` be a complex matrix and `a` a complex row vector with
`|a · x| ≤ ρ ‖x‖₂` on the kernel of `Q`. Then `a` is within `ρ` of a combination `c Q` of the rows
of `Q`, entrywise. -/
lemma exists_sub_vecMul_norm_le_of_ker {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (Q : Matrix m n ℂ) (a : n → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ x : n → ℂ, Q *ᵥ x = 0 →
      ‖∑ l, a l * x l‖ ≤ ρ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖) :
    ∃ c : m → ℂ, ∀ l, ‖a l - (c ᵥ* Q) l‖ ≤ ρ := by
  let T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ m := Matrix.toEuclideanLin Q
  have hT (x : EuclideanSpace ℂ n) : (T x).ofLp = Q *ᵥ x.ofLp := by
    simp [T, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  let K : Submodule ℂ (EuclideanSpace ℂ n) := LinearMap.ker T
  let R : Submodule ℂ (EuclideanSpace ℂ n) := LinearMap.range (LinearMap.adjoint T)
  have hRK : Rᗮ ≤ K := by
    intro x hx
    have h0 : inner ℂ (LinearMap.adjoint T (T x)) x = 0 :=
      (Submodule.mem_orthogonal' R x).1 hx _ ⟨T x, rfl⟩ |> fun h ↦ by
        rw [inner_eq_zero_symm]; exact h
    rw [LinearMap.adjoint_inner_left, inner_self_eq_zero] at h0
    exact h0
  have hKR : Kᗮ ≤ R := by
    have := Submodule.orthogonal_le hRK
    rwa [Submodule.orthogonal_orthogonal] at this
  let wv : EuclideanSpace ℂ n := WithLp.toLp 2 (star a)
  let u : EuclideanSpace ℂ n := K.starProjection wv
  have hu : u ∈ K := K.starProjection_apply_mem wv
  have hr : wv - u ∈ R := hKR (K.sub_starProjection_mem_orthogonal wv)
  obtain ⟨c', hc'⟩ := hr
  have hQu : Q *ᵥ u.ofLp = 0 := by
    have : T u = 0 := hu
    rw [← hT, this]; rfl
  have h_inner : inner ℂ wv u = ∑ l, a l * u.ofLp l := by
    simp [wv, PiLp.inner_apply, mul_comm]
  have h_uu : inner ℂ u u = inner ℂ wv u := by
    have := K.starProjection_inner_eq_zero wv u hu
    rw [inner_sub_left, sub_eq_zero] at this
    exact this.symm
  have hu_norm : ‖u‖ ≤ ρ := by
    have h1 : ‖u‖ ^ 2 ≤ ρ * ‖u‖ := by
      have := h u.ofLp hQu
      rw [← h_inner, ← h_uu, inner_self_eq_norm_sq_to_K] at this
      simpa [norm_pow] using this
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0]; exact hρ
    · nlinarith
  refine ⟨star c'.ofLp, fun l ↦ ?_⟩
  have h_adj : (LinearMap.adjoint T c').ofLp l = ∑ i, star (Q i l) * c'.ofLp i := by
    have hTA : LinearMap.adjoint T = Matrix.toEuclideanLin Qᴴ :=
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Q).symm
    rw [hTA]
    simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, mulVec, dotProduct]
  have h_al : a l = star ((LinearMap.adjoint T c').ofLp l) + star (u.ofLp l) := by
    have := congrArg (fun z : EuclideanSpace ℂ n ↦ z.ofLp l) hc'
    simp only [WithLp.ofLp_sub] at this
    rw [this]
    simp [wv]
  have h_vec : (star c'.ofLp ᵥ* Q) l = star ((LinearMap.adjoint T c').ofLp l) := by
    rw [h_adj]
    simp [vecMul, dotProduct, star_sum, mul_comm]
  rw [h_vec, h_al, add_sub_cancel_left, norm_star]
  exact (PiLp.norm_apply_le u l).trans hu_norm

end LemmaC

section LemmaD

/-- The first `j` rows of `Z`, padded by rows of `0`. -/
def leadingRows {R : Type*} [Zero R] (j : Fin (𝔰.ϱ + 2))
    (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  of fun i l ↦ if i.val < j.val then Z i l else 0

/-- **Lemma D (reduced representative).** Let `Δ` be a rational `ϱ × n` matrix which, at every
infinite place, is bounded by `b ^ (98 n)` on the kernel of the first `j` rows of `Z`, and let the
entries of `Z` be at most `b ^ (134 n)` at every infinite place. Then `Δ - M X L`, with `L` the first
`j` rows of `Z`, has all entries at most `b ^ (136 n)` at every infinite place, for some matrix `X`
of algebraic integers. -/
lemma exists_sub_smul_mul_leadingRows_norm_le [S.IsAdmissible] {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ v i l, ‖Φ v (Z i l)‖ ≤ S.b ^ (134 * 𝔰.n))
    {Δ : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (hΔ : ∀ (v : InfinitePlace E) (a : Fin 𝔰.ϱ) (x : Fin (𝔰.ϱ + 1) → ℂ),
      (∀ i : Fin (𝔰.ϱ + 1), i.val < j.val → ∑ l, Φ v (Z i l) * x l = 0) →
      ‖∑ l, Φ v (Δ a l) * x l‖ ≤
        S.b ^ (98 * 𝔰.n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (𝔰.ϱ + 1)))‖) :
    ∃ X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E, (∀ a i, IsIntegral ℤ (X a i)) ∧
      ∀ (v : InfinitePlace E) (a : Fin 𝔰.ϱ) (l : Fin (𝔰.ϱ + 1)),
        ‖Φ v ((Δ - (S.M : E) • (X * leadingRows j Z)) a l)‖ ≤ S.b ^ (136 * 𝔰.n) := by
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  have hb0 : 0 ≤ S.b := by linarith
  -- At each place, the duality lemma gives an approximation `c v a` by the rows of `L`.
  have h_dual (v : InfinitePlace E) (a : Fin 𝔰.ϱ) : ∃ c : Fin (𝔰.ϱ + 1) → ℂ, ∀ l,
      ‖Φ v (Δ a l) - (c ᵥ* (leadingRows j Z).map (Φ v)) l‖ ≤ S.b ^ (98 * 𝔰.n) := by
    refine exists_sub_vecMul_norm_le_of_ker _ (fun l ↦ Φ v (Δ a l)) (by positivity) fun x hx ↦ ?_
    refine hΔ v a x fun i hi ↦ ?_
    have := congrFun hx i
    simpa [mulVec, dotProduct, leadingRows, hi] using this
  choose c hc using h_dual
  -- Round each `c v a i` to the images of a multiple of `M`, simultaneously at all places.
  have h_round (a : Fin 𝔰.ϱ) (i : Fin (𝔰.ϱ + 1)) : ∃ x : 𝓞 E, ∀ v : InfinitePlace E,
      ‖Φ v ((S.M : E) * (x : E)) - c v a i‖ ≤ S.b ^ 26 := by
    obtain ⟨l, hl⟩ := exists_levelMultiples_add_norm_le (S := S) fun v ↦ -c v a i
    obtain ⟨x, hx⟩ := mem_levelMultiples.1 l.property
    refine ⟨x, fun v ↦ ?_⟩
    have := hl v
    rw [← hx] at this
    simpa [sub_eq_add_neg] using this
  choose X hX using h_round
  refine ⟨Matrix.of fun a i ↦ (X a i : E), fun a i ↦ (X a i).isIntegral_coe, fun v a l ↦ ?_⟩
  have hL (i : Fin (𝔰.ϱ + 1)) : ‖Φ v (leadingRows j Z i l)‖ ≤ S.b ^ (134 * 𝔰.n) := by
    simp only [leadingRows, of_apply]
    split_ifs
    · exact hZ v i l
    · simpa using pow_nonneg hb0 _
  have h_split : Φ v ((Δ - (S.M : E) • ((Matrix.of fun a i ↦ (X a i : E)) * leadingRows j Z)) a l) =
      (Φ v (Δ a l) - (c v a ᵥ* (leadingRows j Z).map (Φ v)) l) +
        ∑ i, (c v a i - Φ v ((S.M : E) * (X a i : E))) * Φ v (leadingRows j Z i l) := by
    have : (Δ - (S.M : E) • ((Matrix.of fun a i ↦ (X a i : E)) * leadingRows j Z)) a l =
        Δ a l - (S.M : E) * ∑ i, (X a i : E) * leadingRows j Z i l := by
      simp [Matrix.mul_apply]
    rw [this]
    simp only [map_sub, map_mul, map_sum, vecMul, dotProduct, map_apply, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  rw [h_split]
  have h_sum : ‖∑ i, (c v a i - Φ v ((S.M : E) * (X a i : E))) * Φ v (leadingRows j Z i l)‖ ≤
      (𝔰.ϱ + 1 : ℕ) * (S.b ^ 26 * S.b ^ (134 * 𝔰.n)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ S.b ^ 26 * S.b ^ (134 * 𝔰.n)) fun i _ ↦ ?_).trans (by simp))
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul (hX a i v) (hL i) (norm_nonneg _) (by positivity)
  have h_n : ((𝔰.ϱ + 1 : ℕ) : ℝ) ≤ S.b := S.succ_le_b
  have h_exp1 : 98 * 𝔰.n ≤ 134 * 𝔰.n + 27 := by omega
  have h_exp2 : 134 * 𝔰.n + 28 ≤ 136 * 𝔰.n := by
    have := S.ten_pow_five_le_varrho
    have : 𝔰.n = 𝔰.ϱ + 1 := rfl
    omega
  calc _ ≤ S.b ^ (98 * 𝔰.n) + (𝔰.ϱ + 1 : ℕ) * (S.b ^ 26 * S.b ^ (134 * 𝔰.n)) :=
        (norm_add_le _ _).trans (add_le_add (hc v a l) h_sum)
    _ ≤ S.b ^ (134 * 𝔰.n + 27) + S.b * (S.b ^ 26 * S.b ^ (134 * 𝔰.n)) := by
        gcongr
    _ = 2 * S.b ^ (134 * 𝔰.n + 27) := by ring
    _ ≤ S.b * S.b ^ (134 * 𝔰.n + 27) := by
        have := S.thousand_le_b
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb0 _)
    _ = S.b ^ (134 * 𝔰.n + 28) := by ring
    _ ≤ _ := pow_le_pow_right₀ hb h_exp2

end LemmaD

section Skew

variable {R : Type*} [Field R] [StarRing R] {j : Fin (𝔰.ϱ + 2)}
  {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R}

/-- The diagonal projection onto the first `j` coordinates. -/
def leadingMask (j : Fin (𝔰.ϱ + 2)) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  diagonal fun i ↦ if i.val < j.val then 1 else 0

/-- The diagonal projection onto the first `j` coordinates other than the last one. -/
def leadingMask' (j : Fin (𝔰.ϱ + 2)) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  diagonal fun i ↦ if i.val < j.val ∧ i ≠ Fin.last 𝔰.ϱ then 1 else 0

/-- The inclusion of the first `j` coordinates among the first `ϱ`. -/
def leadingIncl (j : Fin (𝔰.ϱ + 2)) : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) R :=
  (leadingMask (𝔰 := 𝔰) j).submatrix id Fin.castSucc

/-- The matrix `B = δ⁻¹ P adj Y D` with `P` the first `ϱ` rows of `Z`, `Y = paddedLeading j Z`,
`δ = det Y` and `D` the projection onto the first `j` coordinates. -/
def leadingCoeffs (j : Fin (𝔰.ϱ + 2)) (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R) :
    Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) R :=
  ((paddedLeading j Z).det)⁻¹ •
    (isotropicRows Z * (paddedLeading j Z).adjugate * leadingMask (𝔰 := 𝔰) j)

omit [StarRing R] in
lemma leadingMask_mul_leadingMask : leadingMask (𝔰 := 𝔰) (R := R) j * leadingMask j =
    leadingMask j := by
  simp only [leadingMask, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

omit [StarRing R] in
lemma leadingMask'_mul_leadingMask : leadingMask' (𝔰 := 𝔰) (R := R) j * leadingMask j =
    leadingMask' j := by
  simp only [leadingMask, leadingMask', diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp_all

lemma conjTranspose_leadingMask : (leadingMask (𝔰 := 𝔰) (R := R) j)ᴴ = leadingMask j := by
  ext i l
  by_cases h : i.val < j.val <;> simp [leadingMask, diagonal, h, conjTranspose_apply, eq_comm]
  all_goals split_ifs <;> simp_all

omit [StarRing R] in
lemma leadingMask_mul_leadingRows : leadingMask (𝔰 := 𝔰) j * leadingRows j Z = leadingRows j Z := by
  ext i l
  by_cases h : i.val < j.val <;> simp [leadingMask, leadingRows, h]

omit [StarRing R] in
/-- `L adj Y = δ D`. -/
lemma leadingRows_mul_adjugate :
    leadingRows j Z * (paddedLeading j Z).adjugate =
      (paddedLeading j Z).det • leadingMask (𝔰 := 𝔰) j := by
  ext i k
  have h_row : (leadingRows j Z * (paddedLeading j Z).adjugate) i k =
      if i.val < j.val then (paddedLeading j Z * (paddedLeading j Z).adjugate) i k else 0 := by
    by_cases hi : i.val < j.val <;> simp [Matrix.mul_apply, leadingRows, paddedLeading, hi]
  rw [h_row, mul_adjugate]
  by_cases hi : i.val < j.val <;> by_cases hik : i = k <;>
    simp [leadingMask, hi, hik, Matrix.one_apply, diagonal]

omit [StarRing R] in
/-- If the columns `k ≥ j` of `P adj Y` vanish, then `P = B L`. -/
lemma isotropicRows_eq_leadingCoeffs_mul (hδ : (paddedLeading j Z).det ≠ 0)
    (hP0 : ∀ (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val →
      (isotropicRows Z * (paddedLeading j Z).adjugate) a k = 0) :
    isotropicRows Z = leadingCoeffs j Z * leadingRows j Z := by
  set Y := paddedLeading j Z
  have hY : Y = leadingRows j Z + (1 - leadingMask (𝔰 := 𝔰) (R := R) j) := by
    ext i l
    simp only [Y, paddedLeading, leadingRows, leadingMask, of_apply, Matrix.add_apply,
      Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have h_zero : isotropicRows Z * Y.adjugate * (1 - leadingMask (𝔰 := 𝔰) (R := R) j) = 0 := by
    ext a l
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · by_cases hl : l.val < j.val
      · simp [leadingMask, hl]
      · simp [hP0 a l (not_lt.1 hl)]
    · intro m _ hml
      simp [leadingMask, hml]
    · simp
  have h_main : isotropicRows Z * Y.adjugate * leadingRows j Z = Y.det • isotropicRows Z := by
    have : isotropicRows Z * Y.adjugate * (leadingRows j Z + (1 - leadingMask (𝔰 := 𝔰) (R := R) j))
        = Y.det • isotropicRows Z := by
      rw [← hY, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    rwa [Matrix.mul_add, h_zero, add_zero] at this
  rw [leadingCoeffs, Matrix.smul_mul, Matrix.mul_assoc _ (leadingMask j), leadingMask_mul_leadingRows,
    h_main, smul_smul, inv_mul_cancel₀ hδ, one_smul]

omit [StarRing R] in
/-- `ι B = D'`. -/
lemma leadingIncl_mul_leadingCoeffs (hδ : (paddedLeading j Z).det ≠ 0) :
    leadingIncl (𝔰 := 𝔰) j * leadingCoeffs j Z = leadingMask' j := by
  ext i l
  set Y := paddedLeading j Z
  have hB (a : Fin 𝔰.ϱ) (ha : a.castSucc.val < j.val) :
      leadingCoeffs j Z a l = if l = a.castSucc ∧ l.val < j.val then 1 else 0 := by
    have h_row : (isotropicRows Z * Y.adjugate) a l = (Y * Y.adjugate) a.castSucc l := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      have ha' : (a : ℕ) < j := by simpa using ha
      simp [Y, paddedLeading, ha']
    have h_entry : leadingCoeffs j Z a l =
        Y.det⁻¹ * ((isotropicRows Z * Y.adjugate) a l * if l.val < j.val then 1 else 0) := by
      simp [leadingCoeffs, leadingMask, Y]
    rw [h_entry, h_row, mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hl : l = a.castSucc
    · subst hl
      simp only [if_true, ha, and_self, mul_one]
      exact inv_mul_cancel₀ hδ
    · simp only [if_neg (Ne.symm hl), hl, false_and, if_false, mul_zero, zero_mul]
  simp only [leadingIncl, leadingMask', Matrix.mul_apply, submatrix_apply, id, leadingMask,
    diagonal_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Finset.sum_eq_zero fun x _ ↦ by simp [(Fin.castSucc_lt_last x).ne']]
    simp
  | cast b =>
    rw [Finset.sum_eq_single b]
    · by_cases hb : b.castSucc.val < j.val
      · rw [hB b hb]
        by_cases hl : l = b.castSucc
        · subst hl; simp [hb, (Fin.castSucc_lt_last b).ne]
        · simp [hb, hl, Ne.symm hl]
      · have hb' : ¬ (b : ℕ) < j := by simpa using hb
        simp [hb']
    · intro a _ hab
      simp [Fin.castSucc_inj, Ne.symm hab]
    · simp

/-- The skew-hermitian matrix `σ = X ι - ιᴴ Xᴴ - ιᴴ (Bᴴ X) ι`. -/
def skewOfLeading (j : Fin (𝔰.ϱ + 2)) (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R)
    (X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) R) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) R :=
  X * leadingIncl j - (leadingIncl j)ᴴ * Xᴴ -
    (leadingIncl j)ᴴ * ((leadingCoeffs j Z)ᴴ * X) * leadingIncl j

/-- **The skew solution.** Let `δ ≠ 0`, let the columns `k ≥ j` of `P adj Y` vanish, let `X`
vanish outside the first `j` coordinates other than the last, and let `ξ = M X L` satisfy
`ξᴴ P = - Pᴴ ξ`. Then `σ = skewOfLeading j Z X` is skew-hermitian and `σ P = X L`. -/
lemma skewOfLeading_spec (hδ : (paddedLeading j Z).det ≠ 0)
    (hP0 : ∀ (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val →
      (isotropicRows Z * (paddedLeading j Z).adjugate) a k = 0)
    {X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) R} (hX : X * leadingMask' j = X)
    {m : R} (hm : m ≠ 0) (hm_star : star m = m)
    (h_gram : (m • (X * leadingRows j Z))ᴴ * isotropicRows Z =
      -((isotropicRows Z)ᴴ * (m • (X * leadingRows j Z)))) :
    (skewOfLeading j Z X)ᴴ = -skewOfLeading j Z X ∧
      skewOfLeading j Z X * isotropicRows Z = X * leadingRows j Z := by
  set Y := paddedLeading j Z
  set B := leadingCoeffs j Z
  set L := leadingRows j Z
  set D := leadingMask (𝔰 := 𝔰) (R := R) j
  set ι := leadingIncl (𝔰 := 𝔰) (R := R) j
  have hP : isotropicRows Z = B * L := isotropicRows_eq_leadingCoeffs_mul hδ hP0
  have hXD : X * D = X := by
    rw [← hX, Matrix.mul_assoc, leadingMask'_mul_leadingMask]
  have hBD : B * D = B := by
    simp only [B, D, leadingCoeffs, Matrix.smul_mul, Matrix.mul_assoc, leadingMask_mul_leadingMask]
  have hDh : Dᴴ = D := conjTranspose_leadingMask
  set H := Xᴴ * B + Bᴴ * X
  -- `Lᴴ H L = 0` from the Gram relation.
  have hLHL : Lᴴ * H * L = 0 := by
    rw [hP] at h_gram
    simp only [conjTranspose_smul, hm_star, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_neg] at h_gram
    have h2 := smul_right_injective _ hm h_gram
    have : Lᴴ * H * L = Lᴴ * Xᴴ * (B * L) + (Lᴴ * Bᴴ) * (X * L) := by
      simp only [H, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, h2]
    simp [Matrix.mul_assoc]
  -- Hence `H = 0`, as `L adj Y = δ D` and `H = D H D`.
  have hH : H = 0 := by
    have hDHD : D * H * D = H := by
      have h1 : D * Xᴴ = Xᴴ := by rw [← hDh, ← conjTranspose_mul, hXD]
      have h2 : D * Bᴴ = Bᴴ := by rw [← hDh, ← conjTranspose_mul, hBD]
      simp only [H, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, h1, h2]
      rw [Matrix.mul_assoc Xᴴ, hBD, Matrix.mul_assoc Bᴴ, hXD]
    have h0 : (L * Y.adjugate)ᴴ * H * (L * Y.adjugate) = 0 := by
      have : (L * Y.adjugate)ᴴ * H * (L * Y.adjugate) = Y.adjugateᴴ * (Lᴴ * H * L) * Y.adjugate := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [this, hLHL]
      simp
    rw [leadingRows_mul_adjugate, conjTranspose_smul, hDh, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hDHD, smul_smul] at h0
    have hδδ : Y.det * star Y.det ≠ 0 := mul_ne_zero hδ (star_ne_zero.2 hδ)
    exact (smul_eq_zero.1 h0).resolve_left hδδ
  have hιB : ι * B = leadingMask' j := leadingIncl_mul_leadingCoeffs hδ
  have hσB : skewOfLeading j Z X * B = X := by
    have : skewOfLeading j Z X * B = X * (ι * B) - ιᴴ * H - ιᴴ * (Bᴴ * X) * (ι * B - 1) := by
      simp only [skewOfLeading, H, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.mul_assoc, Matrix.mul_one]
      abel
    rw [this, hιB, hX, hH, Matrix.mul_zero, sub_zero, Matrix.mul_assoc _ (Bᴴ * X), Matrix.mul_sub,
      Matrix.mul_one]
    have : Bᴴ * X * leadingMask' j = Bᴴ * X := by rw [Matrix.mul_assoc, hX]
    rw [this, sub_self, Matrix.mul_zero, sub_zero]
  refine ⟨?_, by rw [hP, ← Matrix.mul_assoc, hσB]⟩
  have hXB : Xᴴ * leadingCoeffs j Z = -((leadingCoeffs j Z)ᴴ * X) := eq_neg_of_add_eq_zero_left hH
  have hXB' : (leadingIncl (𝔰 := 𝔰) (R := R) j)ᴴ * Xᴴ * leadingCoeffs j Z *
      leadingIncl (𝔰 := 𝔰) (R := R) j =
      -((leadingIncl (𝔰 := 𝔰) (R := R) j)ᴴ * (leadingCoeffs j Z)ᴴ * X *
        leadingIncl (𝔰 := 𝔰) (R := R) j) := by
    rw [Matrix.mul_assoc _ Xᴴ, hXB]
    simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  simp only [skewOfLeading, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  rw [hXB']
  abel

end Skew

section Index

/-- Let `f` map the lattice `K'` into `W`. The index of the preimage of `L` in `K'` is at most the
index of `L` in `W`. -/
lemma submoduleIndex_comap_le {A : Type*} [CommRing A] {R' : Subring A} {σ τ : Type*}
    (L W : Submodule R' (τ → A)) (K' : Submodule R' (σ → A)) (f : (σ → A) →ₗ[R'] (τ → A))
    (hf : K'.map f ≤ W) (hL : submoduleIndex L W ≠ 0) :
    submoduleIndex (L.comap f) K' ≠ 0 ∧ submoduleIndex (L.comap f) K' ≤ submoduleIndex L W := by
  have h1 : (L.comap f).toAddSubgroup = L.toAddSubgroup.comap f.toAddMonoidHom := rfl
  have h2 : K'.toAddSubgroup.map f.toAddMonoidHom = (K'.map f).toAddSubgroup :=
    (Submodule.map_toAddSubgroup f K').symm
  have hf' : (K'.map f).toAddSubgroup ≤ W.toAddSubgroup := hf
  rw [submoduleIndex, h1, AddSubgroup.relIndex_comap, h2]
  exact ⟨fun h ↦ hL (AddSubgroup.relIndex_eq_zero_of_le_right hf' h),
    AddSubgroup.relIndex_le_of_le_right hf' hL⟩

variable [HasEnoughRootsOfUnity E 5040] {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}

/-- **The index lemma.** Let `Z` be integral with nonzero leading minor `δ` of order `j`. The vectors
`x` with `Bᴴ x` integral (`B = leadingCoeffs j Z`) have index at most `[δ]` among the integral
vectors: they contain the preimage of the column lattice of `Yᴴ` under `Pᴴ`, whose index is at most
`[det Yᴴ] = [δ]`. -/
lemma submoduleIndex_preimageLattice_leadingCoeffs_le (hZ : ∀ a b, IsIntegral ℤ (Z a b))
    (hδ : leadingMinor Z j ≠ 0) :
    submoduleIndex (preimageLattice (Ô E) (finAdeleMatrix (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ))
        (intVectors (Ô E) (Fin 𝔰.ϱ)) ≠ 0 ∧
      (submoduleIndex (preimageLattice (Ô E) (finAdeleMatrix (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ))
        (intVectors (Ô E) (Fin 𝔰.ϱ)) : ℝ) ≤ genIndex ((leadingMinor Z j : E) : 𝔸f E) := by
  classical
  set Y := paddedLeading j Z
  have hYdet : Y.det = leadingMinor Z j := det_paddedLeading
  have hδY : Y.det ≠ 0 := hYdet ▸ hδ
  set P := isotropicRows Z
  set D := leadingMask (𝔰 := 𝔰) (R := E) j
  set Wm : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := (star Y.det)⁻¹ • (D * Y.adjugateᴴ)
  have hB : (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ = Wm * Pᴴ := by
    simp only [leadingCoeffs, conjTranspose_smul, conjTranspose_mul, star_inv₀, Wm, D,
      conjTranspose_leadingMask, Matrix.smul_mul, Matrix.mul_assoc]
    rfl
  have hWY : Wm * Yᴴ = D := by
    have : Y.adjugateᴴ * Yᴴ = star Y.det • 1 := by
      rw [← conjTranspose_mul, mul_adjugate, conjTranspose_smul, conjTranspose_one]
    rw [Matrix.smul_mul, Matrix.mul_assoc, this, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ (star_ne_zero.2 hδY), one_smul]
  -- The column lattice of `Yᴴ` over the finite adeles.
  have h_unit : IsUnit (finAdeleMatrix Yᴴ).det := by
    have : (finAdeleMatrix Yᴴ).det = ((star Y.det : E) : 𝔸f E) := by
      rw [← det_conjTranspose]
      exact (RingHom.map_det (algebraMap E (𝔸f E)) Yᴴ).symm
    rw [this]
    exact (isUnit_iff_ne_zero.2 (star_ne_zero.2 hδY)).map _
  let G : GL (Fin (𝔰.ϱ + 1)) (𝔸f E) := Matrix.nonsingInvUnit _ h_unit
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have hO : IsStarStable O := isStarStable_comap_Ô
  have hYO : IsIntMatrix O Y := isIntMatrix_paddedLeading hZ
  have hG : G.val = finAdeleMatrix Yᴴ := rfl
  have hG_int : IsIntMatrix (Ô E) G.val := fun a b ↦ hYO.conjTranspose a b
  have hcol : (submoduleIndex (colLattice (Ô E) G.val) (intVectors (Ô E) (Fin (𝔰.ϱ + 1))) : ℝ) =
      genIndex ((leadingMinor Z j : E) : 𝔸f E) := by
    have h_det : (finAdeleMatrix Yᴴ).det = star ((leadingMinor Z j : E) : 𝔸f E) := by
      rw [star_algebraMap_finAdele, ← hYdet, ← det_conjTranspose]
      exact ((algebraMap E (𝔸f E)).map_det Yᴴ).symm
    rw [submoduleIndex_colLattice_intVectors hG_int, hG, h_det, genIndex_star]
  have hcol_ne : submoduleIndex (colLattice (Ô E) G.val) (intVectors (Ô E) (Fin (𝔰.ϱ + 1))) ≠ 0 := by
    have hpos : 0 < genIndex ((leadingMinor Z j : E) : 𝔸f E) :=
      genIndex_pos ((isUnit_iff_ne_zero.2 hδ).map (algebraMap E (𝔸f E))).unit
    intro h0
    rw [h0, Nat.cast_zero] at hcol
    linarith
  have hPO : IsIntMatrix O Pᴴ := fun a b ↦ hO.star_mem (algebraMap_mem_Ô.2 (hZ b.castSucc a))
  let f : (Fin 𝔰.ϱ → 𝔸f E) →ₗ[Ô E] (Fin (𝔰.ϱ + 1) → 𝔸f E) :=
    (finAdeleMatrix Pᴴ).mulVecLin.restrictScalars (Ô E)
  have hf : (intVectors (Ô E) (Fin 𝔰.ϱ)).map f ≤ intVectors (Ô E) (Fin (𝔰.ϱ + 1)) := by
    rintro _ ⟨x, hx, rfl⟩ r
    simp only [f, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec, dotProduct]
    exact Subring.sum_mem _ fun b _ ↦ Subring.mul_mem _ (hPO r b) (hx b)
  obtain ⟨hK₀_ne, hK₀_le⟩ := submoduleIndex_comap_le _ _ _ f hf hcol_ne
  set K₀ := (colLattice (Ô E) G.val).comap f
  have hK₀K : K₀ ≤ preimageLattice (Ô E) (finAdeleMatrix (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ) := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := (Submodule.mem_comap.1 hx)
    simp only [LinearMap.restrictScalars_apply, mulVecLin_apply, f] at hzx
    change ∀ r, ((finAdeleMatrix (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ) *ᵥ x) r ∈ Ô E
    intro r
    rw [hB, finAdeleMatrix_mul, ← mulVec_mulVec, ← hzx, hG, mulVec_mulVec, ← finAdeleMatrix_mul,
      hWY]
    simp only [mulVec, dotProduct, D, leadingMask, finAdeleMatrix, map_apply, diagonal_apply]
    rw [Finset.sum_eq_single r]
    · split_ifs <;> simp [hz r]
    · intro b _ hbr; simp [Ne.symm hbr]
    · simp
  have h_dvd := AddSubgroup.relIndex_dvd_of_le_left (intVectors (Ô E) (Fin 𝔰.ϱ)).toAddSubgroup
    (Submodule.toAddSubgroup_mono hK₀K)
  have h_le := AddSubgroup.relIndex_le_of_le_left (L := (intVectors (Ô E) (Fin 𝔰.ϱ)).toAddSubgroup)
    (Submodule.toAddSubgroup_mono hK₀K) hK₀_ne
  refine ⟨fun h0 ↦ hK₀_ne (Nat.eq_zero_of_zero_dvd (h0 ▸ h_dvd)), ?_⟩
  rw [← hcol]
  exact_mod_cast h_le.trans hK₀_le

end Index

section Shared

/-- The isotropic vectors `e_a` are orthogonal to the whole standard frame. -/
lemma isotropicRows_frameProducts_one : isotropicRows (S.frameProducts 1) = 0 := by
  ext a b
  simp only [frameProducts, Shape.Form.frameGram, splitGram, OneMemClass.coe_one, Units.val_one,
    Matrix.mul_one, submatrix_apply, zero_apply]
  induction b using Fin.lastCases <;> simp [Shape.besselFrame, Floors.hyperbolicGram]

/-- For `γ` of cell rank `j`, the columns `k ≥ j` of `P adj Y` vanish, where `P` is the first `ϱ`
rows of the matrix of products and `Y = paddedLeading j Z`: those columns are products of the
isotropic `e_a` with vectors in the span of the frame (`exists_frameImage_one_mulVec_eq`). -/
lemma HasCellRank.isotropicRows_mul_adjugate_eq_zero {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h : S.HasCellRank j γ) (a : Fin 𝔰.ϱ) {k : Fin (𝔰.ϱ + 1)} (hk : j.val ≤ k.val) :
    (isotropicRows (S.frameProducts γ) * (paddedLeading j (S.frameProducts γ)).adjugate) a k = 0 := by
  obtain ⟨w, hw⟩ := h.exists_frameImage_one_mulVec_eq hk
  have h1 := inclMatrix_conjTranspose_mul_frameImage (S := S) γ
  have h0 := inclMatrix_conjTranspose_mul_frameImage (S := S) 1
  rw [isotropicRows_frameProducts_one] at h0
  change (isotropicRows (S.frameProducts γ) *ᵥ
    (paddedLeading j (S.frameProducts γ)).adjugate.col k) a = 0
  rw [← h1, ← mulVec_mulVec, ← hw, mulVec_mulVec]
  simp only [OneMemClass.coe_one, Units.val_one] at h0
  rw [h0]
  simp

end Shared

end New.Filling
