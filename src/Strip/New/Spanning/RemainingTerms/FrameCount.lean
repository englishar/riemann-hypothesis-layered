module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
public import Strip.New.Spanning.RemainingTerms.BorderedDeterminant
import Strip.Lib.General.Analysis.GaussianIntegral
import Strip.New.Spanning.Unfolding.ReducedPoints
import Strip.Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Frames of near terms: short shared vectors and moves between frames

This file proves lemmas for counting the frames `γ f` of the remaining terms `p = (c', γ)` modulo
moves. Here `f = (e₁, …, e_ϱ, z)` is the standard frame, `New.frameImage γ` is the frame `γ f`, and
`Z = S.frameProducts γ` is the matrix of products of `f` with `γ f`. At boxed points the frames are
uniformly independent, so the vectors shared by the two frames of a near term are short.

## Main definitions and results

* `New.Filling.IsNearTermAt.eq_of_frameImage_eq`: near terms moved by elements of
  `New.Filling.classUnipotent₀` are determined by their frames.
* `New.Filling.HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le`,
  `New.Filling.col_eq_zero_of_norm_lt_one`: certain vectors have a short `X₀`-part, and a short
  vector of the lattice of `c` in `X₀` is zero.
* `New.Filling.exists_frameImage_mul_eq_add_fromRows`: how a frame moves under an element of the
  unitary group, in block form.

Notions from other files:
* `New.Filling.paddedLeading`: the first j rows of Z, completed by rows of the identity matrix.
* `New.Filling.HasCellRank`: γ has cell rank j, that is, the flags of the two frames share vectors
  from the index j on (`NormOnePairOccursFrom`), the leading minor D_j of Z(γ) is nonzero, and the
  discriminant `termDisc` of γ is nonzero exactly when j = ϱ + 1.
* `New.Filling.classUnipotent₀`: the rational unipotent elements of level M for the class c that fix
  every vector of the frame.
* `New.Filling.IsNear`: γ is near if y and γ⁻¹y are both boxed points for some archimedean y.

## Relation to the literature

See `Strip.New.Spanning.RemainingTerms.Sum` for related work.
-/

@[expose] public section

/-!
## Short vectors of terms with a cell rank, and near terms with equal frames

Throughout, "`γ` has cell rank `j`" means `S.HasCellRank j γ` (this is not the level `M = S.M`). In
this section only `IsNearTermAt.eq_of_frameImage_eq` assumes `S.IsAdmissible`, and no lemma assumes
a primitive 5040th root of unity in `E`.
-/

section MiddleRelation

open Matrix Finset Pointwise Fin

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {c : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

/-- Let `γ` have cell rank `j` (`HasCellRank`), let `Z = S.frameProducts γ` be the matrix of
products of the frame `f` with `γ f`, and let `k` be the last index or `j ≤ k`. The combination `y`
of the frame `γ f` with the coefficients of column `k` of `(paddedLeading j Z)⁻¹` has (a) no
coordinates along the isotropic vectors `e*_a` dual to the `e_a` and (b) an `X₀`-part of squared
length at most `1/5` under the embedding `Φ v` of every infinite place `v`. -/
lemma HasCellRank.mulVec_eStar_eq_zero_and_sum_indexX₀_le (h : S.HasCellRank j γ)
    (k : Fin (𝔰.ϱ + 1)) (hk : k.val < j → k = 𝔰.top) :
    let y : 𝔰.BesselIndex → E := frameImage γ *ᵥ col (paddedLeading j (S.frameProducts γ))⁻¹ k
    -- (a)
    (∀ a : Fin 𝔰.ϱ, y (eStar a) = 0) ∧
    -- (b)
    ∀ v : NumberField.InfinitePlace E, 5 * ∑ i : 𝔰.κ, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 ≤ 1 := by
  intro y
  obtain hjk | hkj := le_or_gt j.val k.val
  · -- For `j ≤ k` the vector is in the span of the standard frame, where these coordinates vanish.
    obtain ⟨w, hw⟩ := h.exists_shared_frame_vector hjk
    simp [y, ← hw, frameImage_one_mulVec]
  · -- Otherwise `k` is the last index and `paddedLeading j Z = Z`, so `Z` maps the column to the
    -- last basis vector. Then `N` times the sum is `1` minus a square, and `5 ≤ N`.
    obtain rfl : k = 𝔰.top := hk hkj
    let x : Fin (𝔰.ϱ + 1) → E := col (paddedLeading j (S.frameProducts γ))⁻¹ 𝔰.top
    have h_padded : paddedLeading j (S.frameProducts γ) = S.frameProducts γ := by
      ext a l
      simp [paddedLeading, a.is_le.trans_lt hkj]
    have hZ : S.frameProducts γ *ᵥ x = Pi.single 𝔰.top 1 := by
      nth_rw 1 [← h_padded]
      simp only [x]
      rw [← mulVec_single_one, mulVec_mulVec, h.paddedLeading_mul_inv, one_mulVec]
    refine ⟨frameImage_mulVec_eStar_eq_zero hZ, fun v ↦ ?_⟩
    calc 5 * ∑ i, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 ≤ S.N * ∑ i, ‖Φ v (y (𝔰.indexX₀ i))‖ ^ 2 := by
          grw [S.five_le_N]
      _ = ‖Φ v 1‖ ^ 2 - (S.N * ‖Φ v (x 𝔰.top)‖) ^ 2 :=
          mul_sum_norm_sq_frameImage_mulVec_eq hZ v
      _ ≤ 1 := by simp [mul_nonneg]

/-- Let `l` be a matrix over `E` whose columns are vectors of `X₀` in the lattice of the class `c`
(their lattice coordinates `S.classCoordX₀ c * l` are integral). If column `i` has squared length
below `1` at every infinite place, it is zero. -/
lemma col_eq_zero_of_norm_lt_one {n : Type} {l : Matrix 𝔰.κ n E}
    (hl_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l)) {i : n}
    (h_short : ∀ v : NumberField.InfinitePlace E, ∑ a : 𝔰.κ, ‖Φ v (l a i)‖ ^ 2 < 1) :
    l.col i = 0 := by
  -- The hermitian norm of column `i` is an algebraic integer whose conjugates all have absolute
  -- value below `1`, so it is `0`; and the form is definite on `X₀`.
  let w : 𝔰.κ ⊕ Unit → E := l.col i ⊕ᵥ 0
  have h_form : star w ⬝ᵥ S.ratMiddle E *ᵥ w = (lᴴ * l) i i := by
    simp [w, dotProduct, mulVec, middleGram, Matrix.one_apply, Matrix.mul_apply]
  have h_int : IsIntegral ℤ ((lᴴ * l) i i) := by
    simpa [← algebraMap_mem_Ô, Matrix.mul_apply] using
      isIntMatrix_conjTranspose_mul_of_classCoordX₀ hl_int hl_int i i
  have h_small (v : NumberField.InfinitePlace E) : ‖Φ v ((lᴴ * l) i i)‖ < 1 :=
    calc _ = ‖∑ k, star (Φ v (l k i)) * Φ v (l k i)‖ := by simp [Matrix.mul_apply]
      _ ≤ ∑ k, ‖star (Φ v (l k i)) * Φ v (l k i)‖ := norm_sum_le _ _
      _ < 1 := by simpa [← sq] using h_short v
  have hw : w = 0 :=
    S.eq_zero_of_ratMiddle_form_eq_zero w rfl
      (h_form.trans (eq_zero_of_forall_norm_lt_one h_int h_small))
  exact funext fun a ↦ congrFun hw (.inl a)

/-- Let `S` satisfy the standing hypotheses `S.IsAdmissible` on the level and the sizes. Let `u` and
`u'` be in `U⁰_c = S.classUnipotent₀ c`, the rational unipotent elements of level `S.M` for the
class `c` that fix the standard frame. Let `p = (c', γ)` and `p' = (c'', γ')` be near terms for `c`
at the same position `t` (`IsNearTermAt`). If `u γ` and `u' γ'` have the same frame image
(`frameImage`), then `p = p'`. -/
lemma IsNearTermAt.eq_of_frameImage_eq [S.IsAdmissible]
    {t : S.reducedImage besselS} {p p' : S.Classes × S.G E}
    {u u' : S.G E} (hu : u ∈ S.classUnipotent₀ c) (hu' : u' ∈ S.classUnipotent₀ c)
    (hp : S.IsNearTermAt c t p) (hp' : S.IsNearTermAt c t p')
    (h_frame : frameImage (u * p.2).val.val = frameImage (u' * p'.2).val.val) :
    p = p' := by
  obtain ⟨⟨⟨-, hp_rep⟩, -⟩, s, hs, rfl⟩ := hp
  obtain ⟨⟨⟨-, hp'_rep⟩, -⟩, s', hs', h_label⟩ := hp'
  have h_one {w : S.G E} (hw : w ∈ S.classUnipotent₀ c) : w ∈ S.termsOver c 1 c := hw.1.2
  have h_over : u * p.2 ∈ S.termsOver c s p.1 := by simpa using termsOver.mul (h_one hu) hs
  have h_over' : u' * p'.2 ∈ S.termsOver c s' p'.1 := by simpa using termsOver.mul (h_one hu') hs'
  -- Equal frames put `s` and `s'` in one coset; their labels are equal too, so `s' = s`.
  obtain rfl : s' = s := by
    have h_coset : s'⁻¹ * s ∈ S.reducedImage besselS :=
      termsOver.inv_mul_mem_reducedImage h_over' h_over h_frame.symm
    exact Subgroup.groupEquivQuotientProdSubgroup.injective
      (Prod.ext (QuotientGroup.eq.2 h_coset) h_label)
  -- So the classes agree, and the two terms lie in one double coset, which both represent.
  obtain ⟨h_class, h_mem⟩ : p.1 = p'.1 ∧ (u * p.2)⁻¹ * (u' * p'.2) ∈ S.classUnipotent₀ p.1 :=
    termsOver.eq_and_mem_classUnipotent₀ h_over h_over' h_frame
  have h_coset : DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ p.1) p.2 =
      DoubleCoset.mk (S.classUnipotent₀ c) (S.classUnipotent₀ p.1) p'.2 :=
    (DoubleCoset.eq ..).2
      ⟨u'⁻¹ * u, mul_mem (inv_mem hu') hu, (u * p.2)⁻¹ * (u' * p'.2), h_mem, by group⟩
  exact Prod.ext h_class (by rw [← hp_rep, h_coset, h_class, hp'_rep])

end New.Filling

end MiddleRelation

/-!
## Uniform independence of frames at boxed points

At a boxed point `y` the coefficients of a combination of the vectors `y⁻¹ f_l` are bounded by a
power of `b` times its length.
-/

namespace New.Filling

open NumberField Matrix Finset Norms.L2Operator

/-- If the entries of `A` have norm at most `B`, those of its adjugate have norm at most
`(n ^ 2 * B) ^ n`, as they are minors of order `n` up to sign. -/
lemma norm_adjugate_le {n : ℕ} {B : ℝ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : ∀ i j : Fin (n + 1), ‖A i j‖ ≤ B) (i j : Fin (n + 1)) :
    ‖A.adjugate i j‖ ≤ (n ^ 2 * B) ^ n := by
  have h_minor : ‖A.submatrix j.succAbove i.succAbove‖ ≤ n ^ 2 * B := by
    simpa only [Fintype.card_fin, sq] using
      l2_opNorm_le_of_apply (A := A.submatrix j.succAbove i.succAbove) fun _ _ ↦ hA _ _
  calc ‖A.adjugate i j‖ = ‖(A.submatrix j.succAbove i.succAbove).det‖ := by
        simp [adjugate_fin_succ_eq_det_submatrix]
    _ ≤ ‖A.submatrix j.succAbove i.succAbove‖ ^ n := by
      simpa only [Fintype.card_fin] using
        norm_det_le_norm_pow (x := A.submatrix j.succAbove i.succAbove)
    _ ≤ (n ^ 2 * B) ^ n := by gcongr

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- If the entries of a complex matrix of order `ϱ + 1` have norm at most `b ^ e`, where `b = S.b`
is the size parameter of the data `S`, those of its adjugate have norm at most `b ^ ((2 + e) ϱ)`. -/
lemma norm_adjugate_le_pow {e : ℕ} {A : 𝔰.FrameMatrix}
    (hA : ∀ i j : Fin (𝔰.ϱ + 1), ‖A i j‖ ≤ S.b ^ e) (i j : Fin (𝔰.ϱ + 1)) :
    ‖A.adjugate i j‖ ≤ S.b ^ ((2 + e) * 𝔰.ϱ) := by
  have hb : 0 ≤ S.b := by linarith [S.one_le_b]
  have hϱ : (𝔰.ϱ : ℝ) ≤ S.b := (Nat.cast_le.2 𝔰.ϱ.le_succ).trans S.succ_le_b
  calc ‖A.adjugate i j‖ ≤ (𝔰.ϱ ^ 2 * S.b ^ e) ^ 𝔰.ϱ := norm_adjugate_le hA i j
    _ ≤ (S.b ^ 2 * S.b ^ e) ^ 𝔰.ϱ := by gcongr
    _ = S.b ^ ((2 + e) * 𝔰.ϱ) := by ring

/-- At the infinite place `v`, for `y` giving a point of `𝔰.G₁` at each infinite place and a column
`x` over `E`: take `frameImage γ *ᵥ x`, embed each coordinate `i` by `Φ v`, divide it by
`S.basisScale v i`, and apply `(y v)⁻¹`. The result is the sum over `k` of
`Φ v (x k) / S.basisScale v (𝔰.besselFrame k)` times `frameVector (((S.ratToInf γ)⁻¹ * y) v) k`. -/
lemma sum_smul_frameVector_eq (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) (v : InfinitePlace E)
    (x : Fin (𝔰.ϱ + 1) → E) :
    ∑ k : Fin (𝔰.ϱ + 1), (Φ v (x k) / S.basisScale v (𝔰.besselFrame k)) •
        frameVector (((S.ratToInf γ)⁻¹ * y) v) k =
      .toLp 2 ((((y v)⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        fun i : 𝔰.BesselIndex ↦ Φ v ((frameImage γ *ᵥ x) i) / S.basisScale v i) := by
  rw [← frameImage_ratToInf_mulVec_div γ v x, mulVec_mulVec]
  ext i
  simp [frameVector, mulVec, dotProduct, Matrix.mul_apply, mul_comm, -Fintype.sum_sum_type]

/-- Let `S` satisfy the standing hypotheses `S.IsAdmissible`, which give `1 ≤ |κ_v| ≤ b ^ 23` for
`κ_v = S.realM v` and `b = S.b`. At the infinite place `v` of the CM field `E`, the scale factors
`S.basisScale v` of the normalised basis at two vectors of the frame differ in norm by a factor at
most `b ^ (23 ϱ)`. -/
lemma norm_basisScale_besselFrame_le [S.IsAdmissible] (v : InfinitePlace E) (a k : Fin (𝔰.ϱ + 1)) :
    ‖S.basisScale v (𝔰.besselFrame a)‖ ≤
      S.b ^ (23 * 𝔰.ϱ) * ‖S.basisScale v (𝔰.besselFrame k)‖ := by
  have hκ : 1 ≤ |S.realM v| := one_le_abs_realM v
  have h_pow : |S.realM v| ^ (𝔰.ϱ - a) ≤ S.b ^ (23 * 𝔰.ϱ) * |S.realM v| ^ (𝔰.ϱ - k) :=
    calc |S.realM v| ^ (𝔰.ϱ - a) ≤ |S.realM v| ^ 𝔰.ϱ := pow_le_pow_right₀ hκ (𝔰.ϱ.sub_le a)
      _ ≤ S.b ^ (23 * 𝔰.ϱ) := by grw [abs_realM_le, pow_mul]
      _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (by linarith [S.one_le_b]) _) (one_le_pow₀ hκ)
  simp only [basisScale_besselFrame, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← mul_div_assoc]
  gcongr

/-- Bound the norm of a single summand `(x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k`
for `z ∈ frameBox S.frameBoxRadius` and `‖x k‖ ≤ B`. -/
private lemma norm_div_basisScale_smul_frameVector_le [S.IsAdmissible] {z : 𝔰.G₁}
    (h_box : z ∈ frameBox S.frameBoxRadius) (v : InfinitePlace E) (x : Fin (𝔰.ϱ + 1) → ℂ)
    (B : ℝ) (hx : ∀ k : Fin (𝔰.ϱ + 1), ‖x k‖ ≤ B) (a k : Fin (𝔰.ϱ + 1)) :
    ‖(x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
      B * (S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖) * S.b ^ (37 * 𝔰.n) := by
  have hb : 0 ≤ S.b := by linarith [S.one_le_b]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hx a)
  have h_scale : ‖S.basisScale v (𝔰.besselFrame k)‖⁻¹ ≤
      S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.2 (S.basisScale_ne_zero v _))
      (norm_pos_iff.2 (S.basisScale_ne_zero v _)), one_mul]
    exact norm_basisScale_besselFrame_le v a k
  have h_frame : ‖frameVector z k‖ ≤ S.b ^ (37 * 𝔰.n) := h_box k
  grw [norm_smul, norm_div, div_eq_mul_inv, hx k, h_scale, h_frame]

/-- Let `S` satisfy the standing hypotheses `S.IsAdmissible` on the level and the sizes, and let `v`
be an infinite place of the CM field `E`. Let the frame vectors `z⁻¹ f_k` at `z` have length at most
`S.frameBoxRadius = b ^ (37 n)`. Take their combination whose coefficients are numbers `x k` of norm
at most `B` divided by the scale factors `S.basisScale v` of the normalised basis. Its length is at
most `B b ^ (1 + 23 ϱ + 37 n)` divided by the norm of the scale factor of any frame vector `a`,
where `b = S.b` and `n = ϱ + 1`. -/
lemma norm_sum_div_basisScale_smul_frameVector_le [S.IsAdmissible] {z : 𝔰.G₁}
    (h_box : z ∈ frameBox S.frameBoxRadius) (v : InfinitePlace E) {x : Fin (𝔰.ϱ + 1) → ℂ} {B : ℝ}
    (hx : ∀ k : Fin (𝔰.ϱ + 1), ‖x k‖ ≤ B) (a : Fin (𝔰.ϱ + 1)) :
    ‖∑ k : Fin (𝔰.ϱ + 1), (x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
      B * S.b ^ (1 + 23 * 𝔰.ϱ + 37 * 𝔰.n) / ‖S.basisScale v (𝔰.besselFrame a)‖ := by
  have hb : 0 ≤ S.b := by linarith [S.one_le_b]
  have hB : 0 ≤ B := (norm_nonneg _).trans (hx a)
  have h_term (k : Fin (𝔰.ϱ + 1)) :
      ‖(x k / S.basisScale v (𝔰.besselFrame k)) • frameVector z k‖ ≤
        B * (S.b ^ (23 * 𝔰.ϱ) / ‖S.basisScale v (𝔰.besselFrame a)‖) * S.b ^ (37 * 𝔰.n) :=
    norm_div_basisScale_smul_frameVector_le h_box v x B hx a k
  grw [norm_sum_le_of_le _ fun k _ ↦ h_term k, Fin.sum_const, nsmul_eq_mul, S.succ_le_b]
  exact le_of_eq (by ring)

/-- Let `γ` have cell rank `j` (`S.HasCellRank j γ`). Let `k ≥ j`. Then column `k` of `γ f · adj Y`
lies in the span of the frame `f = frameImage 1`. Here `γ f = frameImage γ`, and `Y` is the first
`j` rows of the matrix of products `S.frameProducts γ`, completed by rows of the identity matrix. -/
lemma HasCellRank.exists_frameImage_one_mulVec_eq
    {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val) :
    ∃ w : Fin (𝔰.ϱ + 1) → E,
      frameImage 1 *ᵥ w =
        frameImage γ *ᵥ (paddedLeading j (S.frameProducts γ)).adjugate.col k := by
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeading j (S.frameProducts γ)
  obtain ⟨w, hw⟩ : ∃ w : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ w = frameImage γ *ᵥ Y⁻¹.col k :=
    h.exists_shared_frame_vector hk
  obtain ⟨-, h_minor, -⟩ := h
  have h_det : Y.det ≠ 0 := by rwa [det_paddedLeading]
  have h_adj : Y.det • Y⁻¹.col k = Y.adjugate.col k := by
    ext i
    simp [Matrix.inv_def, h_det]
  exact ⟨Y.det • w, by rw [← h_adj, mulVec_smul, mulVec_smul, hw]⟩

/-- Left multiplication by an element `u` of `besselU0`, the unipotent elements that fix each vector
of the frame `f`, does not change the matrix of products `h(f_i, γ f_l)`. -/
lemma frameProducts_mul_of_mem_besselU0 {u : S.G E} (hu : u ∈ besselU0)
    (γ : S.G E) : S.frameProducts (u * γ) = S.frameProducts γ := by
  obtain ⟨h_unip, h_fix⟩ : u⁻¹ ∈ besselU ∧ frameMatrix u⁻¹ = 1 := mem_besselU0_iff.1 (inv_mem hu)
  obtain ⟨h_one_unip, h_one⟩ := mem_besselU0_iff.1 (one_mem (besselU0 : Subgroup (S.G E)))
  have h_gram : S.frameProducts (u⁻¹⁻¹ * γ * 1) =
      (frameMatrix u⁻¹)ᴴ * S.frameProducts γ * frameMatrix (1 : S.G E) :=
    frameGram_inv_mul_mul h_unip h_one_unip
  simpa [h_fix, h_one] using h_gram

end New.Filling

/-!
## Frames moved by the unitary group

Padded leading blocks, the isotropic rows of a frame, and how a frame moves under an element of the
unitary group.
-/

section FrameCount

open Matrix Finset Fin Pointwise

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

variable {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)} {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}

/-- The elements of `E` that are integral at every finite place, the preimage of the ring `Ô E` of
integral finite adeles, form a subring stable under conjugation. -/
lemma isStarStable_comap_Ô :
    IsStarStable ((Ô E).comap (algebraMap E (𝔸f E))) :=
  ⟨fun hx ↦ by simpa using star_mem_Ô hx⟩

/-- If the entries of `Z` are algebraic integers, then its first `j` rows completed by rows of `1`
have entries that are integral at every finite place. -/
lemma isIntMatrix_paddedLeading {𝔰 : Shape} {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (Z a b)) :
    IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E))) (paddedLeading j Z) := by
  simp [IsIntMatrix, paddedLeading, ite_mem, hZ]

/-- Let `Y` be the first `j` rows of `Z` completed by rows of `1`, and let `P = isotropicRows Z` be
the first `ϱ` rows of `Z`. If the last column and the columns `k ≥ j` of `η` vanish, then `η Y` is
the product of the first `ϱ` columns of `η` with `P`, as the other rows of `Y` are rows of `P`. -/
lemma mul_paddedLeading_eq_submatrix_mul_isotropicRows {R m : Type} [CommRing R] {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R} {η : Matrix m (Fin (𝔰.ϱ + 1)) R}
    (h_zero : ∀ (i : m) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val ∨ k = 𝔰.top → η i k = 0) :
    η * paddedLeading j Z = η.submatrix id Fin.castSucc * isotropicRows Z := by
  ext i b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h_zero i _ (.inr rfl), zero_mul, add_zero,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.val < j.val
  · simp [paddedLeading, isotropicRows, hk]
  · simp [h_zero i k.castSucc (.inl (not_lt.1 hk))]

/-- At the top cell rank `j = ϱ + 1`, with `paddedLeading j Z = Z`, let `P = isotropicRows Z` be the
first `ϱ` rows of the invertible matrix `Z` over the CM field `E`. If `Pᴴ μ` is skew-hermitian for
the complex conjugation of `E`, then `μ` kills the last column of `adj Z`: so does `P`, and `Pᴴ` is
injective. -/
lemma mulVec_adjugate_top_eq_zero (hj : 𝔰.ϱ < j.val) (h_minor : leadingMinor Z j ≠ 0)
    {μ : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
      (h_gram : μᴴ * isotropicRows Z = -((isotropicRows Z)ᴴ * μ)) :
    μ *ᵥ (paddedLeading j Z).adjugate.col 𝔰.top = 0 := by
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeading j Z with hY
  set P : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E := isotropicRows Z with hP_def
  let α : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) E := Y.adjugate.submatrix id castSucc
  have hP_adj (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
      (P * Y.adjugate) a b = if a.castSucc = b then Y.det else 0 :=
    calc (P * Y.adjugate) a b = (Y * Y.adjugate) a.castSucc b := by
          simp [hP_def, hY, Matrix.mul_apply, paddedLeading, a.is_lt.trans hj]
      _ = _ := by simp [mul_adjugate, Matrix.one_apply]
  have h_last : P *ᵥ Y.adjugate.col 𝔰.top = 0 := by
    ext a
    exact (hP_adj a 𝔰.top).trans (ite_eq_right (castSucc_lt_last a).ne)
  have hPα : P * α = Y.det • 1 := by
    ext a b
    exact (hP_adj a b.castSucc).trans (by simp [Matrix.one_apply])
  have h_kill : (Pᴴ * μ) *ᵥ Y.adjugate.col 𝔰.top = 0 := by
    rw [← neg_eq_zero, ← neg_mulVec, ← h_gram, ← mulVec_mulVec, h_last, mulVec_zero]
  have h_det : star Y.det ≠ 0 := by simpa [hY] using h_minor
  have h_smul : star Y.det • μ *ᵥ Y.adjugate.col 𝔰.top = 0 :=
    calc _ = ((P * α)ᴴ * μ) *ᵥ Y.adjugate.col 𝔰.top := by simp [hPα, smul_mulVec]
      _ = αᴴ *ᵥ (Pᴴ * μ) *ᵥ Y.adjugate.col 𝔰.top := by
        rw [conjTranspose_mul, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [h_kill, mulVec_zero]
  exact (smul_eq_zero_iff_right h_det).1 h_smul

/-- The products of the isotropic vectors `e₁, …, e_ϱ` (the columns of `inclMatrix E Sum.inl`) with
the frame `γ f` for the Gram matrix `S.ratGram` are the first `ϱ` rows of `S.frameProducts γ`. -/
lemma inclMatrix_conjTranspose_mul_frameImage (γ : S.G E) :
    (inclMatrix E (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex))ᴴ * S.ratGram * frameImage γ.val.val =
      isotropicRows (S.frameProducts γ) := by
  ext a b
  simp [inclMatrix, splitGram, frameGram, Matrix.mul_apply, Matrix.one_apply]

/-- Let `γ` and `γ'` be in the unitary group `S.G E`, with underlying matrices `γ.val.val` and
`γ'.val.val`. Let the frame of `γ'` be that of `γ` with `ξ` added to the first block of rows, and
let `P` be the first `ϱ` rows of `S.frameProducts γ`. Then `Pᴴ ξ` is skew-hermitian for the complex
conjugation of the CM field `E`, as both frames have the same Gram matrix. -/
lemma conjTranspose_mul_isotropicRows_eq_neg {γ γ' : S.G E} {ξ : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E}
    (h_add : frameImage γ'.val.val = frameImage γ.val.val + fromRows ξ 0) :
    ξᴴ * isotropicRows (S.frameProducts γ) = -((isotropicRows (S.frameProducts γ))ᴴ * ξ) := by
  set F : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E := frameImage γ.val.val with hF
  set D : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E := fromRows ξ 0 with hD
  have h_gram : (F + D)ᴴ * S.ratGram * (F + D) = Fᴴ * S.ratGram * F := by
    have h_unitary : γ'.val.valᴴ * S.ratGram * γ'.val.val = γ.val.valᴴ * S.ratGram * γ.val.val :=
      (mem_unitaryGroupOf_iff.1 γ'.prop).trans (mem_unitaryGroupOf_iff.1 γ.prop).symm
    rw [← h_add]
    exact congrArg (submatrix · 𝔰.besselFrame 𝔰.besselFrame) h_unitary
  have h_left : Dᴴ * S.ratGram * F = ξᴴ * isotropicRows (S.frameProducts γ) := by
    ext
    simp [hD, hF, Matrix.mul_apply, splitGram, frameGram, Matrix.one_apply]
  have h_right : Fᴴ * S.ratGram * D = (isotropicRows (S.frameProducts γ))ᴴ * ξ := by
    simpa [Floors.IsHermitianUnit.conjTranspose_eq, Matrix.mul_assoc] using congrArg (·ᴴ) h_left
  have h_isotropic : Dᴴ * S.ratGram * D = 0 := by
    ext
    simp [hD, Matrix.mul_apply, splitGram]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h_left,
    h_right, h_isotropic, add_zero, add_assoc, add_eq_left] at h_gram
  exact eq_neg_of_add_eq_zero_right h_gram

/-- Let `S` satisfy the standing hypotheses `S.IsAdmissible` on the level and the sizes. Let `σ` be
a skew-hermitian matrix over `E` that is integral at every finite place, and let `P` be the first
`ϱ` rows of `S.frameProducts γ`. Then an element of `S.classUnipotent₀ c`, the unipotent group of
level `M` fixing the standard frame `f`, adds `M σ P` to the first block of rows of
`γ f = frameImage γ`. Here `M = S.M` is the product of the two level primes. -/
lemma exists_frameImage_mul_eq_add_fromRows [HasEnoughRootsOfUnity E 5040]
    (c : S.Classes) (γ : S.G E) {σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) E} (h_skew : σᴴ = -σ)
    (h_int : IsIntMatrix (Ô E) (finAdeleMatrix σ)) :
    ∃ r ∈ S.classUnipotent₀ c, frameImage (r * γ).val.val =
      frameImage γ.val.val + fromRows (S.M • (σ * isotropicRows (S.frameProducts γ))) 0 := by
  let x : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := inclMatrix E Sum.inl
  -- Take the Eichler map of `exists_mem_classUnipotent_eq_one_add_smul` whose part `u` in the
  -- lattice of `c` is zero.
  obtain ⟨r, hr_mem, hr_eq⟩ :
      ∃ r ∈ S.classUnipotent₀ c, r.val.val = 1 + S.M • (x * σ * (xᴴ * S.ratGram)) := by
    obtain ⟨r, -, hr_mem, τ, hr_eq⟩ := S.exists_mem_classUnipotent_eq_one_add_smul c id 0 σ
      (x := x) (by simp) h_skew
      (by simp [IsIntMatrix]) h_int rfl
    exact ⟨r, hr_mem (by simp), by simp [hr_eq, ← Nat.cast_smul_eq_nsmul E]⟩
  have h_incl (A : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E) : x * A = fromRows A 0 := by
    ext (a | i) b <;> simp [x, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
  exact ⟨r, hr_mem, by rw [frameImage_mul, hr_eq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_assoc, inclMatrix_conjTranspose_mul_frameImage, Matrix.mul_assoc, ← Matrix.mul_smul,
    h_incl]⟩

end New.Filling

end FrameCount
