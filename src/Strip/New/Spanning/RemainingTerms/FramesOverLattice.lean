module

import Mathlib.Algebra.Order.Star.Real
public import Strip.New.Spanning.RemainingTerms.IsotropicRound
import Strip.New.Spanning.Unfolding.ReducedPoints

/-!
# Counting frames over a lattice of small discriminant

Modulo moves, few frames of near terms have a lattice `L_γ^M` that contains a given lattice `L` of
small discriminant (`New.Filling.IsFrameSet.encard_le`, and for the terms of one label
`New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le`). After the cell rank and the matrix
of products are fixed, the frames are sorted in three rounds: by the lift of `L`, by the part in
`X₀`, and by the part in the isotropic space.

Notions from other files:

* `New.frameImage γ`: the frame `γ f` of `γ`, the image of the standard frame
  `f = (e₁, …, e_ϱ, z)` of `n = ϱ + 1` vectors; `S.frameProducts γ` is the matrix of products of
  `f` with `γ f`.
* `S.classUnipotent₀ c`: the group of moves for the class `c`.
* `S.HasCellRank j γ`: the element `γ` has cell rank `j ≤ ϱ + 1`: from the index `j` on, the flags
  of `f` and `γ f` share vectors whose two leading coefficients have the same norm, and the leading
  minor of order `j` of the matrix of products is nonzero; a further condition singles out
  `j = ϱ + 1`.
* `S.sharedVectors j γ`: the matrix whose columns `k ≥ j` are the coordinates in the isotropic
  space of the columns of `γ f · adj Y`, the others being `0`. Here `Y` consists of the first `j`
  rows of the matrix of products completed by rows of `1`; for `γ` of cell rank `j` these columns
  lie in the spans of both frames.
* `S.termLattice c c' γ`: the lattice `L_γ^M` of the `v ∈ Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ X)` is orthogonal to `γ f`, where `Λ` is the lattice of `c` and `X` is the isotropic
  space spanned by `e₁, …, e_ϱ`.
* `New.genIndex d`: the generalised index of an idele `d`, the inverse of the factor by which `d`
  scales Haar measure.
-/

@[expose] public section

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

/-- Colour the elements of `A` by `φ` with at most `N` colours, so that elements of one colour are
related by `R`. If every nonempty set of pairwise related elements of `A` has at most `x` elements,
then `A` has at most `N * x` elements. -/
lemma encard_le_of_encard_range_le {α β : Type} {A : Set α} {R : α → α → Prop} {N x : ℝ≥0∞}
    (φ : A → β) (h_colours : (Set.range φ).encard ≤ N) (h_rel : ∀ a b : A, φ a = φ b → R a b)
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B, (∀ a ∈ B, ∀ b ∈ B, R a b) → B.encard ≤ x) :
    A.encard ≤ N * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_of_encard_range_le (w := fun _ ↦ 1) φ h_colours h_rel fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- Let `E` be a CM field and let `K` and `K'` be submodules of vectors of finite adeles over
`Ô E`. Assume `K ∩ K'` has finite index in `K'`. For each `a` in the set `A`, let `f a` be a family
of vectors in `K'` indexed by the finite type `ι`. Fix a bound `x : ℝ≥0∞`. If every nonempty
subset of `A` whose families are congruent modulo `K` has at most `x` elements, then
`A` has at most `[K' : K ∩ K'] ^ card ι * x` elements. -/
lemma encard_le_of_colouring {E : Type} [Field E] [CMType E]
    {α ι σ : Type} [Fintype ι] {A : Set α} (f : α → ι → σ → 𝔸f E)
    {K K' : Submodule (Ô E) (σ → 𝔸f E)} (h_index : submoduleIndex K K' ≠ 0)
    (hf : ∀ a ∈ A, ∀ i : ι, f a i ∈ K') {x : ℝ≥0∞}
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B,
      (∀ a ∈ B, ∀ b ∈ B, ∀ i : ι, f a i - f b i ∈ K) → B.encard ≤ x) :
    A.encard ≤ ENNReal.ofReal (submoduleIndex K K' ^ card ι) * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_relIndex_pow_mul f h_index hf (fun _ ↦ 1) x fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- For `b ≥ 3` we have `1 + 2 b ^ m ≤ b ^ m'` whenever `m < m'`. -/
private lemma one_add_two_mul_pow_le_pow {b : ℝ} (hb : 3 ≤ b) {m m' : ℕ} (h_lt : m < m') :
    1 + 2 * b ^ m ≤ b ^ m' := by
  calc 1 + 2 * b ^ m ≤ b ^ (m + 1) := by
        nlinarith [pow_succ b m, one_le_pow₀ (a := b) (n := m) (by linarith)]
    _ ≤ b ^ m' := pow_le_pow_right₀ (by linarith) h_lt

section FrameSets

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

section Moves

variable {c : S.Classes} {u γ : S.G E}

/-- A move fixes the standard frame. -/
private lemma mem_besselU0_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c) : u ∈ besselU0 :=
  (Subgroup.mem_inf.1 hu).2

/-- A move for the class `c` keeps the set of terms over `(c, s, c')`. -/
private lemma mul_mem_termsOver_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c)
    {s : S.ResidueGL}
    {c' : S.Classes} (hγ : γ ∈ S.termsOver c s c') : u * γ ∈ S.termsOver c s c' := by
  -- That `h_c⁻¹ u h_c` lies in the principal level says that `u` is a term over `(c, 1, c)`.
  have h_over : u ∈ S.termsOver c 1 c := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).2
  simpa using termsOver.mul h_over hγ

/-- A move keeps the cell rank of an element. -/
private lemma HasCellRank.mul_of_mem_classUnipotent₀ {j : Fin (𝔰.ϱ + 2)}
    (h_cellRank : S.HasCellRank j γ) (hu : u ∈ S.classUnipotent₀ c) :
    S.HasCellRank j (u * γ) := by
  have h_stable : S.HasCellRank j (u⁻¹⁻¹ * γ * 1) ↔ S.HasCellRank j γ :=
    isStable_hasCellRank j u⁻¹ (inv_mem (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).1) 1
      (one_mem _) γ
  simpa [h_cellRank] using h_stable

end Moves

variable (S) in
/-- A frame set for the class `c`: a set of near terms `(c', γ)` over blocks `(c, s, c')`, for any
`s`, whose frames are different modulo moves, the elements of the unipotent group of level `M`
that fix the standard frame. -/
structure IsFrameSet (c : S.Classes) (B : Set (S.Classes × S.G E)) : Prop where
  /-- The terms are near. -/
  near : ∀ p ∈ B, S.IsNear p.2
  /-- The terms lie over blocks with the first class `c`. -/
  mem_termsOver : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1
  /-- Terms whose frames agree after moves are equal. -/
  separated : ∀ p ∈ B, ∀ q ∈ B, ∀ u ∈ S.classUnipotent₀ c, ∀ u' ∈ S.classUnipotent₀ c,
    frameImage (u * p.2).val.val = frameImage (u' * q.2).val.val → p = q

/-- A subset of a frame set is a frame set. -/
lemma IsFrameSet.mono {c : S.Classes} {B : Set (S.Classes × S.G E)} (hB : S.IsFrameSet c B)
    {D : Set (S.Classes × S.G E)} (hD : D ⊆ B) : S.IsFrameSet c D where
  near p hp := hB.near p (hD hp)
  mem_termsOver p hp := hB.mem_termsOver p (hD hp)
  separated p hp q hq := hB.separated p (hD hp) q (hD hq)

variable [S.IsAdmissible] {c : S.Classes} {B : Set (S.Classes × S.G E)}

omit [S.IsAdmissible] in
/-- The matrix of products of the standard frame with the frame of a term of a frame set has
integral entries. -/
lemma IsFrameSet.isIntegral_frameProducts (hB : S.IsFrameSet c B) {p : S.Classes × S.G E}
    (hp : p ∈ B) (a b : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (S.frameProducts p.2 a b) := by
  obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
  exact Filling.isIntegral_frameProducts h_over a b

/-- Let `E` be a CM field, `S` admissible filling data over `E`, and `c` a class. Let `B` be a frame
set for `c`: near terms over blocks with the first class `c`, whose frames differ modulo moves, the
unipotent elements of level `M` that fix the standard frame. The terms of `B` have at most
`b ^ (270 n³ f)` matrices of products of the standard frame with their frame. Here `b = S.b` is the
size parameter of `S`, `n` is the length of the frame and `f` the number of infinite places. -/
lemma IsFrameSet.encard_range_frameProducts_le (hB : S.IsFrameSet c B) :
    (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤
      ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) := by
  -- The entries are integral and bounded at every infinite place.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_packing : (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤ ENNReal.ofReal
      ((1 + 2 * S.b ^ (134 * 𝔰.n)) ^ (card (Fin 𝔰.n × Fin 𝔰.n) * numInfPlaces E * 2)) := by
    refine encard_le_of_isIntegral_norm_le Function.uncurry ?_ Function.uncurry_injective.injOn
    rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, b⟩
    exact ⟨hB.isIntegral_frameProducts hp a b,
      fun v ↦ (hB.near p hp).norm_frameProducts_le v a b⟩
  have h_radius : 1 + 2 * S.b ^ (134 * 𝔰.n) ≤ S.b ^ (135 * 𝔰.n) :=
    one_add_two_mul_pow_le_pow (by linarith) (by lia)
  grw [h_packing, h_radius, ← pow_mul, card_prod, Fintype.card_fin]
  exact le_of_eq (by ring_nf)

omit [S.IsAdmissible] in
/-- There are `ϱ + 2` cell ranks, and `ϱ + 2 ≤ b ^ (2 f)` with `f` the number of infinite places. -/
private lemma varrho_add_two_le_b_pow : ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ (2 * numInfPlaces E) :=
  calc ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ 2 := by
        have h_succ : ((𝔰.ϱ + 1 : ℕ) : ℝ) ≤ S.b := S.succ_le_b
        push_cast at h_succ ⊢
        nlinarith [S.thousand_le_b]
    _ ≤ S.b ^ (2 * numInfPlaces E) :=
      pow_le_pow_right₀ S.one_le_b (Nat.le_mul_of_pos_right 2 Fintype.card_pos)

end FrameSets

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible]

section Rounds

variable {j : Fin (𝔰.ϱ + 2)} {c : S.Classes} {B : Set (S.Classes × S.G E)}
  {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- Let `γ` be a term over the block `(c, s, c')`: a rational element such that `h_c⁻¹ γ h_c'`, for
the representatives of the classes `c` and `c'`, is integral with reduction `s`. The entries of its
matrix of shared vectors for the index `j` are algebraic integers. -/
lemma isIntegral_sharedVectors {γ : S.G E} {s : S.ResidueGL} {c' : S.Classes}
    (h_over : γ ∈ S.termsOver c s c') (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) :
    IsIntegral ℤ (S.sharedVectors j γ a k) := by
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have hY : IsIntMatrix O (paddedLeading j (S.frameProducts γ)) :=
    isIntMatrix_paddedLeading (isIntegral_frameProducts h_over)
  have h_frame : IsIntMatrix O (frameImage γ.val.val).toRows₁ := by
    intro i b
    have h_entry : frameImage (S.translateByClassReps c c' γ).val.val (.inl i) b ∈ Ô E :=
      termsOver.isIntMatrix_translateByClassReps h_over (.inl i) (𝔰.besselFrame b)
    -- The change to the lattice basis keeps the coordinates in the isotropic space.
    rw [frameImage_translateByClassReps, classCoord_eq_fromBlocks] at h_entry
    simpa [O, Matrix.mul_apply, Matrix.one_apply] using h_entry
  rw [sharedVectors, of_apply]
  split_ifs
  · exact algebraMap_mem_Ô.1 (h_frame.mul hY.adjugate a k)
  · exact isIntegral_zero

/-- A term `γ` over a block `(c, s, c')` and a move `u` give the first `ϱ` rows of the frame of the
moved term; the differences of these rows for two terms over blocks with the first class `c` are
integral. -/
private lemma isIntegral_frameImage_inl_sub {p q : S.Classes × S.G E} (hB : S.IsFrameSet c B)
    (hp : p ∈ B) (hq : q ∈ B) {u u' : S.G E} (hu : u ∈ S.classUnipotent₀ c)
    (hu' : u' ∈ S.classUnipotent₀ c) (a : Fin 𝔰.ϱ) (l : Fin (𝔰.ϱ + 1)) :
    IsIntegral ℤ (frameImage (u' * q.2).val.val (.inl a) l - frameImage (u * p.2).val.val (.inl a) l) := by
  obtain ⟨_, hp_over⟩ := hB.mem_termsOver p hp
  obtain ⟨_, hq_over⟩ := hB.mem_termsOver q hq
  have hp' := mul_mem_termsOver_of_mem_classUnipotent₀ hu hp_over
  have hq' := mul_mem_termsOver_of_mem_classUnipotent₀ hu' hq_over
  have h1 := termsOver.isIntMatrix_translateByClassReps hp' (.inl a) (𝔰.besselFrame l)
  have h2 := termsOver.isIntMatrix_translateByClassReps hq' (.inl a) (𝔰.besselFrame l)
  have h_diff : (frameImage (S.translateByClassReps c q.1 (u' * q.2)).val.val).toRows₁ -
      (frameImage (S.translateByClassReps c p.1 (u * p.2)).val.val).toRows₁ =
        finAdeleMatrix ((frameImage (u' * q.2).val.val - frameImage (u * p.2).val.val).toRows₁) := by
    simp [frameImage_translateByClassReps, classCoord_eq_fromBlocks, ← ext_iff, Matrix.mul_apply,
      Matrix.one_apply]
  have h := congrFun₂ h_diff a l
  simp only [Matrix.sub_apply, toRows₁_apply, finAdeleMatrix, map_apply] at h
  rw [← algebraMap_mem_Ô]
  simp only [map_sub, Matrix.sub_apply] at h ⊢
  rw [← h]
  exact sub_mem h2 h1

/-- **The isotropic round, at `n³`.** Let `E` be a CM field with a primitive 5040-th root of unity
and `S` admissible filling data over `E`. Let `B` be a frame set for the class `c` whose terms all
have cell rank `j` and the matrix of products `Z`, and whose frames have one part in the anisotropic
space `X₀` after the moves `u`. Then `B` has at most `b ^ (274 n³ f) · [d] ^ n` terms, where
`d = M δ`, `δ` is the leading minor of order `j` of `Z`, `[·]` is the generalised index,
`b = S.b`, `n = ϱ + 1` and `f` the number of infinite places.

The first `ϱ` rows of the moved frames, minus those of one term, are reduced modulo `M · Mat(𝒪) · L`
(`L` the first `j` rows of `Z`) to integral matrices with entries at most `b ^ (136 n)` at every
infinite place; terms with the same reduced rows whose integral parts `X` are congruent modulo the
lattice of the `x` with `Bᴴ x` integral (index `≤ [δ]`) are joined by a move. -/
lemma IsFrameSet.encard_le_of_framePartX₀_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_part : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p * p.2) = framePartX₀ (u q * q.2))
    {d : (𝔸f E)ˣ} (hd : d.val = ((S.M * leadingMinor Z j : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) *
      ENNReal.ofReal (genIndex d.val ^ 𝔰.n) := by
  classical
  obtain rfl | ⟨p₀, hp₀⟩ := B.eq_empty_or_nonempty
  · simp
  have hb : 1 ≤ S.b := S.one_le_b
  have hb0 : 0 ≤ S.b := by linarith
  have h_minor : leadingMinor Z j ≠ 0 := hZ p₀ hp₀ ▸ (h_cellRank p₀ hp₀).leadingMinor_ne_zero
  have hZ_int (a b : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (Z a b) := by
    simpa [hZ p₀ hp₀] using hB.isIntegral_frameProducts hp₀ a b
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) : S.frameProducts (u p * p.2) = Z :=
    (frameProducts_mul_of_mem_besselU0 (mem_besselU0_of_mem_classUnipotent₀ (hu p hp)) p.2).trans
      (hZ p hp)
  have h_cell_moved (p : S.Classes × S.G E) (hp : p ∈ B) : S.HasCellRank j (u p * p.2) :=
    (h_cellRank p hp).mul_of_mem_classUnipotent₀ (hu p hp)
  set L := leadingRows j Z
  set D := leadingMask (𝔰 := 𝔰) (R := E) j
  let A (p : S.Classes × S.G E) : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E :=
    Matrix.of fun a l ↦ frameImage (u p * p.2).val.val (.inl a) l
  let Δ (p : S.Classes × S.G E) : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E := A p - A p₀
  -- Lemma B for each term, hence the bound needed by Lemma D for the differences.
  have h_rowB (p : S.Classes × S.G E) (hp : p ∈ B) (v : InfinitePlace E) (a : Fin 𝔰.ϱ)
      (x : Fin (𝔰.ϱ + 1) → ℂ) (hx : ∀ i : Fin (𝔰.ϱ + 1), i.val < j.val →
        ∑ l, Φ v (Z i l) * x l = 0) :
      ‖∑ l, Φ v (A p a l) * x l‖ ≤
        S.b ^ (97 * 𝔰.n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (𝔰.ϱ + 1)))‖ := by
    refine (hB.near p hp).norm_rows_mulVec_le (h_cellRank p hp)
      (mem_besselU0_of_mem_classUnipotent₀ (hu p hp)) v (by rwa [hZ p hp])
      (fun k ↦ PiLp.norm_apply_le (WithLp.toLp 2 x) k) a
  have hΔ (p : S.Classes × S.G E) (hp : p ∈ B) (v : InfinitePlace E) (a : Fin 𝔰.ϱ)
      (x : Fin (𝔰.ϱ + 1) → ℂ) (hx : ∀ i : Fin (𝔰.ϱ + 1), i.val < j.val →
        ∑ l, Φ v (Z i l) * x l = 0) :
      ‖∑ l, Φ v (Δ p a l) * x l‖ ≤
        S.b ^ (98 * 𝔰.n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (𝔰.ϱ + 1)))‖ := by
    have h_split : ∑ l, Φ v (Δ p a l) * x l =
        ∑ l, Φ v (A p a l) * x l - ∑ l, Φ v (A p₀ a l) * x l := by
      simp [Δ, sub_mul, Finset.sum_sub_distrib]
    rw [h_split]
    calc _ ≤ S.b ^ (97 * 𝔰.n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (𝔰.ϱ + 1)))‖ +
          S.b ^ (97 * 𝔰.n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (𝔰.ϱ + 1)))‖ :=
          (norm_sub_le _ _).trans (add_le_add (h_rowB p hp v a x hx) (h_rowB p₀ hp₀ v a x hx))
      _ = 2 * S.b ^ (97 * 𝔰.n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (𝔰.ϱ + 1)))‖ := by ring
      _ ≤ S.b ^ (98 * 𝔰.n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (𝔰.ϱ + 1)))‖ := by
          gcongr
          calc 2 * S.b ^ (97 * 𝔰.n) ≤ S.b * S.b ^ (97 * 𝔰.n) := by
                gcongr; linarith [S.thousand_le_b]
            _ = S.b ^ (97 * 𝔰.n + 1) := by ring
            _ ≤ _ := pow_le_pow_right₀ hb (by have : 𝔰.n = 𝔰.ϱ + 1 := rfl; omega)
  have hZ_norm (v : InfinitePlace E) (i l : Fin (𝔰.ϱ + 1)) : ‖Φ v (Z i l)‖ ≤ S.b ^ (134 * 𝔰.n) := by
    simpa [hZ p₀ hp₀] using (hB.near p₀ hp₀).norm_frameProducts_le v i l
  -- Lemma D for each term.
  have h_red (p : S.Classes × S.G E) : ∃ X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E,
      p ∈ B → (∀ a i, IsIntegral ℤ (X a i)) ∧ ∀ (v : InfinitePlace E) a l,
        ‖Φ v ((Δ p - (S.M : E) • (X * L)) a l)‖ ≤ S.b ^ (136 * 𝔰.n) := by
    by_cases hp : p ∈ B
    · obtain ⟨X, hX, hX'⟩ := exists_sub_smul_mul_leadingRows_norm_le hZ_norm (hΔ p hp)
      exact ⟨X, fun _ ↦ ⟨hX, hX'⟩⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose Xraw hXraw using h_red
  let X (p : S.Classes × S.G E) : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E := Xraw p * D
  have hXL (p : S.Classes × S.G E) : X p * L = Xraw p * L := by
    simp only [X, L, D, Matrix.mul_assoc, leadingMask_mul_leadingRows]
  have hXD (p : S.Classes × S.G E) : X p * D = X p := by
    simp only [X, D, Matrix.mul_assoc, leadingMask_mul_leadingMask]
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have hD_int : IsIntMatrix O D := by
    intro a b
    simp only [D, leadingMask, diagonal_apply]
    split_ifs <;> simp [O]
  have hX_int (p : S.Classes × S.G E) (hp : p ∈ B) : IsIntMatrix O (X p) :=
    (show IsIntMatrix O (Xraw p) from fun a i ↦ algebraMap_mem_Ô.2 ((hXraw p hp).1 a i)).mul hD_int
  have hL_int : IsIntMatrix O L := by
    intro a b
    simp only [L, leadingRows, of_apply]
    split_ifs
    · exact algebraMap_mem_Ô.2 (hZ_int a b)
    · simp [O]
  let R (p : S.Classes × S.G E) : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E :=
    Δ p - (S.M : E) • (X p * L)
  have hR_int (p : S.Classes × S.G E) (hp : p ∈ B) (a : Fin 𝔰.ϱ) (l : Fin (𝔰.ϱ + 1)) :
      IsIntegral ℤ (R p a l) := by
    rw [← algebraMap_mem_Ô]
    have hΔ_int : IsIntegral ℤ (Δ p a l) :=
      isIntegral_frameImage_inl_sub hB hp₀ hp (hu p₀ hp₀) (hu p hp) a l
    have hXL_int : IsIntMatrix O ((S.M : E) • (X p * L)) :=
      ((hX_int p hp).mul hL_int).smul (natCast_mem O S.M)
    simp only [R, Matrix.sub_apply, map_sub]
    exact sub_mem (algebraMap_mem_Ô.2 hΔ_int) (hXL_int a l)
  have hR_norm (p : S.Classes × S.G E) (hp : p ∈ B) (v : InfinitePlace E) (a : Fin 𝔰.ϱ)
      (l : Fin (𝔰.ϱ + 1)) : ‖Φ v (R p a l)‖ ≤ S.b ^ (136 * 𝔰.n) := by
    simpa [R, hXL] using (hXraw p hp).2 v a l
  -- First colouring: by the reduced rows.
  have h_range : (Set.range fun p : B ↦ R p.val).encard ≤
      ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) := by
    have h_packing : (Set.range fun p : B ↦ R p.val).encard ≤ ENNReal.ofReal
        ((1 + 2 * S.b ^ (136 * 𝔰.n)) ^ (card (Fin 𝔰.ϱ × Fin (𝔰.ϱ + 1)) * numInfPlaces E * 2)) := by
      refine encard_le_of_isIntegral_norm_le Function.uncurry ?_ Function.uncurry_injective.injOn
      rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, l⟩
      exact ⟨hR_int p hp a l, fun v ↦ hR_norm p hp v a l⟩
    have h_radius : 1 + 2 * S.b ^ (136 * 𝔰.n) ≤ S.b ^ (137 * 𝔰.n) :=
      one_add_two_mul_pow_le_pow (by linarith [S.thousand_le_b]) (by lia)
    grw [h_packing, h_radius, ← pow_mul, card_prod, Fintype.card_fin, Fintype.card_fin]
    refine ofReal_le_ofReal (pow_le_pow_right₀ hb ?_)
    have h1 : 𝔰.ϱ ≤ 𝔰.n := by have : 𝔰.n = 𝔰.ϱ + 1 := rfl; omega
    have h2 : 137 * 𝔰.n * (𝔰.ϱ * (𝔰.ϱ + 1) * numInfPlaces E * 2) ≤
        137 * 𝔰.n * (𝔰.n * 𝔰.n * numInfPlaces E * 2) := by gcongr
    calc _ ≤ _ := h2
      _ = 274 * 𝔰.n ^ 3 * numInfPlaces E := by ring
  -- The index of the lattice of the second colouring.
  obtain ⟨h_index_ne, h_index_le⟩ :=
    submoduleIndex_preimageLattice_leadingCoeffs_le (𝔰 := 𝔰) hZ_int h_minor
  have h_gen : genIndex ((leadingMinor Z j : E) : 𝔸f E) ≤ genIndex d.val := by
    rw [hd, map_mul, map_mul]
    have hM : 1 ≤ genIndex ((S.M : E) : 𝔸f E) := by
      refine one_le_genIndex (by simpa using natCast_mem (Ô E) S.M) ?_
      have hM_ne : (S.M : E) ≠ 0 := by simp [S.levelPrime_prime_and_ne, Nat.Prime.ne_zero]
      exact (isUnit_iff_ne_zero.2 hM_ne).map _
    have hpos : 0 ≤ genIndex ((leadingMinor Z j : E) : 𝔸f E) :=
      (genIndex_pos ((isUnit_iff_ne_zero.2 h_minor).map (algebraMap E (𝔸f E))).unit).le
    nlinarith
  have h_index_pow : ENNReal.ofReal ((submoduleIndex (preimageLattice (Ô E)
      (finAdeleMatrix (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ)) (intVectors (Ô E) (Fin 𝔰.ϱ)) : ℝ) ^
        card (Fin (𝔰.ϱ + 1))) ≤ ENNReal.ofReal (genIndex d.val ^ 𝔰.n) := by
    rw [Fintype.card_fin]
    exact ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) (h_index_le.trans h_gen) _)
  -- The move between two terms of one class of both colourings.
  have h_join (p : S.Classes × S.G E) (hp : p ∈ B) (q : S.Classes × S.G E) (hq : q ∈ B)
      (hR : R p = R q) (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
        ((↑) : E → 𝔸f E) ∘ (X q).col i - ((↑) : E → 𝔸f E) ∘ (X p).col i ∈
          preimageLattice (Ô E) (finAdeleMatrix (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ)) : p = q := by
    set Xd := X q - X p
    set ξ := (S.M : E) • (Xd * L)
    have hξ : (frameImage (u q * q.2).val.val - frameImage (u p * p.2).val.val).toRows₁ = ξ := by
      have : A q - A p = ξ := by
        have h1 : A q = R q + A p₀ + (S.M : E) • (X q * L) := by simp only [R, Δ]; abel
        have h2 : A p = R p + A p₀ + (S.M : E) • (X p * L) := by simp only [R, Δ]; abel
        rw [h1, h2, hR]
        simp only [ξ, Xd, Matrix.sub_mul, smul_sub]
        abel
      rw [← this]
      ext a l
      simp [A]
    have h_rows : ∀ (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)),
        (u q * q.2).val (.inr i) (𝔰.besselFrame a) = (u p * p.2).val (.inr i) (𝔰.besselFrame a) :=
      apply_inr_besselFrame_eq ((hZ_moved q hq).trans (hZ_moved p hp).symm) (h_part q hq p hp)
    have h_add : frameImage (u q * q.2).val.val =
        frameImage (u p * p.2).val.val + fromRows ξ 0 := by
      rw [← hξ]
      ext (a | i) b
      · simp
      · have := h_rows i b
        simpa using this
    have h_gram := conjTranspose_mul_isotropicRows_eq_neg h_add
    rw [hZ_moved p hp] at h_gram
    have hδ : (paddedLeading j Z).det ≠ 0 := by rwa [det_paddedLeading]
    have hP0 : ∀ (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)), j.val ≤ k.val →
        (isotropicRows Z * (paddedLeading j Z).adjugate) a k = 0 := by
      intro a k hk
      simpa [hZ_moved p hp] using (h_cell_moved p hp).isotropicRows_mul_adjugate_eq_zero a hk
    have hM_ne : (S.M : E) ≠ 0 := by simp [S.levelPrime_prime_and_ne, Nat.Prime.ne_zero]
    -- `Xd` vanishes outside the first `j` coordinates and, at the top cell, at the last one.
    have hXd_D : Xd * D = Xd := by simp only [Xd, Matrix.sub_mul, hXD]
    have hXd_top : 𝔰.ϱ < j.val → ∀ a, Xd a (Fin.last 𝔰.ϱ) = 0 := by
      intro hj a
      have h_top := mulVec_adjugate_top_eq_zero hj h_minor h_gram
      have h_entry : (ξ *ᵥ (paddedLeading j Z).adjugate.col 𝔰.top) a =
          (S.M : E) * (paddedLeading j Z).det * Xd a (Fin.last 𝔰.ϱ) := by
        have : (ξ *ᵥ (paddedLeading j Z).adjugate.col 𝔰.top) a =
            (ξ * (paddedLeading j Z).adjugate) a 𝔰.top := by
          simp [mulVec, dotProduct, Matrix.mul_apply]
        rw [this]
        simp only [ξ, Matrix.smul_mul, Matrix.mul_assoc, L, leadingRows_mul_adjugate,
          Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        rw [show Xd * leadingMask (𝔰 := 𝔰) j = Xd from hXd_D]
        ring
      have := congrFun h_top a
      rw [h_entry, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hM_ne hδ)
    have hXd' : Xd * leadingMask' j = Xd := by
      ext a i
      simp only [leadingMask', mul_diagonal]
      by_cases hij : i.val < j.val ∧ i ≠ Fin.last 𝔰.ϱ
      · simp [hij]
      · rw [if_neg hij, mul_zero]
        by_cases hi : i.val < j.val
        · have hlast : i = Fin.last 𝔰.ϱ := by tauto
          subst hlast
          exact (hXd_top (by simpa using hi) a).symm
        · have := congrFun₂ hXd_D a i
          simp only [D, leadingMask, mul_diagonal, hi, if_false, mul_zero] at this
          exact this
    obtain ⟨h_skew, h_mul⟩ := skewOfLeading_spec hδ hP0 hXd' hM_ne (by simp) h_gram
    -- Integrality of `σ`.
    have hBX : IsIntMatrix O ((leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ * Xd) := by
      intro r i
      have h := h_congr i r
      simpa [Xd, mulVec, dotProduct, finAdeleMatrix, Matrix.mul_apply, Matrix.sub_apply,
        mul_sub, Finset.sum_sub_distrib, O] using h
    have hO : IsStarStable O := isStarStable_comap_Ô
    have hι : IsIntMatrix O (leadingIncl (𝔰 := 𝔰) (R := E) j) := fun a b ↦ hD_int a b.castSucc
    have hXd_int : IsIntMatrix O Xd := (hX_int q hq).sub (hX_int p hp)
    have hσ : IsIntMatrix O (skewOfLeading j Z Xd) :=
      ((hXd_int.mul hι).sub (hι.conjTranspose.mul hXd_int.conjTranspose)).sub
        ((hι.conjTranspose.mul hBX).mul hι)
    obtain ⟨r, hr, h_move⟩ := exists_frameImage_mul_eq_add_fromRows c (u p * p.2) h_skew
      (fun a b ↦ hσ a b)
    rw [hZ_moved p hp, h_mul] at h_move
    have h_eq : frameImage (r * u p * p.2).val.val = frameImage (u q * q.2).val.val := by
      rw [mul_assoc, h_move, h_add]
      simp only [ξ, Nat.cast_smul_eq_nsmul]
      rfl
    exact hB.separated p hp q hq (r * u p) (mul_mem hr (hu p hp)) (u q) (hu q hq) h_eq
  -- Assemble the two colourings.
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) *
          (ENNReal.ofReal ((submoduleIndex (preimageLattice (Ô E)
            (finAdeleMatrix (leadingCoeffs (𝔰 := 𝔰) j Z)ᴴ)) (intVectors (Ô E) (Fin 𝔰.ϱ)) : ℝ) ^
              card (Fin (𝔰.ϱ + 1))) * 1) := by
        refine encard_le_of_encard_range_le (fun p : B ↦ R p.val) h_range
          (R := fun p q ↦ R p = R q) (fun _ _ h ↦ h) ?_
        intro C hC _ _ hR
        refine encard_le_of_colouring (fun p i ↦ ((↑) : E → 𝔸f E) ∘ (X p).col i) h_index_ne
          (fun p hp i r ↦ hX_int p (hC hp) r i) fun C' hC' _ _ h_congr ↦ ?_
        exact_mod_cast Set.encard_le_one_iff.2 fun p q hp hq ↦
          h_join p (hC (hC' hp)) q (hC (hC' hq)) (hR p (hC' hp) q (hC' hq)) (h_congr q hq p hp)
    _ ≤ _ := by
        rw [mul_one]
        gcongr

/-- **The part in `X₀`, the anisotropic space.** Let `E` be a CM field with a primitive 5040-th root
of unity and `S` admissible filling data over `E`. Take near terms of cell rank `j`, with frames
different modulo moves and one matrix of products `Z`, whose leading minor of order `j` is `δ`.
Suppose that after the moves `u` the parts in `X₀` of the frames have the same products with the `r`
independent columns of `y`, and `r + l = k`, the rank of `X₀`. Then there are at most
`[d] ^ (l n) · b ^ (274 n³ f) · [d] ^ n` terms, where `d = M δ`,
`[·]` is the generalised index, `b = S.b`, `n = ϱ + 1` the length of the frame and `f` the number of
infinite places. -/
lemma IsFrameSet.encard_le_of_conjTranspose_mul_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B) (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_orth : ∀ p ∈ B, (framePartX₀ (u p * p.2))ᴴ * y = (framePartX₀ (u p₀ * p₀.2))ᴴ * y)
    {d : (𝔸f E)ˣ} (hd : d.val = ((S.M * leadingMinor Z j : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
      (ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) *
        ENNReal.ofReal (genIndex d.val ^ 𝔰.n)) := by
  -- The parts `x p` in `X₀` differ from `x p₀` by vectors of the lattice `P` orthogonal to `y`;
  -- sort them modulo `d P`.
  let x (p : S.Classes × S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := framePartX₀ (u p * p.2)
  let P : Submodule (Ô E) (𝔰.κ → 𝔸f E) := S.complementLattice c y
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) : S.frameProducts (u p * p.2) = Z :=
    (frameProducts_mul_of_mem_besselU0 (mem_besselU0_of_mem_classUnipotent₀ (hu p hp)) p.2).trans
      (hZ p hp)
  have hZ_int (a b : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (Z a b) :=
    by simpa [hZ p₀ hp₀] using hB.isIntegral_frameProducts hp₀ a b
  have hd_int : d.val ∈ Ô E := by
    rw [hd, ← det_paddedLeading]
    exact mul_mem (natCast_mem ((Ô E).comap (algebraMap E (𝔸f E))) S.M)
      (isIntMatrix_paddedLeading hZ_int).det_mem
  have h_mem (p : S.Classes × S.G E) (hp : p ∈ B) (i : Fin (𝔰.ϱ + 1)) :
      ((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i ∈ P := by
    obtain ⟨s, h_over⟩ : ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := hB.mem_termsOver p hp
    obtain ⟨s₀, h_over₀⟩ : ∃ s : S.ResidueGL, p₀.2 ∈ S.termsOver c s p₀.1 := hB.mem_termsOver p₀ hp₀
    have h_zero : yᴴ * (x p - x p₀) = 0 := by
      rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_sub, Matrix.sub_mul, h_orth p hp, sub_self]
    have h_col : yᴴ *ᵥ (x p - x p₀).col i = 0 := funext fun a ↦ congrFun₂ h_zero a i
    exact coe_mem_complementLattice h_col
      (col_framePartX₀_sub_mem (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p₀ hp₀) h_over₀)
        (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p hp) h_over)
        ((hZ_moved p hp).trans (hZ_moved p₀ hp₀).symm) i)
  have h_index : (submoduleIndex (d • P) P : ℝ) = genIndex d.val ^ l :=
    submoduleIndex_smul_complementLattice hy h_rank hd_int
  have h_index_ne : submoduleIndex (d • P) P ≠ 0 := by
    exact_mod_cast h_index.trans_ne (pow_pos (genIndex_pos d) l).ne'
  have h_factor : ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) =
      ENNReal.ofReal ((submoduleIndex (d • P) P : ℝ) ^ card (Fin 𝔰.n)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring (fun p i ↦ ((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i) h_index_ne h_mem
    fun D hD p₁ hp₁ h_congr ↦ ?_
  -- In one class `D` the parts in `X₀` are congruent modulo `d`; a move removes the difference.
  have h_join : ∀ p ∈ D, ∃ u' ∈ S.classUnipotent₀ c, framePartX₀ (u' * p.2) = x p₁ := by
    intro p hp
    have h_multiple (i : Fin (𝔰.ϱ + 1)) :
        ((↑) : E → 𝔸f E) ∘ (x p - x p₁).col i ∈ d • S.classLatticeX₀ c := by
      obtain ⟨v, hv, h_value⟩ : ∃ v ∈ P, d.val • v =
          ((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i - ((↑) : E → 𝔸f E) ∘ (x p₁ - x p₀).col i :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h_congr p hp p₁ hp₁ i)
      exact ⟨v, saturatedLattice_le _ _ hv, h_value.trans (by ext a; simp)⟩
    have h_moved_cellRank (q : S.Classes × S.G E) (hq : q ∈ B) : S.HasCellRank j (u q * q.2) :=
      (h_cellRank q hq).mul_of_mem_classUnipotent₀ (hu q hq)
    have hZ₁ : S.frameProducts (u p₁ * p₁.2) = Z := hZ_moved p₁ (hD hp₁)
    have hZ_eq : S.frameProducts (u p * p.2) = S.frameProducts (u p₁ * p₁.2) :=
      (hZ_moved p (hD hp)).trans hZ₁.symm
    obtain ⟨v, hv, h_moved⟩ : ∃ v ∈ S.classUnipotent₀ c, framePartX₀ (v * (u p * p.2)) = x p₁ :=
      (h_moved_cellRank p₁ (hD hp₁)).exists_framePartX₀_mul_eq_of_sub_mem
        (h_moved_cellRank p (hD hp)) hZ_eq (by rw [hZ₁, hd]) (by rwa [hZ₁]) h_multiple
    exact ⟨v * u p, mul_mem hv (hu p (hD hp)), by rwa [mul_assoc]⟩
  choose! u' hu' h_eq using h_join
  exact (hB.mono hD).encard_le_of_framePartX₀_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hu' (fun p hp q hq ↦ (h_eq p hp).trans (h_eq q hq).symm) hd

/-- **Lifts of `L`.** Let `E` be a CM field with a primitive 5040-th root of unity and `S`
admissible filling data over `E`. Take near terms `γ` of cell rank `j`, with frames different modulo
moves and one matrix of products `Z`, whose lattices `L_γ^M` contain the lattice `L ⊆ Λ ∩ X₀` of
corank `l` with the basis `y a`. Let `d` be `M` times the leading minor of order `j` of `Z`, and
Then there are at most `disc(L) ^ (2 ϱ) · [d] ^ (l n) · b ^ (274 n³ f) · [d] ^ n`
terms. Here `[d] = genIndex d` is the inverse of the factor by which `d` scales
Haar measure, `disc(L)` is the square root of the generalised index of the Gram determinant of a
basis of `L`, `b = S.b`, `n = ϱ + 1` and `f` is the number of infinite places. -/
lemma IsFrameSet.encard_le_of_le_termLattice (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2)
    {d : (𝔸f E)ˣ} (hd : d.val = ((S.M * leadingMinor Z j : E) : 𝔸f E)) :
    B.encard ≤
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) *
        (ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
          (ENNReal.ofReal (S.b ^ (274 * 𝔰.n ^ 3 * numInfPlaces E)) *
            ENNReal.ofReal (genIndex d.val ^ 𝔰.n))) := by
  -- Sort the rows of the lifts modulo the lattice `K` spanned by the Gram matrix of the basis of
  -- `L`; its index is the square of the discriminant.
  have h_lift : ∀ p ∈ B, ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsLift p.2 y a w :=
    fun p hp ↦ exists_isLift (h_le_termLattice p hp)
  choose! w hw using h_lift
  let K : Submodule (Ô E) (Fin r → 𝔸f E) :=
    colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ
  have h_index : (submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 :=
    submoduleIndex_gram_eq_discriminant_sq hy h_le_classLattice
  have h_index_ne : submoduleIndex K (intVectors (Ô E) (Fin r)) ≠ 0 := by
    exact_mod_cast h_index.trans_ne
      (pow_pos (IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩) 2).ne'
  have h_factor :
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) =
        ENNReal.ofReal ((submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) ^ card (Fin 𝔰.ϱ)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring (fun p i ↦ (finAdeleMatrix (w p) * a.val) i) h_index_ne
    (fun p hp i ↦ (hw p hp).isIntMatrix i) fun D hD p₁ hp₁ h_congr ↦ ?_
  -- In one class `D` a move gives every frame the lift of `p₁`.
  have h_join : ∀ p ∈ D, ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * p.2))ᴴ * y = -((S.M : E) • ((isotropicRows Z)ᴴ * w p₁)) := by
    intro p hp
    rw [← hZ p (hD hp)]
    exact (hw p (hD hp)).exists_conjTranspose_framePartX₀_mul_eq_neg hy h_le_classLattice
      (h_congr p₁ hp₁ p hp)
  choose! u hu h_eq using h_join
  exact (hB.mono hD).encard_le_of_conjTranspose_mul_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hp₁ hy h_rank hu
    (fun p hp ↦ (h_eq p hp).trans (h_eq p₁ hp₁).symm) hd


/-- The terms of a frame set with one cell rank `j` and one matrix of products `Z`, whose lattices
`L_γ^M` contain a lattice `L` of corank `l` and discriminant at most `b ^ (376 n² f)`, number at most
`b ^ ((274 n³ + 752 n² ϱ + (270 n² + 46) l n + (270 n² + 46) n) f)`; here `n = ϱ + 1` is the length
of the frame and `f` the number of infinite places. The three indices are bounded separately: the
discriminant squared by `b ^ (752 n² f)`, `[M δ]` by `b ^ ((270 n² + 46) f)` and the frame modulus
`[M δ]` again in the isotropic round, where `δ` is the leading minor. -/
private lemma IsFrameSet.encard_le_of_frameProducts_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B)
    (hZ : ∀ p ∈ B, S.frameProducts p.2 = S.frameProducts p₀.2) (hy : HasLeftInv y)
    (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ≤ S.discriminantBound)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ ((274 * 𝔰.n ^ 3 + 2 * 376 * 𝔰.n ^ 2 * 𝔰.ϱ +
      (270 * 𝔰.n ^ 2 + 46) * (l * 𝔰.n) + (270 * 𝔰.n ^ 2 + 46) * 𝔰.n) *
        numInfPlaces E)) := by
  have hb : 1 ≤ S.b := S.one_le_b
  let N : ℝ := S.b ^ (2 * 376 * 𝔰.n ^ 2 * numInfPlaces E)
  let N₁ : ℝ := S.b ^ ((270 * 𝔰.n ^ 2 + 46) * numInfPlaces E)
  have h_pos : 0 < discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) :=
    IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩
  have h_disc_sq : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 ≤ N := by
    grw [h_disc, discriminantBound, ← pow_mul]
    exact pow_le_pow_right₀ hb (by lia)
  have h_minor : leadingMinor (S.frameProducts p₀.2) j ≠ 0 :=
    (h_cellRank p₀ hp₀).leadingMinor_ne_zero
  have hM_ne : (S.M : E) ≠ 0 := by simp [S.levelPrime_prime_and_ne, Nat.Prime.ne_zero]
  let d : (𝔸f E)ˣ := principalIdele
    (Units.mk0 (S.M * leadingMinor (S.frameProducts p₀.2) j) (mul_ne_zero hM_ne h_minor))
  have hd_pos : 0 < genIndex d.val := genIndex_pos d
  have hd_le : genIndex d.val ≤ N₁ := (hB.near p₀ hp₀).genIndex_M_mul_leadingMinor_le j
  -- The three rounds, with each index replaced by its own bound.
  grw [hB.encard_le_of_le_termLattice (d := d) h_cellRank hZ hy h_rank h_le_classLattice
    h_le_termLattice (hd := rfl), h_disc_sq, hd_le]
  simp (disch := positivity) only [← ofReal_mul]
  simp only [N, N₁, ← pow_mul, ← pow_add]
  exact le_of_eq (by ring_nf)

/-- The exponent of the count of the frames over a lattice of corank `l`, with `n = ϱ + 1`, is at
most `2000 n³ (l + 1)`. -/
lemma count_exponent_le (ϱ l : ℕ) :
    2 + 270 * (ϱ + 1) ^ 3 + (274 * (ϱ + 1) ^ 3 + 2 * 376 * (ϱ + 1) ^ 2 * ϱ +
      (270 * (ϱ + 1) ^ 2 + 46) * (l * (ϱ + 1)) + (270 * (ϱ + 1) ^ 2 + 46) * (ϱ + 1)) ≤
      2000 * (ϱ + 1) ^ 3 * (l + 1) := by
  set n := ϱ + 1 with hn
  have h1 : 1 ≤ n := by omega
  have hϱ : ϱ ≤ n := by omega
  have hn3 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have h13 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ h1
  have e1 : 2 * 376 * n ^ 2 * ϱ ≤ 752 * n ^ 3 := by
    rw [pow_succ n 2]; nlinarith [Nat.zero_le (n ^ 2)]
  have e0 : (270 * n ^ 2 + 46) * n ≤ 316 * n ^ 3 := by
    have : n ^ 2 * n = n ^ 3 := by ring
    nlinarith
  have e2 : (270 * n ^ 2 + 46) * (l * n) ≤ 316 * n ^ 3 * l := by
    calc (270 * n ^ 2 + 46) * (l * n) = ((270 * n ^ 2 + 46) * n) * l := by ring
      _ ≤ 316 * n ^ 3 * l := Nat.mul_le_mul_right _ e0
  have e4 : 2000 * n ^ 3 * (l + 1) = 2000 * n ^ 3 * l + 2000 * n ^ 3 := by ring
  rw [e4]
  nlinarith [e1, e2, e0, h13]

/-- **Frames over a lattice.** Let `L ⊆ Λ ∩ X₀` be a lattice of corank `l` and discriminant at most
`b ^ (376 n² f)`, and `B` a frame set for the class `c`: near terms `(c', γ)` with `γ` over some block
`(c, s, c')` (that is, `h_c⁻¹ γ h_c'` is integral with reduction `s`), whose frames are different
modulo moves. Suppose that each term has a cell rank `j` and that `L ⊆ L_γ^M`. Then `B` has at most
`b ^ (2000 n³ (l + 1) f)` elements. Here `L_γ^M` is the lattice of the `v ∈ Λ ∩ X₀` such that some
vector of `v + M (Λ ∩ X)` is orthogonal to the frame of `γ`, where `Λ` is the lattice of `c`, `X`
the isotropic and `X₀` the anisotropic space; `b = S.b` is the size parameter, `n` the length of the
frame and `f` the number of infinite places. -/
theorem IsFrameSet.encard_le (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j p.2)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c) (h_disc : discriminant r L ≤ S.discriminantBound)
    (h_le_termLattice : ∀ p ∈ B, L ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 3 * (l + 1) * numInfPlaces E)) := by
  -- Fix the cell rank and the matrix of products; then sort in three rounds.
  have hb : 1 ≤ S.b := S.one_le_b
  obtain ⟨y, a, hy, rfl⟩ : ∃ (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
      HasLeftInv y ∧ colLattice (Ô E) (finAdeleMatrix y * a.val) = L := hL
  choose! rankOf h_rankOf using h_cellRank
  have h_ranks : (Set.range fun p : B ↦ rankOf p).encard ≤
      ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) := by
    grw [Set.encard_le_card, ← varrho_add_two_le_b_pow, ofReal_natCast]
    simp
  let count : ℝ≥0∞ := ENNReal.ofReal (S.b ^ ((274 * 𝔰.n ^ 3 + 2 * 376 * 𝔰.n ^ 2 * 𝔰.ϱ +
    (270 * 𝔰.n ^ 2 + 46) * (l * 𝔰.n) + (270 * 𝔰.n ^ 2 + 46) * 𝔰.n) * numInfPlaces E))
  have h_one_rank (j : Fin (𝔰.ϱ + 2)) (D : Set (S.Classes × S.G E)) (hD : D ⊆ B)
      (h_cellRank : ∀ p ∈ D, S.HasCellRank j p.2) :
      D.encard ≤ ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) * count := by
    refine encard_le_of_encard_range_le (fun p : D ↦ S.frameProducts p.val.2)
      (hB.mono hD).encard_range_frameProducts_le
      (R := fun p q ↦ S.frameProducts p.2 = S.frameProducts q.2) (fun _ _ h ↦ h) ?_
    intro C hC p₀ hp₀ hZ
    exact (hB.mono (hC.trans hD)).encard_le_of_frameProducts_eq
      (fun p hp ↦ h_cellRank p (hC hp)) hp₀ (fun p hp ↦ hZ p hp p₀ hp₀) hy h_rank
      h_le_classLattice h_disc fun p hp ↦ h_le_termLattice p (hD (hC hp))
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) *
          (ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) * count) := by
        refine encard_le_of_encard_range_le (fun p : B ↦ rankOf p) h_ranks
          (R := fun p q ↦ rankOf p = rankOf q) (fun _ _ h ↦ h) ?_
        intro D hD p₀ hp₀ h_same
        refine h_one_rank (rankOf p₀) D hD fun p hp ↦ ?_
        rw [← h_same p hp p₀ hp₀]
        exact h_rankOf p (hD hp)
    _ = ENNReal.ofReal (S.b ^ ((2 + 270 * 𝔰.n ^ 3 + (274 * 𝔰.n ^ 3 + 2 * 376 * 𝔰.n ^ 2 * 𝔰.ϱ +
          (270 * 𝔰.n ^ 2 + 46) * (l * 𝔰.n) + (270 * 𝔰.n ^ 2 + 46) * 𝔰.n)) *
            numInfPlaces E)) := by
        simp (disch := positivity) only [count, ← ofReal_mul, ← pow_add]
        ring_nf
    _ ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 3 * (l + 1) * numInfPlaces E)) :=
        ofReal_le_ofReal (pow_le_pow_right₀ hb (Nat.mul_le_mul_right _
          (count_exponent_le 𝔰.ϱ l)))

end Rounds

/-- Let `E` be a CM field with a primitive 5040-th root of unity and `S` admissible filling data
over `E`, of level `M = p₀ p₁` (`S.M`) and size parameter `b = S.b`. Let `Λ` be the lattice of the
class `c`, `X₀` the anisotropic space (of dimension `𝔰.k`), `X` the isotropic space, `n` the length
of the frame and `f` the number of infinite places. Let `L ⊆ Λ ∩ X₀` be a lattice of rank `r`, with
`r + l = 𝔰.k`, and discriminant at most `b ^ (376 n² f)`. Then at most `b ^ (2000 n³ (l + 1) f)` pairs
`p = (c', γ)` with `S.IsNearTermAt c t p` have `L ⊆ S.termLattice c c' γ`. The condition
`S.IsNearTermAt c t p` says three things. First, `γ` is a near term from `c'` to `c` and is the
representative picked in its double coset. Second, `γ` has some cell rank `j`: from the index `j`
on, the flags of the standard frame and of `γ`'s frame share vectors, and the leading minor of order
`j` of their matrix of products is nonzero. Third, `γ` has label `t`, the position of its reduction
in its coset of `S.reducedImage besselS`, the image in `S.ResidueGL` of the integral points of the
Bessel group. -/
theorem encard_setOf_isNearTermAt_and_le_termLattice_le {c : S.Classes} {r l : ℕ}
    (t : S.reducedImage besselS)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r L ≤ S.discriminantBound) :
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}.encard ≤
      ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 3 * (l + 1) * numInfPlaces E)) := by
  let B : Set (S.Classes × S.G E) :=
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}
  have h_near : ∀ p ∈ B, S.IsNear p.2 := by
    rintro p ⟨⟨⟨⟨h_near, -⟩, -⟩, -⟩, -⟩
    exact h_near
  have h_over : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := by
    rintro p ⟨⟨-, s, h_over, -⟩, -⟩
    exact ⟨s, h_over⟩
  have h_cellRank : ∀ p ∈ B, ∃ i : Fin (𝔰.ϱ + 2), S.HasCellRank i p.2 := by
    rintro p ⟨⟨⟨-, h_cellRank⟩, -⟩, -⟩
    exact h_cellRank
  -- Terms of one label are determined by their frames modulo moves.
  have h_frames : S.IsFrameSet c B :=
    ⟨h_near, h_over, fun p hp q hq u hu u' hu' ↦ hp.1.eq_of_frameImage_eq hu hu' hq.1⟩
  exact h_frames.encard_le h_cellRank h_rank hL h_le_classLattice h_disc fun p hp ↦ hp.2

end New.Filling
