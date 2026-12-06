module

public import Strip.New.Strip.Cover.LiftCell2
public import Strip.New.Strip.Cover.LetterEigen

set_option autoImplicit false

/-! # The support pattern of `parabLetter`

Block structure of the Bessel index: `e` (0), `x` (1), `z` (2), `e*` (3). The Levi matrix is
block-diagonal, `colLie` lives in the blocks `(e,z)`, `(z,e*)`, `(e,e*)`, and `leviLie A` in
`(e,e)`, `(e*,e*)`.
-/

@[expose] public section

noncomputable section

open Matrix Fintype Norms.L2Operator

namespace New.RealPlace

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-- The block of a Bessel index: `e ↦ 0`, `x ↦ 1`, `z ↦ 2`, `e* ↦ 3`. -/
def blk : 𝔰.BesselIndex → Fin 4
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (Sum.inl _)) => 1
  | Sum.inr (Sum.inl (Sum.inr _)) => 2
  | Sum.inr (Sum.inr _) => 3

/-- Block-diagonal matrices. -/
def BlockDiag (M : 𝕄) : Prop := ∀ a b, blk a ≠ blk b → M a b = 0

/-- Entry pattern of an inclusion sandwich. -/
lemma inclMatrix_sandwich_apply_eq_zero {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    [DecidableEq p] (u : m → 𝔰.BesselIndex) (v : p → 𝔰.BesselIndex) (A : Matrix m p ℂ)
    {a b : 𝔰.BesselIndex} (h : a ∉ Set.range u ∨ b ∉ Set.range v) :
    (inclMatrix ℂ u * A * (inclMatrix ℂ v)ᴴ) a b = 0 := by
  simp only [Set.mem_range, not_exists] at h
  rcases h with h | h
  · simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, fun x ↦ Ne.symm (h x)]
  · simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, h]

lemma leviMatrix_blockDiag (α : GL (Fin 𝔰.ϱ) ℂ) : BlockDiag (leviMatrix α) := by
  intro a b hab
  unfold leviMatrix
  simp only [Matrix.add_apply]
  have h1 : (1 : 𝕄) a b = 0 := by
    rw [Matrix.one_apply_ne]; rintro rfl; exact hab rfl
  have h2 : (𝔰.isotropicCols * ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) - 1) * 𝔰.isotropicColsᴴ : 𝕄)
      a b = 0 := by
    apply inclMatrix_sandwich_apply_eq_zero
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨⟨k, rfl⟩, ⟨m, rfl⟩⟩ := hc
    exact hab rfl
  have h3 : (𝔰.dualCols * (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ - 1) *
      𝔰.dualColsᴴ : 𝕄) a b = 0 := by
    apply inclMatrix_sandwich_apply_eq_zero
    by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨⟨k, rfl⟩, ⟨m, rfl⟩⟩ := hc
    exact hab rfl
  rw [h1, h2, h3]; simp


/-- The `(I, J)` block of a matrix. -/
def blockPart (I J : Fin 4) (X : 𝕄) : 𝕄 :=
  Matrix.of fun u v ↦ if blk u = I ∧ blk v = J then X u v else 0

/-- The diagonal projection onto block `I`. -/
def blockProj (I : Fin 4) : 𝕄 := diagonal fun u ↦ if blk u = I then 1 else 0

lemma blockPart_eq (I J : Fin 4) (X : 𝕄) : blockPart I J X = blockProj I * X * blockProj J := by
  ext u v
  simp only [blockPart, blockProj, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> simp_all

lemma norm_blockProj_le (I : Fin 4) : ‖(blockProj I : 𝕄)‖ ≤ 1 := by
  have hP : (blockProj I : 𝕄)ᴴ * blockProj I = blockProj I := by
    simp only [blockProj, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1; funext u; split_ifs <;> simp_all
  have h : ‖(blockProj I : 𝕄)‖ * ‖(blockProj I : 𝕄)‖ = ‖(blockProj I : 𝕄)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hP]
  rcases (norm_nonneg (blockProj I : 𝕄)).eq_or_lt with h0 | h0
  · rw [← h0]; norm_num
  · nlinarith

lemma norm_blockPart_le (I J : Fin 4) (X : 𝕄) : ‖blockPart I J X‖ ≤ ‖X‖ := by
  rw [blockPart_eq]
  grw [l2_opNorm_mul, l2_opNorm_mul, norm_blockProj_le, norm_blockProj_le]
  simp

lemma blockPart_add (I J : Fin 4) (X Y : 𝕄) :
    blockPart I J (X + Y) = blockPart I J X + blockPart I J Y := by
  ext u v; simp only [blockPart, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma blockPart_smul (I J : Fin 4) (c : ℂ) (X : 𝕄) :
    blockPart I J (c • X) = c • blockPart I J X := by
  ext u v; simp only [blockPart, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

/-- Conjugation by block-diagonal matrices only sees the `(blk a, blk b)` block. -/
lemma blockDiag_conj_apply {L' L : 𝕄} (h' : BlockDiag L') (h : BlockDiag L) (X : 𝕄)
    (a b : 𝔰.BesselIndex) :
    (L' * X * L) a b = (L' * blockPart (blk a) (blk b) X * L) a b := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : blk a = blk u
  · by_cases hv : blk v = blk b
    · simp [blockPart, hu, hv]
    · simp [h v b hv]
  · simp [h' a u hu]

/-- A sandwich `incl u · A · incl vᴴ` has no `(I, J)` block unless `u` meets `I` and `v` meets `J`. -/
lemma blockPart_sandwich_eq_zero {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    [DecidableEq p] (u : m → 𝔰.BesselIndex) (v : p → 𝔰.BesselIndex) (A : Matrix m p ℂ)
    {I J : Fin 4} (h : (∀ x, blk (u x) ≠ I) ∨ (∀ y, blk (v y) ≠ J)) :
    blockPart I J (inclMatrix ℂ u * A * (inclMatrix ℂ v)ᴴ) = 0 := by
  ext a b
  simp only [blockPart, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with hab
  · apply inclMatrix_sandwich_apply_eq_zero
    rcases h with h | h
    · left; rintro ⟨x, rfl⟩; exact h x hab.1
    · right; rintro ⟨y, rfl⟩; exact h y hab.2
  · rfl

lemma blockPart_sub (I J : Fin 4) (X Y : 𝕄) :
    blockPart I J (X - Y) = blockPart I J X - blockPart I J Y := by
  ext u v; simp only [blockPart, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma colP_eq_sandwich (β : Fin 𝔰.ϱ → ℂ) :
    colP β = inclMatrix ℂ (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex) * colVec β *
      (inclMatrix ℂ fun _ : Unit ↦ 𝔰.z)ᴴ := rfl

lemma colQ_conj_eq_sandwich (β : Fin 𝔰.ϱ → ℂ) :
    (colQ β)ᴴ = inclMatrix ℂ (fun _ : Unit ↦ 𝔰.z) * (colVec β)ᴴ *
      (inclMatrix ℂ (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex))ᴴ := by
  simp only [colQ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma colP_mul_colQ_conj_eq_sandwich (β β' : Fin 𝔰.ϱ → ℂ) :
    colP β * (colQ β')ᴴ = inclMatrix ℂ (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex) *
      (colVec β * ((inclMatrix ℂ fun _ : Unit ↦ 𝔰.z)ᴴ * inclMatrix ℂ fun _ : Unit ↦ 𝔰.z) *
        (colVec β')ᴴ) * (inclMatrix ℂ (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex))ᴴ := by
  rw [colP_eq_sandwich, colQ_conj_eq_sandwich]
  simp only [Matrix.mul_assoc]

/-- **The block pattern of `colLie`**: only `(e,z)`, `(z,e*)`, `(e,e*)`. -/
lemma blockPart_colLie_eq_zero (β β' : Fin 𝔰.ϱ → ℂ) {I J : Fin 4}
    (h : ¬ ((I = 0 ∧ J = 2) ∨ (I = 2 ∧ J = 3) ∨ (I = 0 ∧ J = 3))) :
    blockPart I J (colLie β β') = 0 := by
  unfold colLie
  rw [blockPart_add, blockPart_add, blockPart_smul, blockPart_sub,
    colP_mul_colQ_conj_eq_sandwich, colP_mul_colQ_conj_eq_sandwich, colP_eq_sandwich,
    colQ_conj_eq_sandwich]
  have e1 : blockPart I J (inclMatrix ℂ (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex) * colVec β' *
      (inclMatrix ℂ fun _ : Unit ↦ 𝔰.z)ᴴ) = 0 := by
    apply blockPart_sandwich_eq_zero
    by_cases hI : I = 0
    · right; intro _ hJ; exact h (Or.inl ⟨hI, hJ.symm⟩)
    · left; intro _ hI'; exact hI hI'.symm
  have e2 : blockPart I J (inclMatrix ℂ (fun _ : Unit ↦ 𝔰.z) * (colVec β')ᴴ *
      (inclMatrix ℂ (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex))ᴴ) = 0 := by
    apply blockPart_sandwich_eq_zero
    by_cases hI : I = 2
    · right; intro _ hJ; exact h (Or.inr (Or.inl ⟨hI, hJ.symm⟩))
    · left; intro _ hI'; exact hI hI'.symm
  have e3 : ∀ A : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ,
      blockPart I J (inclMatrix ℂ (Sum.inl : Fin 𝔰.ϱ → 𝔰.BesselIndex) * A *
        (inclMatrix ℂ (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex))ᴴ) = 0 := by
    intro A
    apply blockPart_sandwich_eq_zero
    by_cases hI : I = 0
    · right; intro _ hJ; exact h (Or.inr (Or.inr ⟨hI, hJ.symm⟩))
    · left; intro _ hI'; exact hI hI'.symm
  rw [e1, e2, e3, e3]; simp

lemma blockPart_colP_eq_zero (β : Fin 𝔰.ϱ → ℂ) {I J : Fin 4} (h : I ≠ 0 ∨ J ≠ 2) :
    blockPart I J (colP β) = 0 := by
  rw [colP_eq_sandwich]; apply blockPart_sandwich_eq_zero
  rcases h with h | h
  · left; intro _ h'; exact h h'.symm
  · right; intro _ h'; exact h h'.symm

lemma blockPart_colQ_conj_eq_zero (β : Fin 𝔰.ϱ → ℂ) {I J : Fin 4} (h : I ≠ 2 ∨ J ≠ 3) :
    blockPart I J (colQ β)ᴴ = 0 := by
  rw [colQ_conj_eq_sandwich]; apply blockPart_sandwich_eq_zero
  rcases h with h | h
  · left; intro _ h'; exact h h'.symm
  · right; intro _ h'; exact h h'.symm

lemma blockPart_colPQ_eq_zero (β β' : Fin 𝔰.ϱ → ℂ) {I J : Fin 4} (h : I ≠ 0 ∨ J ≠ 3) :
    blockPart I J (colP β * (colQ β')ᴴ) = 0 := by
  rw [colP_mul_colQ_conj_eq_sandwich]; apply blockPart_sandwich_eq_zero
  rcases h with h | h
  · left; intro _ h'; exact h h'.symm
  · right; intro _ h'; exact h h'.symm

lemma norm_colPQ_le (β β' : Fin 𝔰.ϱ → ℂ) :
    ‖colP β * (colQ β')ᴴ‖ ≤ ‖colVec β‖ * ‖colVec β'‖ := by
  grw [l2_opNorm_mul, l2_opNorm_conjTranspose, norm_colP_le, norm_colQ_le]

/-- **The block norm of `colLie`**: for `‖β‖ ≤ 1` every block has norm `≤ ‖β′‖`. -/
lemma norm_blockPart_colLie_le (β β' : Fin 𝔰.ϱ → ℂ) (hβ : ‖colVec β‖ ≤ 1) (I J : Fin 4) :
    ‖blockPart I J (colLie β β')‖ ≤ ‖colVec β'‖ := by
  unfold colLie
  rw [blockPart_add, blockPart_add, blockPart_smul, blockPart_sub]
  have hP := (norm_blockPart_le I J _).trans (norm_colP_le β')
  have hQ : ‖blockPart I J (colQ β')ᴴ‖ ≤ ‖colVec β'‖ := by
    refine (norm_blockPart_le I J _).trans ?_
    rw [l2_opNorm_conjTranspose]; exact norm_colQ_le β'
  have h0 := norm_nonneg (colVec β')
  have hb0 := norm_nonneg (colVec β)
  have hR : ‖(2⁻¹ : ℂ) • (blockPart I J (colP β' * (colQ β)ᴴ) -
      blockPart I J (colP β * (colQ β')ᴴ))‖ ≤ ‖colVec β'‖ := by
    rw [norm_smul]
    grw [norm_sub_le, norm_blockPart_le, norm_blockPart_le, norm_colPQ_le, norm_colPQ_le]
    have : ‖colVec β'‖ * ‖colVec β‖ ≤ ‖colVec β'‖ := by nlinarith
    simp only [norm_inv, Complex.norm_ofNat]
    nlinarith
  by_cases hI : I = 0
  · rw [blockPart_colQ_conj_eq_zero β' (Or.inl (by rw [hI]; decide)), add_zero]
    by_cases hJ : J = 2
    · rw [blockPart_colPQ_eq_zero _ _ (Or.inr (by rw [hJ]; decide)),
        blockPart_colPQ_eq_zero _ _ (Or.inr (by rw [hJ]; decide))]
      simpa using hP
    · rw [blockPart_colP_eq_zero β' (Or.inr hJ), zero_add]; exact hR
  · rw [blockPart_colP_eq_zero β' (Or.inl hI), blockPart_colPQ_eq_zero _ _ (Or.inl hI),
      blockPart_colPQ_eq_zero _ _ (Or.inl hI)]
    simpa using hQ

/-- Entries of an injective inclusion sandwich. -/
lemma inclMatrix_sandwich_apply {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    [DecidableEq p] {u : m → 𝔰.BesselIndex} {v : p → 𝔰.BesselIndex} (hu : Function.Injective u)
    (hv : Function.Injective v) (A : Matrix m p ℂ) (k : m) (l : p) :
    (inclMatrix ℂ u * A * (inclMatrix ℂ v)ᴴ) (u k) (v l) = A k l := by
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, hu.eq_iff, hv.eq_iff]

lemma eStar_injective : Function.Injective (eStar : Fin 𝔰.ϱ → 𝔰.BesselIndex) :=
  fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)

/-- **The support of `leviLie A`**: `(e_k, e_m) ↦ A_{km}`, `(e*_m, e*_k) ↦ −conj A_{km}`, else `0`. -/
lemma leviLie_apply_ne_zero (A : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) {a b : 𝔰.BesselIndex}
    (h : leviLie A a b ≠ 0) :
    (∃ k m, a = Sum.inl k ∧ b = Sum.inl m ∧ A k m ≠ 0) ∨
      (∃ k m, a = eStar m ∧ b = eStar k ∧ A k m ≠ 0) := by
  unfold leviLie at h
  rw [Matrix.sub_apply] at h
  rcases a with k | ((_ | _) | m) <;> rcases b with k' | ((_ | _) | m')
  all_goals first
    | (exfalso; simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply] at h; done)
    | (left; refine ⟨k, k', rfl, rfl, ?_⟩
       rw [inclMatrix_sandwich_apply_eq_zero (u := eStar) _ _ (Or.inl (by
         rintro ⟨x, hx⟩; cases hx)), sub_zero,
         inclMatrix_sandwich_apply Sum.inl_injective Sum.inl_injective] at h
       exact h)
    | (right; refine ⟨m', m, rfl, rfl, ?_⟩
       rw [inclMatrix_sandwich_apply_eq_zero (u := Sum.inl) _ _ (Or.inl (by
         rintro ⟨x, hx⟩; cases hx)), zero_sub, neg_ne_zero,
         inclMatrix_sandwich_apply eStar_injective eStar_injective, conjTranspose_apply,
         star_ne_zero] at h
       exact h)

local notation "𝕃" => Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ

/-- On a small chart, `‖α⁻¹ − 1‖ ≤ δ/(1−δ)` and `‖α⁻¹‖ ≤ 1/(1−δ)`. -/
lemma norm_GL_inv_le {α : GL (Fin 𝔰.ϱ) ℂ} {δ : ℝ} (h : ‖(α : 𝕃) - 1‖ ≤ δ) (hδ : δ < 1) :
    ‖((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃)‖ ≤ 1 / (1 - δ) ∧
      ‖((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃) - 1‖ ≤ δ / (1 - δ) := by
  set X : 𝕃 := ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃)
  set B : 𝕃 := (α : 𝕃) - 1
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h
  have hXB : X - 1 = -(X * B) := by
    have := GL_inv_mul α
    simp only [B, Matrix.mul_sub, Matrix.mul_one]; rw [this]; abel
  have hX : ‖X‖ ≤ 1 + ‖X‖ * δ := by
    calc ‖X‖ = ‖1 + (X - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : 𝕃)‖ + ‖X * B‖ := by rw [hXB]; grw [norm_add_le, norm_neg]
      _ ≤ 1 + ‖X‖ * δ := by grw [norm_one_fin_le, l2_opNorm_mul, h]
  have hX' : ‖X‖ ≤ 1 / (1 - δ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  refine ⟨hX', ?_⟩
  rw [hXB, norm_neg]
  grw [l2_opNorm_mul, hX', h]
  rw [div_mul_eq_mul_div, one_mul]

/-- `‖ℓ(α)⁻¹‖ ≤ 4/3` and `‖ℓ(α)‖ ≤ 4/3` when `‖α − 1‖ ≤ 1/8`. -/
lemma norm_leviMatrix_inv_le {α : GL (Fin 𝔰.ϱ) ℂ} (h : ‖(α : 𝕃) - 1‖ ≤ 1 / 8) :
    ‖leviMatrix α⁻¹‖ ≤ 4 / 3 := by
  have hi := (norm_GL_inv_le h (by norm_num)).2
  refine (norm_leviMatrix_le α⁻¹).trans ?_
  rw [inv_inv]
  have : (1 / 8 : ℝ) / (1 - 1 / 8) = 1 / 7 := by norm_num
  rw [this] at hi
  linarith

lemma norm_leviMatrix_le_of_small {α : GL (Fin 𝔰.ϱ) ℂ} (h : ‖(α : 𝕃) - 1‖ ≤ 1 / 8) :
    ‖leviMatrix α‖ ≤ 4 / 3 :=
  (norm_leviMatrix_of_le h (by norm_num)).trans (by norm_num)

/-! ### The coordinate directions -/

lemma frameCoordEquiv_single_apply_ne_zero (d : 𝔰.FrameCoord) {a b : Fin (𝔰.ϱ + 1)}
    (h : frameCoordEquiv 𝔰 (Pi.single d 1) a b ≠ 0) : d.2 = (a, b) := by
  rw [frameCoordEquiv_apply] at h
  by_contra hd
  apply h
  have h0 : (Pi.single d (1 : ℝ) : 𝔰.FrameCoord → ℝ) (0, a, b) = 0 :=
    Pi.single_eq_of_ne (fun e ↦ hd (by rw [← e])) _
  have h1 : (Pi.single d (1 : ℝ) : 𝔰.FrameCoord → ℝ) (1, a, b) = 0 :=
    Pi.single_eq_of_ne (fun e ↦ hd (by rw [← e])) _
  rw [h0, h1]; simp

lemma blockCLM_single_ne_zero (d : 𝔰.FrameCoord) {k m : Fin 𝔰.ϱ}
    (h : blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) k m ≠ 0) :
    d.2 = (Fin.castSucc k, Fin.castSucc m) :=
  frameCoordEquiv_single_apply_ne_zero d h

lemma columnCLM_single_ne_zero (d : 𝔰.FrameCoord) {k : Fin 𝔰.ϱ}
    (h : columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) k ≠ 0) :
    d.2 = (Fin.castSucc k, Fin.last 𝔰.ϱ) :=
  frameCoordEquiv_single_apply_ne_zero d h

lemma blockCLM_single_eq_zero_of_col {d : 𝔰.FrameCoord} (hd : d.2.2 = Fin.last 𝔰.ϱ) :
    blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) = 0 := by
  ext k m
  by_contra h
  have := congrArg Prod.snd (blockCLM_single_ne_zero d h)
  rw [hd] at this; exact Fin.castSucc_ne_last m this.symm

lemma blockCLM_single_eq_zero_of_row {d : 𝔰.FrameCoord} (hd : d.2.1 = Fin.last 𝔰.ϱ) :
    blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) = 0 := by
  ext k m
  by_contra h
  have := congrArg Prod.fst (blockCLM_single_ne_zero d h)
  rw [hd] at this; exact Fin.castSucc_ne_last k this.symm

lemma columnCLM_single_eq_zero_of_row {d : 𝔰.FrameCoord} (hd : d.2.1 = Fin.last 𝔰.ϱ) :
    columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) = 0 := by
  funext k
  by_contra h
  have := congrArg Prod.fst (columnCLM_single_ne_zero d h)
  rw [hd] at this; exact Fin.castSucc_ne_last k this.symm

lemma columnCLM_single_eq_zero_of_col {d : 𝔰.FrameCoord} (hd : d.2.2 ≠ Fin.last 𝔰.ϱ) :
    columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) = 0 := by
  funext k
  by_contra h
  exact hd (congrArg Prod.snd (columnCLM_single_ne_zero d h))

lemma entrySum_single_le (d : 𝔰.FrameCoord) : entrySum (Pi.single d (1 : ℝ)) ≤ 1 := by
  refine (entrySum_le _).trans (le_of_eq ?_)
  rw [Finset.sum_eq_single d (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

/-! ### The letter bound `ξ` and `ξ_ge` -/

open New.Strip34.Cover

/-- **The letter bound** : `0` on the last row; on an α-coordinate with eigen-index `i`,
`3` on `(e_k, e_i)` and `(e*_i, e*_k)`; on a β-coordinate, `2` on `(e,z)`, `(z,e*)`, `(e,e*)`. -/
def letterXi (d : 𝔰.FrameCoord) (d' c : 𝔰.BesselIndex) : ℝ :=
  if lastRow 𝔰 d then 0 else
    (letterIdx d).elim (2 * (isE d' * isZ c + isZ d' * isEStar c + isE d' * isEStar c))
      fun i ↦ 3 * ((if c = Sum.inl i then isE d' else 0) +
        (if d' = eStar i then isEStar c else 0))

lemma letterXi_nonneg (d : 𝔰.FrameCoord) (d' c : 𝔰.BesselIndex) : 0 ≤ letterXi d d' c := by
  unfold letterXi
  have := isE_nonneg d'; have := isZ_nonneg c; have := isZ_nonneg d'; have := isEStar_nonneg c
  split_ifs
  · exact le_rfl
  · rcases letterIdx d with _ | i
    · simp only [Option.elim]; positivity
    · simp only [Option.elim]; split_ifs <;> positivity

lemma stdα_sub_one_le {y : 𝔰.FrameCoord → ℝ} (hy : entrySum y ≤ 1 / 8) :
    ‖(stdα y : 𝕃) - 1‖ ≤ 1 / 8 := by
  rw [stdα_eq hy, map_add, blockCLM_one, add_sub_cancel_left]
  exact (norm_blockCLM_le y).trans hy

lemma val_leviElement_inv (α : GL (Fin 𝔰.ϱ) ℂ) :
    (((leviElement α)⁻¹ : 𝔰.G₁) : 𝕄) = leviMatrix α⁻¹ := by
  rw [leviElement_inv]; rfl

/-- **`ξ_ge`** for the standard chart on `entrySum y ≤ 1/8`. -/
theorem norm_parabLetter_le_letterXi (d : 𝔰.FrameCoord) {y : 𝔰.FrameCoord → ℝ}
    (hy : entrySum y ≤ 1 / 8) (d' c : 𝔰.BesselIndex) :
    ‖parabLetter (stdα y) (stdβ y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
      (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c‖ ≤ letterXi d d' c := by
  have hα := stdα_sub_one_le hy
  have hβ : ‖colVec (stdβ y)‖ ≤ 1 := (norm_colVec_columnCLM_le y).trans (by linarith)
  have hβ' : ‖colVec (columnCLM (frameCoordEquiv 𝔰 (Pi.single d (1 : ℝ))))‖ ≤ 1 :=
    (norm_colVec_columnCLM_le _).trans (entrySum_single_le d)
  have hE : ‖blockCLM (frameCoordEquiv 𝔰 (Pi.single d (1 : ℝ)))‖ ≤ 1 :=
    (norm_blockCLM_le _).trans (entrySum_single_le d)
  have hcv0 : colVec (0 : Fin 𝔰.ϱ → ℂ) = 0 := by ext; simp [colVec]
  have hcl0 : ∀ β : Fin 𝔰.ϱ → ℂ, colLie β 0 = 0 := fun β ↦ by
    simp [colLie, colP, colQ, hcv0]
  by_cases hlast : lastRow 𝔰 d
  · rw [columnCLM_single_eq_zero_of_row hlast, blockCLM_single_eq_zero_of_row hlast,
      parabLetter_zero]
    unfold letterXi; rw [if_pos hlast]; simp
  have hrow : d.2.1 ≠ Fin.last 𝔰.ϱ := hlast
  by_cases hcol : d.2.2 = Fin.last 𝔰.ϱ
  · -- β-coordinate
    have hidx : letterIdx d = none := by simp [letterIdx, hcol]
    rw [blockCLM_single_eq_zero_of_col hcol]
    unfold parabLetter
    simp only [Matrix.mul_zero, add_zero, val_leviElement_inv, val_leviElement]
    have hl0 : leviLie (0 : 𝕃) = (0 : 𝕄) := by simp [leviLie]
    rw [hl0, add_zero, blockDiag_conj_apply (leviMatrix_blockDiag _) (leviMatrix_blockDiag _)]
    set X := colLie (stdβ y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d (1 : ℝ))))
    have hbound : ‖(leviMatrix (stdα y)⁻¹ * blockPart (blk d') (blk c) X * leviMatrix (stdα y))
        d' c‖ ≤ 2 := by
      refine (norm_apply_le_l2_opNorm _ _ _).trans ?_
      grw [l2_opNorm_mul, l2_opNorm_mul, norm_leviMatrix_inv_le hα,
        norm_leviMatrix_le_of_small hα, norm_blockPart_colLie_le _ _ hβ, hβ']
      norm_num
    have hval : letterXi d d' c = 2 * (isE d' * isZ c + isZ d' * isEStar c + isE d' * isEStar c) := by
      unfold letterXi; rw [if_neg hlast, hidx]; rfl
    rw [hval]
    by_cases hp : (blk d' = 0 ∧ blk c = 2) ∨ (blk d' = 2 ∧ blk c = 3) ∨ (blk d' = 0 ∧ blk c = 3)
    · refine hbound.trans (le_of_eq ?_)
      rcases d' with _ | ((_ | _) | _) <;> rcases c with _ | ((_ | _) | _) <;>
        simp [blk, isE, isZ, isEStar] at hp ⊢
    · rw [blockPart_colLie_eq_zero _ _ hp]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, norm_zero]
      have := isE_nonneg d'; have := isZ_nonneg c; have := isZ_nonneg d'
      have := isEStar_nonneg c
      positivity
  · -- α-coordinate
    obtain ⟨i, hidx⟩ : ∃ i, letterIdx d = some i :=
      ⟨d.2.2.castPred hcol, by simp [letterIdx, hrow, hcol]⟩
    have hci := letterIdx_col_eq hidx
    rw [columnCLM_single_eq_zero_of_col hcol]
    unfold parabLetter
    rw [hcl0, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    set A : 𝕃 := ((stdα y)⁻¹ : GL (Fin 𝔰.ϱ) ℂ).val *
      blockCLM (frameCoordEquiv 𝔰 (Pi.single d (1 : ℝ)))
    have hval : letterXi d d' c = 3 * ((if c = Sum.inl i then isE d' else 0) +
        (if d' = eStar i then isEStar c else 0)) := by
      unfold letterXi; rw [if_neg hlast, hidx]; rfl
    rw [hval]
    have hA : ∀ k m, A k m ≠ 0 → m = i := by
      intro k m h
      simp only [A, Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hE := blockCLM_single_ne_zero d (right_ne_zero_of_mul hl)
      have := congrArg Prod.snd hE
      rw [hci] at this
      exact (Fin.castSucc_injective _ this).symm
    have hbound : ‖leviLie A d' c‖ ≤ 3 := by
      refine (norm_apply_le_l2_opNorm _ _ _).trans ((norm_leviLie_le A).trans ?_)
      have hinv := (norm_GL_inv_le hα (by norm_num)).1
      have : ‖A‖ ≤ 1 / (1 - 1 / 8) * 1 := by
        grw [l2_opNorm_mul, hinv, hE]
      norm_num at this ⊢; linarith
    by_cases h0 : leviLie A d' c = 0
    · rw [h0, norm_zero]
      have := isE_nonneg d'; have := isEStar_nonneg c
      positivity
    rcases leviLie_apply_ne_zero A h0 with ⟨k, m, rfl, rfl, hkm⟩ | ⟨k, m, rfl, rfl, hkm⟩
    · rw [hA k m hkm] at hbound ⊢
      simpa [isE] using hbound
    · rw [hA k m hkm] at hbound ⊢
      have : (Sum.inl i : 𝔰.BesselIndex) ≠ eStar k := Sum.inl_ne_inr
      simpa [isEStar, eStar] using hbound

lemma sum_isZ : ∑ c : 𝔰.BesselIndex, isZ c = 1 := by
  simp [Fintype.sum_sum_type, isZ]

/-- **`xξ_budget`** for `letterXi` with the eigen-index `letterIdx`. -/
theorem letterXi_budget {ρ RA : ℝ} (hρ : 1 ≤ ρ) {lam : Fin 𝔰.ϱ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (d : 𝔰.FrameCoord) (hd : ¬ lastRow 𝔰 d) :
    ∑ d', ∑ c, letterXi d d' c ^ 2 * colEnvSq ρ RA lam d' * rowEnvSq ρ RA lam c ≤
      letterBudgetConst 𝔰 ρ * eigenWeight lam letterIdx d := by
  rcases hidx : letterIdx d with _ | i
  · have hval : ∀ d' c, letterXi d d' c =
        2 * (isE d' * isZ c + isZ d' * isEStar c + isE d' * isEStar c) := by
      intro d' c; unfold letterXi; rw [if_neg hd, hidx]; rfl
    have h := xξ_budget_beta (ρ := ρ) (RA := RA) (lam := lam) (letterXi d) (B := 2)
      (fun d' c ↦ letterXi_nonneg d d' c)
      (fun d' c ↦ by
        rw [hval]
        rcases d' with _ | ((_ | _) | _) <;> rcases c with _ | ((_ | _) | _) <;>
          simp [isE, isZ, isEStar])
      (fun d' c h0 ↦ by
        rw [hval] at h0
        rcases d' with _ | ((_ | _) | _) <;> rcases c with _ | ((_ | _) | _) <;>
          simp [isE, isZ, isEStar] at h0 ⊢)
    refine h.trans ?_
    rw [sum_isZ]
    have hw : eigenWeight lam letterIdx d = 1 := by simp [eigenWeight, hidx]
    rw [hw]
    exact beta_budget_le' hρ (by norm_num) zero_le_one le_rfl le_rfl
  · have hval : ∀ d' c, letterXi d d' c = 3 * ((if c = Sum.inl i then isE d' else 0) +
        (if d' = eStar i then isEStar c else 0)) := by
      intro d' c; unfold letterXi; rw [if_neg hd, hidx]; rfl
    have h := xξ_budget_alpha (ρ := ρ) (RA := RA) hlam (letterXi d) (B := 3) i
      (fun d' c ↦ letterXi_nonneg d d' c)
      (fun d' c ↦ by
        rw [hval]
        rcases d' with _ | ((_ | _) | k) <;> rcases c with _ | ((_ | _) | _) <;>
          simp [isE, isEStar, eStar] <;> split_ifs <;> norm_num)
      (fun d' c h0 ↦ by
        rw [hval] at h0
        rcases d' with _ | ((_ | _) | k) <;> rcases c with _ | ((_ | _) | _) <;>
          simp [isE, isEStar, eStar] at h0 ⊢ <;> tauto)
    refine h.trans ?_
    have hw : eigenWeight lam letterIdx d = 1 + lam i := by simp [eigenWeight, hidx]
    rw [hw]
    exact alpha_budget_le' hρ (by norm_num) (hlam i)

end New.RealPlace
