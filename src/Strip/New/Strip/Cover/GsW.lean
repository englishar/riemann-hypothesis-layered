module

public import Strip.New.Strip.Cover.GsExplicit

set_option autoImplicit false

/-! # The frame-pair transfer `w`

* `XFree P`: the rows of `P` at `x_i`, `i ≠ k₀`, vanish. Preserved by `frameCols`, `dualFrameCols`,
  `sectionFrame`, left multiplication by `gsRowU`/`gsUAux`/`gsU`.
* `eq_mul_of_xFree`: two `XFree` frame pairs with the same invertible Gram matrix differ by a
  right factor: `P₂ = P₁ C`.
* `wMat P₁ P₂ G = 1 + (P₂ − P₁) G⁻¹ P₁ᴴ J₁`: `wMat_mul : w P₁ = P₂`, `wMat_isometry`, `norm_wMat_le`.
-/

@[expose] public section

noncomputable section

open Matrix Fin Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar New.Floors New.Floors.TraceOne
  New.Floors.FloorGroups

variable {𝔰 : Shape}

/-! ### Rows at `x_i`, `i ≠ k₀` -/

/-- The rows of `P` at the `x_i` with `i ≠ k₀` vanish. -/
def XFree {n : Type*} (P : Matrix 𝔰.BesselIndex n ℂ) : Prop :=
  ∀ i : 𝔰.κ, i ≠ 𝔰.k₀ → ∀ j, P (𝔰.indexX₀ i) j = 0

section XFree
variable {n m : Type*} [Fintype n]

lemma XFree.add {P Q : Matrix 𝔰.BesselIndex m ℂ} (hP : XFree P) (hQ : XFree Q) : XFree (P + Q) :=
  fun i hi j ↦ by simp [hP i hi j, hQ i hi j]

lemma XFree.mul_right {P : Matrix 𝔰.BesselIndex n ℂ} (hP : XFree P) (M : Matrix n m ℂ) :
    XFree (P * M) :=
  fun i hi j ↦ by simp [Matrix.mul_apply, hP i hi]

lemma XFree.fromCols {P : Matrix 𝔰.BesselIndex n ℂ} {Q : Matrix 𝔰.BesselIndex m ℂ}
    (hP : XFree P) (hQ : XFree Q) : XFree (P.fromCols Q) := by
  intro i hi j; rcases j with j | j
  · exact hP i hi j
  · exact hQ i hi j

end XFree

lemma xFree_frameCols : XFree 𝔰.frameCols := by
  intro i _ j
  induction j using Fin.lastCases with
  | last => simp [inclMatrix, besselFrame_top, Matrix.one_apply, Shape.indexX₀, Shape.z]
  | cast j => simp [inclMatrix, besselFrame_castSucc, Matrix.one_apply, Shape.indexX₀]

lemma xFree_dualFrameCols : XFree 𝔰.dualFrameCols := by
  intro i hi j
  induction j using Fin.lastCases with
  | last => simp [inclMatrix, Matrix.one_apply, Shape.indexX₀, hi]
  | cast j => simp [inclMatrix, Matrix.one_apply, Shape.indexX₀, eStar]

lemma xFree_sectionFrame (Z W : 𝔰.FrameMatrix) : XFree (sectionFrame Z W) :=
  ((xFree_frameCols.mul_right _).add (xFree_dualFrameCols.mul_right _)).mul_right _

lemma xFree_gsRowU_mul {n : Type*} (a : Fin 𝔰.ϱ) (r : Fin (𝔰.ϱ + 1) → ℂ)
    {P : Matrix 𝔰.BesselIndex n ℂ} (hP : XFree P) :
    XFree ((gsRowU a r).val.val * P) := by
  intro i hi j
  have h := congrFun (heisenbergElem_mulVec (T := 𝔰.middleGram (1 : ℂ)) (a := a)
    (p := (fun k ↦ gsRowVec r k.val, 0)) (fun k ↦ P k j)) (𝔰.indexX₀ i)
  have hv : (inclMatrix ℂ (Subtype.val : {k : 𝔰.BesselIndex // (a : ℕ) + 1 ≤ floorOf k} →
      𝔰.BesselIndex) *ᵥ (fun k ↦ gsRowVec r k.val)) (𝔰.indexX₀ i) = 0 := by
    rw [inclMatrix_val_mulVec]; split_ifs <;> simp [gsRowVec, Shape.indexX₀]
  simp only [Pi.add_apply, Pi.smul_apply, hv, smul_eq_mul, mul_zero, add_zero, hP i hi j] at h
  simp only [Pi.single_apply, Shape.indexX₀, reduceCtorEq, if_false, mul_zero, add_zero] at h
  rw [← h]
  simp [gsRowU, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma xFree_gsUAux_mul {n : Type*} (M : 𝔰.FrameMatrix) (k : ℕ)
    {P : Matrix 𝔰.BesselIndex n ℂ} (hP : XFree P) :
    XFree ((gsUAux M k).val.val * P) := by
  induction k using Nat.strong_decreasing_induction generalizing P with
  | base => exact ⟨𝔰.ϱ, fun k hk P hP ↦ by rw [gsUAux_of_le M hk.le]; simpa using hP⟩
  | step k ih =>
    by_cases h : k < 𝔰.ϱ
    · rw [gsUAux_of_lt M h]
      have := ih _ (Nat.lt_succ_self k) (xFree_gsRowU_mul ⟨k, h⟩
        (M (Fin.castSucc ⟨k, h⟩) - Pi.single (Fin.castSucc ⟨k, h⟩) 1) hP)
      simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] using this
    · rw [gsUAux_of_le M (not_lt.1 h)]; simpa using hP

lemma xFree_gsU_mul {n : Type*} (Z : 𝔰.FrameMatrix) {P : Matrix 𝔰.BesselIndex n ℂ}
    (hP : XFree P) : XFree ((gsU Z).val.val * P) :=
  xFree_gsUAux_mul _ 0 hP

/-! ### The span lemma `P₂ = P₁ C` -/

/-- The inclusion of `V = span(e_a, z, e*_a, x_{k₀})`. -/
abbrev vCols (𝔰 : Shape) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) ℂ :=
  𝔰.frameCols.fromCols 𝔰.dualFrameCols

lemma vCols_mul_conjTranspose_mul {n : Type*} {P : Matrix 𝔰.BesselIndex n ℂ} (hP : XFree P) :
    vCols 𝔰 * ((vCols 𝔰)ᴴ * P) = P := by
  ext i j
  rcases i with a | ((k | ⟨⟩) | a)
  · simp [vCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, inclMatrix,
      Matrix.one_apply, besselFrame_castSucc, besselFrame_top, Shape.z, eStar]
  · by_cases hk : k = 𝔰.k₀
    · subst hk
      simp [vCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, inclMatrix,
        Matrix.one_apply, besselFrame_castSucc, besselFrame_top, Shape.z, eStar, Shape.indexX₀]
    · rw [show (Sum.inr (Sum.inl (Sum.inl k)) : 𝔰.BesselIndex) = 𝔰.indexX₀ k from rfl, hP k hk j]
      simp [vCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, inclMatrix,
        Matrix.one_apply, besselFrame_castSucc, besselFrame_top, Shape.z, eStar, Shape.indexX₀, hk]
  · simp [vCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, inclMatrix,
      Matrix.one_apply, besselFrame_castSucc, besselFrame_top, Shape.z, eStar]
  · simp [vCols, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_castSucc, inclMatrix,
      Matrix.one_apply, besselFrame_castSucc, besselFrame_top, Shape.z, eStar]

/-- **Span lemma**: an `XFree` family `P₁` with invertible Gram matrix spans every `XFree` family:
`P₂ = P₁ C`. -/
theorem exists_eq_mul_of_xFree {P₁ P₂ : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) ℂ}
    (h₁ : XFree P₁) (h₂ : XFree P₂) (hG : IsUnit (P₁ᴴ * 𝔰.J₁ * P₁).det) :
    ∃ C, P₂ = P₁ * C := by
  let Q : Matrix (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) ℂ :=
    (vCols 𝔰)ᴴ * P₁
  have hP₁ : P₁ = vCols 𝔰 * Q := (vCols_mul_conjTranspose_mul h₁).symm
  have hQu : IsUnit Q.det := by
    have e : P₁ᴴ * 𝔰.J₁ * P₁ = Qᴴ * ((vCols 𝔰)ᴴ * 𝔰.J₁ * vCols 𝔰) * Q := by
      conv_lhs => rw [hP₁]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [e, det_mul, det_mul] at hG
    exact isUnit_of_mul_isUnit_right hG
  refine ⟨Q⁻¹ * ((vCols 𝔰)ᴴ * P₂), ?_⟩
  calc P₂ = vCols 𝔰 * ((vCols 𝔰)ᴴ * P₂) := (vCols_mul_conjTranspose_mul h₂).symm
    _ = vCols 𝔰 * (Q * Q⁻¹) * ((vCols 𝔰)ᴴ * P₂) := by
        rw [Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
    _ = P₁ * (Q⁻¹ * ((vCols 𝔰)ᴴ * P₂)) := by
        rw [hP₁]; simp only [Matrix.mul_assoc]

/-! ### The transfer matrix `w` -/

section Algebra
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `1 + (P₂ − P₁)·G⁻¹·P₁ᴴ·J` with `G = P₁ᴴ J P₁`. -/
def wMat (J : Matrix n n ℂ) (P₁ P₂ : Matrix n m ℂ) : Matrix n n ℂ :=
  1 + (P₂ - P₁) * (P₁ᴴ * J * P₁)⁻¹ * P₁ᴴ * J

lemma wMat_mul {J : Matrix n n ℂ} {P₁ P₂ : Matrix n m ℂ} (hG : IsUnit (P₁ᴴ * J * P₁).det) :
    wMat J P₁ P₂ * P₁ = P₂ := by
  have : (P₂ - P₁) * (P₁ᴴ * J * P₁)⁻¹ * P₁ᴴ * J * P₁ = P₂ - P₁ := by
    rw [Matrix.mul_assoc _ J, Matrix.mul_assoc _ P₁ᴴ, ← Matrix.mul_assoc P₁ᴴ,
      Matrix.mul_assoc (P₂ - P₁), Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]
  rw [wMat, Matrix.add_mul, Matrix.one_mul, this]
  abel

lemma isometry_aux {J : Matrix n n ℂ} (hJ : Jᴴ = J) {P : Matrix n m ℂ} {D Gi G : Matrix m m ℂ}
    (hGi : Giᴴ = Gi) (hPG : Pᴴ * J * P = G) (h1 : Gi * G = 1) (h2 : G * Gi = 1)
    (h0 : G * D + Dᴴ * G + Dᴴ * G * D = 0) :
    (1 + P * D * Gi * Pᴴ * J)ᴴ * J * (1 + P * D * Gi * Pᴴ * J) = J := by
  have e1 : (1 + P * D * Gi * Pᴴ * J)ᴴ = 1 + J * P * Gi * Dᴴ * Pᴴ := by
    simp [conjTranspose_mul, hJ, hGi, Matrix.mul_assoc]
  have hin : D * Gi + Gi * Dᴴ + Gi * Dᴴ * G * D * Gi = 0 := by
    have : D * Gi + Gi * Dᴴ + Gi * Dᴴ * G * D * Gi =
        Gi * (G * D + Dᴴ * G + Dᴴ * G * D) * Gi := by
      simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [this, h0, Matrix.mul_zero, Matrix.zero_mul]
  rw [e1]
  calc (1 + J * P * Gi * Dᴴ * Pᴴ) * J * (1 + P * D * Gi * Pᴴ * J)
      = J + J * P * (D * Gi + Gi * Dᴴ + Gi * Dᴴ * (Pᴴ * J * P) * D * Gi) * Pᴴ * J := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]
        abel
    _ = J := by rw [hPG, hin]; simp

/-- With `P₂ = P₁ C`, Hermitian `J`, and equal invertible Gram matrices, `w` is a `J`-isometry. -/
theorem wMat_isometry {J : Matrix n n ℂ} (hJ : Jᴴ = J) {P₁ P₂ : Matrix n m ℂ} {C : Matrix m m ℂ}
    (hC : P₂ = P₁ * C) (hG : IsUnit (P₁ᴴ * J * P₁).det) (hG₂ : P₂ᴴ * J * P₂ = P₁ᴴ * J * P₁) :
    (wMat J P₁ P₂)ᴴ * J * wMat J P₁ P₂ = J := by
  set G := P₁ᴴ * J * P₁ with hGdef
  have hGh : Gᴴ = G := by simp [hGdef, conjTranspose_mul, hJ, Matrix.mul_assoc]
  have hw : wMat J P₁ P₂ = 1 + P₁ * (C - 1) * G⁻¹ * P₁ᴴ * J := by
    rw [wMat, hC, Matrix.mul_sub, Matrix.mul_one]
  have hCG : Cᴴ * G * C = G := by
    calc Cᴴ * G * C = (P₁ * C)ᴴ * J * (P₁ * C) := by
          rw [hGdef]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = G := by rw [← hC, hG₂]
  rw [hw]
  refine isometry_aux hJ (by rw [conjTranspose_nonsing_inv, hGh]) rfl
    (Matrix.nonsing_inv_mul _ hG) (Matrix.mul_nonsing_inv _ hG) ?_
  have hC1 : C = (C - 1) + 1 := by abel
  rw [hC1, conjTranspose_add, conjTranspose_one] at hCG
  calc G * (C - 1) + (C - 1)ᴴ * G + (C - 1)ᴴ * G * (C - 1)
      = ((C - 1)ᴴ + 1) * G * ((C - 1) + 1) - G := by noncomm_ring
    _ = 0 := by rw [hCG, sub_self]

lemma l2_opNorm_one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

end Algebra

/-! ### `w` for the Gram–Schmidt step -/

lemma mem_besselFixer_of_mul_frameCols {g : 𝔰.G₁} (h : g.val.val * 𝔰.frameCols = 𝔰.frameCols) :
    g ∈ besselFixer := by
  obtain ⟨q, k, hk⟩ := exists_embedH_eq_of_fix_frameCols h
  have h1 : (1 : 𝔰.G₁) * embedH k ∈ besselFixer :=
    mul_embedH_mem_besselFixer (one_mem _) k
  have hg : g = 1 * embedH k * (unipotentOf q)⁻¹ := by rw [← hk]; group
  rw [hg]
  exact mul_mem h1 (inv_mem (mem_besselFixer_of_mem_besselU0 (unipotentOf_mem_besselU0 q)))

lemma framePair_eq (γ : 𝔰.G₁) :
    framePair γ = 𝔰.frameCols.fromCols (γ.val.val * 𝔰.frameCols) := by
  simp only [framePair, frameImage, ← mul_inclMatrix, Matrix.one_mul]

lemma xFree_framePair {γ : 𝔰.G₁} (h : XFree (γ.val.val * 𝔰.frameCols)) :
    XFree (framePair γ) := by
  rw [framePair_eq]; exact xFree_frameCols.fromCols h

lemma isUnit_det_gram_framePair {γ : 𝔰.G₁} (hγ : realFrameGram γ ∈ 𝔰.openCell) :
    IsUnit ((framePair γ)ᴴ * 𝔰.J₁ * framePair γ).det := by
  have h_disc : frameDisc 1 (realFrameGram γ) ≠ 0 := fun h_zero ↦
    (mem_openCell_iff.1 hγ).ne' (by rw [gramDiscReal, h_zero, Complex.zero_re])
  rw [isUnit_iff_ne_zero, det_gram_framePair 1 (star_one ℂ)]
  simpa [realFrameGram] using h_disc

/-- The Gram–Schmidt base is in the open cell. -/
lemma gsMat_mem_openCell_of {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : gsMat Z ∈ 𝔰.openCell := by
  have h := (exists_besselU_gs (gramSection Z) ((realFrameGram_gramSection hZ).symm ▸ hZ)).choose_spec.2.2
  rwa [realFrameGram_gramSection hZ] at h

/-- The two frame pairs: `P₁ = (F | γ_{Z₀}F)`, `P₂ = (F | gsU·γ_Z F)`, `Z₀ = gsMat Z`. -/
abbrev gsP₁ (Z : 𝔰.FrameMatrix) := framePair (gramSection (gsMat Z))
abbrev gsP₂ (Z : 𝔰.FrameMatrix) := framePair (gsU Z * gramSection Z)

section GS
variable {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
include hZ

lemma realFrameGram_gsU_gramSection : realFrameGram (gsU Z * gramSection Z) = gsMat Z := by
  have := realFrameGram_gsU_mul (gramSection Z)
  rwa [realFrameGram_gramSection hZ] at this

lemma xFree_gsP₁ : XFree (gsP₁ Z) := by
  refine xFree_framePair ?_
  have h : ((gramSection (gsMat Z) : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *
      𝔰.frameCols = sectionFrame (gsMat Z) (gsMat Z)ᴴ := by
    rw [coe_gramSection (gsMat_mem_openCell_of hZ), sectionMatrix_mul_frameCols]
  exact h ▸ xFree_sectionFrame _ _

lemma xFree_gsP₂ : XFree (gsP₂ Z) := by
  refine xFree_framePair ?_
  have h : ((gramSection Z : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *
      𝔰.frameCols = sectionFrame Z Zᴴ := by
    rw [coe_gramSection hZ, sectionMatrix_mul_frameCols]
  have := xFree_gsU_mul Z (h ▸ xFree_sectionFrame Z Zᴴ)
  simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] using this

lemma gram_gsP₁ : (gsP₁ Z)ᴴ * 𝔰.J₁ * gsP₁ Z =
    fromBlocks (diagLast 0 - 1) (gsMat Z) (gsMat Z)ᴴ (diagLast 0 - 1) := by
  rw [conjTranspose_framePair_mul_mul, realFrameGram_gramSection (gsMat_mem_openCell_of hZ)]

lemma gram_gsP₂ : (gsP₂ Z)ᴴ * 𝔰.J₁ * gsP₂ Z = (gsP₁ Z)ᴴ * 𝔰.J₁ * gsP₁ Z := by
  rw [gram_gsP₁ hZ, conjTranspose_framePair_mul_mul, realFrameGram_gsU_gramSection hZ]

lemma isUnit_det_gram_gsP₁ : IsUnit ((gsP₁ Z)ᴴ * 𝔰.J₁ * gsP₁ Z).det := by
  refine isUnit_det_gram_framePair ?_
  rw [realFrameGram_gramSection (gsMat_mem_openCell_of hZ)]; exact gsMat_mem_openCell_of hZ

lemma gsW_isometry : (wMat 𝔰.J₁ (gsP₁ Z) (gsP₂ Z))ᴴ * 𝔰.J₁ * wMat 𝔰.J₁ (gsP₁ Z) (gsP₂ Z) = 𝔰.J₁ := by
  obtain ⟨C, hC⟩ := exists_eq_mul_of_xFree (xFree_gsP₁ hZ) (xFree_gsP₂ hZ) (isUnit_det_gram_gsP₁ hZ)
  exact wMat_isometry IsHermitianUnit.conjTranspose_eq hC (isUnit_det_gram_gsP₁ hZ) (gram_gsP₂ hZ)

end GS

open scoped Classical in
/-- **The transfer `w`** (identity off `Ω`): `w·(F | γ_{Z₀}F) = (F | gsU·γ_Z F)`. -/
def gsW (Z : 𝔰.FrameMatrix) : 𝔰.G₁ :=
  if hZ : Z ∈ 𝔰.openCell then U.of IsHermitianUnit.isUnit _ (gsW_isometry hZ) else 1

section GS2
variable {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell)
include hZ

lemma coe_gsW : (gsW Z).val.val = wMat 𝔰.J₁ (gsP₁ Z) (gsP₂ Z) := by
  simp [gsW, hZ]

lemma gsW_mul_gsP₁ : (gsW Z).val.val * gsP₁ Z = gsP₂ Z := by
  rw [coe_gsW hZ]; exact wMat_mul (isUnit_det_gram_gsP₁ hZ)

lemma gsW_mul_frameCols : (gsW Z).val.val * 𝔰.frameCols = 𝔰.frameCols := by
  have h := gsW_mul_gsP₁ hZ
  simp only [gsP₁, gsP₂, framePair_eq, Matrix.mul_fromCols] at h
  exact (fromCols_inj h).1

lemma gsW_mul_gramSection_frameCols :
    (gsW Z).val.val * ((gramSection (gsMat Z)).val.val * 𝔰.frameCols) =
      (gsU Z).val.val * ((gramSection Z).val.val * 𝔰.frameCols) := by
  have h := gsW_mul_gsP₁ hZ
  simp only [gsP₁, gsP₂, framePair_eq, Matrix.mul_fromCols] at h
  simpa only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] using (fromCols_inj h).2

/-- **`w ∈ besselFixer`** (it fixes the frame). -/
theorem gsW_mem_besselFixer : gsW Z ∈ besselFixer :=
  mem_besselFixer_of_mul_frameCols (gsW_mul_frameCols hZ)

/-- **`w ∈ besselS`**. -/
theorem gsW_mem_besselS : gsW Z ∈ besselS :=
  mem_besselS_of_mem_besselFixer (gsW_mem_besselFixer hZ)

end GS2

/-! ### `k′` and the explicit Gram–Schmidt shift -/

/-- **`k′ = γ_Z⁻¹·gsU⁻¹·w·γ_{Z₀}`**, `Z₀ = gsMat Z`. -/
def gsK' (Z : 𝔰.FrameMatrix) : 𝔰.G₁ :=
  (gramSection Z)⁻¹ * (gsU Z)⁻¹ * gsW Z * gramSection (gsMat Z)

/-- **`s′ = w⁻¹·gsU`**. -/
def gsS' (Z : 𝔰.FrameMatrix) : 𝔰.G₁ := (gsW Z)⁻¹ * gsU Z

lemma gramSection_gsMat_eq_explicit (Z : 𝔰.FrameMatrix) :
    gramSection (gsMat Z) = gsS' Z * gramSection Z * gsK' Z := by
  simp only [gsS', gsK']; group

lemma gsS'_mem {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : gsS' Z ∈ besselS :=
  mul_mem (inv_mem (gsW_mem_besselS hZ)) (New.mem_besselS.2 ⟨_, gsU_mem Z, 1, one_mem _, (mul_one _).symm⟩)

theorem gsK'_mem_besselFixer {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) : gsK' Z ∈ besselFixer := by
  refine mem_besselFixer_of_mul_frameCols ?_
  have e : gsK' Z = (gsU Z * gramSection Z)⁻¹ * (gsW Z * gramSection (gsMat Z)) := by
    simp only [gsK']; group
  have h := gsW_mul_gramSection_frameCols hZ
  rw [e]
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
  rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (gsU Z).val.val]
  have hc : ((gsU Z * gramSection Z)⁻¹ : 𝔰.G₁).val.val * ((gsU Z).val.val * (gramSection Z).val.val) = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  rw [hc, Matrix.one_mul]

end New.Strip34.Cover
