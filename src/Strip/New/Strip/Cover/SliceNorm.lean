module

public import Strip.New.Strip.Cover.SliceCor

set_option autoImplicit false

/-! # Cover (part 4): Lemma 1.0 and Corollary 2.4 (`r(𝒜̂)² ≤ 6nρ⁴`)

Cor 2.4 Lemma 1.0.

* **Lemma 1.0** (`norm_midPerp_sq_le`): `‖N^⊥(z)‖² ≤ 1 + |ζ(z)|²` (operator norms), hence the paper's
  `≤ 2(1 + |ζ|²)` (`norm_midPerp_sq_le_two`). The proof is not the `J`-eigenspace splitting of SM:
  with `H = N^⊥ᴴN^⊥` one has `H = N^⊥ᴴN` (since `Φ_Eᴴ N^⊥ = 0`) and, by the dual-frame identity
  `J = Φ_E Γ*ᴴ + Γ* Φ_Eᴴ + N Nᴴ − ζ ζᴴ` (`J_eq_cols`), `H² = 1 + w wᴴ` with `w = N^⊥ᴴ ζ`.
  So `y = ‖N^⊥‖²` satisfies `y² ≤ 1 + |ζ|² y`, i.e. `y ≤ 1 + |ζ|²`.
* `phiE_conjTranspose_mul_midPerp` (`Φ_Eᴴ N^⊥ = 0`), `midPerp_J_midPerp` (`N^⊥ᴴ J N^⊥ = 1`),
  `midPerp_J_zeta` (`N^⊥ᴴ J ζ = 0`), `isUnit_phiE_gram`.
* **Cor 2.4** (`shearR2_sliceMatP_le`): on a slice point (`z ∈ frameBox ρ`, `besselLength (γz) ≤ ρ`,
  `1 ≤ ρ`), for every `γ`, `r(𝒜̂(z))² = ∑_a d_a(𝒜̂(z))² ≤ 6 n ρ⁴`, with `𝒜̂` reindexed to `Fin p`
  (`sliceMatP`, the input of `shearChart`). The proof: `𝒜̂ = L_w⁻¹ R̂` (`sliceMatN_eq_frameMatrix`),
  `d_a` is `N⁻`-invariant and at most the row norm, `|R̂|_F² ≤ nρ²(1 + ρ²) + nρ⁴ ≤ 3nρ⁴`.
-/

@[expose] public section

noncomputable section
open Matrix Fin Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar
open scoped ComplexOrder

variable {𝔰 : Shape}

/-! ### Column blocks -/

lemma conjTranspose_isotropicCols_mul_self : 𝔰.isotropicColsᴴ * 𝔰.isotropicCols = 1 :=
  inclMatrix_gram_eq_one fun _ _ h => Sum.inl_injective h

lemma J₁_conj_definiteCols : 𝔰.definiteColsᴴ * 𝔰.J₁ = 𝔰.definiteColsᴴ := by
  have h := congrArg conjTranspose (J₁_mul_definiteCols (𝔰 := 𝔰))
  rwa [conjTranspose_mul, J₁_conjTranspose] at h

lemma isoJiso : 𝔰.isotropicColsᴴ * 𝔰.J₁ * 𝔰.isotropicCols = 0 := by
  rw [J₁_eq]; ext i j
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.add_apply,
    Matrix.sub_apply]

lemma defJiso : 𝔰.definiteColsᴴ * 𝔰.J₁ * 𝔰.isotropicCols = 0 := by
  rw [J₁_conj_definiteCols]
  exact inclMatrix_gram_eq_zero fun i j => by simp

lemma defJdef : 𝔰.definiteColsᴴ * 𝔰.J₁ * 𝔰.definiteCols = 1 := by
  rw [J₁_conj_definiteCols, conjTranspose_definiteCols_mul_self]

/-- `(G A)ᴴ J (G B) = Aᴴ J B` for `G = z⁻¹`. -/
lemma inv_cols_J (z : 𝔰.G₁) {m l : Type*} (A : Matrix 𝔰.BesselIndex m ℂ)
    (B : Matrix 𝔰.BesselIndex l ℂ) :
    ((z⁻¹).val.val * A)ᴴ * 𝔰.J₁ * ((z⁻¹).val.val * B) = Aᴴ * 𝔰.J₁ * B := by
  have h := isometry_G₁ z⁻¹
  rw [conjTranspose_mul]
  calc Aᴴ * (z⁻¹).val.valᴴ * 𝔰.J₁ * ((z⁻¹).val.val * B)
      = Aᴴ * ((z⁻¹).val.valᴴ * 𝔰.J₁ * (z⁻¹).val.val) * B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

/-- `Γ*(z) = z⁻¹ E*`. -/
def gammaStar (z : 𝔰.G₁) : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) ℂ := (z⁻¹).val.val * 𝔰.dualCols

/-- The dual-frame identity `J = Φ_E Γ*ᴴ + Γ* Φ_Eᴴ + N Nᴴ − ζ ζᴴ`. -/
theorem J_eq_cols (z : 𝔰.G₁) :
    𝔰.J₁ = phiE z * (gammaStar z)ᴴ + gammaStar z * (phiE z)ᴴ + nX z * (nX z)ᴴ -
      zeta z * (zeta z)ᴴ := by
  conv_lhs => rw [← mul_J₁_mul_conjTranspose z⁻¹, J₁_eq]
  simp only [phiE, gammaStar, nX, zeta, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ### `Φ_E`, `N^⊥` -/

lemma isUnit_phiE_gram (z : 𝔰.G₁) : IsUnit ((phiE z)ᴴ * phiE z) := by
  refine (Matrix.PosDef.conjTranspose_mul_self _ ?_).isUnit
  intro v w h
  have hinj : Function.Injective (z⁻¹).val.val.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 (Units.isUnit _)
  have h1 : 𝔰.isotropicCols *ᵥ v = 𝔰.isotropicCols *ᵥ w :=
    hinj (by simpa [phiE, Matrix.mulVec_mulVec] using h)
  have h2 := congrArg (𝔰.isotropicColsᴴ *ᵥ ·) h1
  simpa [Matrix.mulVec_mulVec, conjTranspose_isotropicCols_mul_self] using h2

/-- `Φ_Eᴴ N^⊥ = 0`. -/
theorem phiE_conjTranspose_mul_midPerp (z : 𝔰.G₁) : (phiE z)ᴴ * midPerp z = 0 := by
  have hP : (phiE z)ᴴ * phiE z * ((phiE z)ᴴ * phiE z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_phiE_gram z))
  simp only [midPerp, canonY, Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hP,
    Matrix.one_mul, add_neg_cancel]

lemma phiE_J_phiE (z : 𝔰.G₁) : (phiE z)ᴴ * 𝔰.J₁ * phiE z = 0 := by
  rw [phiE, inv_cols_J, isoJiso]
lemma nX_J_phiE (z : 𝔰.G₁) : (nX z)ᴴ * 𝔰.J₁ * phiE z = 0 := by
  rw [phiE, nX, inv_cols_J, defJiso]
lemma phiE_J_nX (z : 𝔰.G₁) : (phiE z)ᴴ * 𝔰.J₁ * nX z = 0 := by
  have h := congrArg conjTranspose (nX_J_phiE z)
  simpa [conjTranspose_mul, J₁_conjTranspose, Matrix.mul_assoc] using h
lemma nX_J_nX (z : 𝔰.G₁) : (nX z)ᴴ * 𝔰.J₁ * nX z = 1 := by
  rw [nX, inv_cols_J, defJdef]

/-! ### Abstract algebra (kept generic so no matrix product is unfolded) -/

section Abstract
variable {ι m k l : Type*} [Fintype ι] [Fintype m] [Fintype k] [Fintype l]

lemma gram_add_eq (J : Matrix ι ι ℂ) (N : Matrix ι m ℂ) (Φ : Matrix ι k ℂ) (Y : Matrix k m ℂ)
    (h1 : Φᴴ * J * Φ = 0) (h2 : Nᴴ * J * Φ = 0) (h3 : Φᴴ * J * N = 0) :
    (N + Φ * Y)ᴴ * J * (N + Φ * Y) = Nᴴ * J * N := by
  have h1' : Φᴴ * (J * Φ) = 0 := by rw [← Matrix.mul_assoc]; exact h1
  have h2' : Nᴴ * (J * Φ) = 0 := by rw [← Matrix.mul_assoc]; exact h2
  have h3' : Φᴴ * (J * N) = 0 := by rw [← Matrix.mul_assoc]; exact h3
  have a2 : Nᴴ * (J * (Φ * Y)) = 0 := by
    rw [← Matrix.mul_assoc J Φ Y, ← Matrix.mul_assoc Nᴴ, h2', Matrix.zero_mul]
  have a3 : Yᴴ * (Φᴴ * (J * N)) = 0 := by rw [h3', Matrix.mul_zero]
  have a4 : Yᴴ * (Φᴴ * (J * (Φ * Y))) = 0 := by
    rw [← Matrix.mul_assoc J Φ Y, ← Matrix.mul_assoc Φᴴ, h1', Matrix.zero_mul, Matrix.mul_zero]
  simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    a2, a3, a4, add_zero]

theorem gram_sq_eq [DecidableEq m] (J : Matrix ι ι ℂ) (N P : Matrix ι m ℂ) (Φ Γ : Matrix ι k ℂ)
    (Y : Matrix k m ℂ) (ζ : Matrix ι l ℂ) (hP : P = N + Φ * Y) (hΦP : Φᴴ * P = 0)
    (hJ : J = Φ * Γᴴ + Γ * Φᴴ + N * Nᴴ - ζ * ζᴴ) (hPJP : Pᴴ * J * P = 1) :
    (Pᴴ * P) * (Pᴴ * P) = 1 + (Pᴴ * ζ) * (Pᴴ * ζ)ᴴ := by
  have hPΦ : Pᴴ * Φ = 0 := by
    have h := congrArg conjTranspose hΦP
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
  have h1 : Pᴴ * P = Pᴴ * N := by
    calc Pᴴ * P = Pᴴ * (N + Φ * Y) := by rw [← hP]
      _ = Pᴴ * N := by rw [Matrix.mul_add, ← Matrix.mul_assoc, hPΦ, Matrix.zero_mul, add_zero]
  have h2 : Pᴴ * P = Nᴴ * P := by
    have h := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose] at h
  have hNN : N * Nᴴ = J - Φ * Γᴴ - Γ * Φᴴ + ζ * ζᴴ := by rw [hJ]; abel
  have e1 : (Pᴴ * N) * (Nᴴ * P) = Pᴴ * (N * Nᴴ) * P := by simp only [Matrix.mul_assoc]
  have e2 : Pᴴ * (J - Φ * Γᴴ - Γ * Φᴴ + ζ * ζᴴ) * P =
      Pᴴ * J * P - (Pᴴ * Φ) * (Γᴴ * P) - (Pᴴ * Γ) * (Φᴴ * P) + (Pᴴ * ζ) * (ζᴴ * P) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  calc (Pᴴ * P) * (Pᴴ * P) = (Pᴴ * N) * (Nᴴ * P) := by rw [← h1, ← h2]
    _ = _ := by
      rw [e1, hNN, e2, hPJP, hPΦ, hΦP, conjTranspose_mul, conjTranspose_conjTranspose]
      simp

end Abstract

/-- `N^⊥ᴴ J N^⊥ = 1`. -/
theorem midPerp_J_midPerp (z : 𝔰.G₁) : (midPerp z)ᴴ * 𝔰.J₁ * midPerp z = 1 := by
  rw [midPerp, gram_add_eq _ _ _ _ (phiE_J_phiE z) (nX_J_phiE z) (phiE_J_nX z), nX_J_nX]

/-- `H = N^⊥ᴴ N^⊥` satisfies `H² = 1 + w wᴴ`, `w = N^⊥ᴴ ζ`. -/
theorem midPerp_gram_sq (z : 𝔰.G₁) :
    ((midPerp z)ᴴ * midPerp z) * ((midPerp z)ᴴ * midPerp z) =
      1 + ((midPerp z)ᴴ * zeta z) * ((midPerp z)ᴴ * zeta z)ᴴ :=
  gram_sq_eq 𝔰.J₁ (nX z) (midPerp z) (phiE z) (gammaStar z) (canonY z) (zeta z) rfl
    (phiE_conjTranspose_mul_midPerp z) (J_eq_cols z) (midPerp_J_midPerp z)

/-! ### Lemma 1.0 -/

lemma norm_one_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h := norm_inclMatrix_le_one (m := ι) (n := ι) (e := id) Function.injective_id
  simpa [inclMatrix] using h

/-- **Lemma 1.0** (sharp form): `‖N^⊥(z)‖² ≤ 1 + ‖ζ(z)‖²`. -/
theorem norm_midPerp_sq_le (z : 𝔰.G₁) : ‖midPerp z‖ ^ 2 ≤ 1 + ‖zeta z‖ ^ 2 := by
  set P := midPerp z
  set H := Pᴴ * P
  set w := Pᴴ * zeta z
  have hH : ‖H‖ = ‖P‖ ^ 2 := by rw [l2_opNorm_conjTranspose_mul_self, sq]
  have hHh : Hᴴ = H := by simp [H, conjTranspose_mul]
  have hH2 : ‖H‖ * ‖H‖ = ‖1 + w * wᴴ‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hHh, midPerp_gram_sq]
  have hw : ‖w‖ ≤ ‖P‖ * ‖zeta z‖ := by
    refine (l2_opNorm_mul _ _).trans ?_; rw [l2_opNorm_conjTranspose]
  have hww : ‖w * wᴴ‖ = ‖w‖ * ‖w‖ := by
    have := l2_opNorm_conjTranspose_mul_self wᴴ
    rwa [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at this
  have hle : ‖H‖ * ‖H‖ ≤ 1 + (‖P‖ * ‖zeta z‖) ^ 2 := by
    rw [hH2]
    refine (norm_add_le _ _).trans (add_le_add norm_one_matrix_le ?_)
    rw [hww, ← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [hH] at hle
  set Y := ‖P‖ ^ 2
  set t := ‖zeta z‖ ^ 2
  have hY : 0 ≤ Y := by positivity
  have ht : 0 ≤ t := by positivity
  have hle' : Y * Y ≤ 1 + t * Y := by
    calc Y * Y ≤ 1 + (‖P‖ * ‖zeta z‖) ^ 2 := hle
      _ = 1 + t * Y := by simp only [Y, t]; ring
  by_contra hcon
  have hcon' : 1 + t < Y := lt_of_not_ge hcon
  nlinarith [mul_le_mul_of_nonneg_left hcon'.le hY]

/-! ### Frobenius sums and operator norms -/

/-- `|M|_F² = ∑ |M_ij|²`. -/
def frob2 {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

lemma frob2_nonneg {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) : 0 ≤ frob2 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma frob2_conjTranspose {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) :
    frob2 Mᴴ = frob2 M := by
  rw [frob2, frob2, Finset.sum_comm]; simp [conjTranspose_apply]

/-- `|A B|_F ≤ ‖A‖ |B|_F`. -/
theorem frob2_mul_le {m n l : Type*} [Fintype m] [Fintype n] [Fintype l] [DecidableEq n]
    [DecidableEq m] (A : Matrix m n ℂ) (B : Matrix n l ℂ) : frob2 (A * B) ≤ ‖A‖ ^ 2 * frob2 B := by
  rw [frob2, frob2, Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 fun k => B k j)
  have e1 : ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ (WithLp.toLp 2 fun k => B k j))‖ ^ 2 =
      ∑ i, ‖(A * B) i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have e2 : ‖(WithLp.toLp 2 fun k => B k j : EuclideanSpace ℂ n)‖ ^ 2 = ∑ k, ‖B k j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [← e1, ← e2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma frob2_one {m : Type*} [Fintype m] [DecidableEq m] : frob2 (1 : Matrix m m ℂ) = Fintype.card m := by
  simp [frob2, Matrix.one_apply, apply_ite]

/-- `|M|_F² ≤ (#rows) ‖M‖²`. -/
theorem frob2_le_card_mul {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (M : Matrix m l ℂ) : frob2 M ≤ Fintype.card m * ‖M‖ ^ 2 := by
  have h := frob2_mul_le Mᴴ (1 : Matrix m m ℂ)
  rw [Matrix.mul_one, frob2_conjTranspose, l2_opNorm_conjTranspose, frob2_one] at h
  linarith

/-- `‖A‖² ≤ |A|_F²` for a one-column matrix. -/
theorem norm_sq_le_frob2 {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m Unit ℂ) :
    ‖A‖ ^ 2 ≤ frob2 A := by
  have h := l2_opNorm_conjTranspose_mul_self A
  have hd : Aᴴ * A = diagonal (fun _ => (((∑ i, ‖A i ()‖ ^ 2 : ℝ)) : ℂ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, Complex.conj_mul']
  rw [hd, l2_opNorm_diagonal, pi_norm_const, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at h
  rw [frob2, sq, ← h]; simp

lemma norm_J₁_le : ‖𝔰.J₁‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self 𝔰.J₁
  rw [J₁_conjTranspose, J₁_mul_self] at h
  nlinarith [norm_one_matrix_le (ι := 𝔰.BesselIndex), norm_nonneg 𝔰.J₁]

lemma norm_frameCols_le : ‖𝔰.frameCols‖ ≤ 1 := norm_inclMatrix_le_one besselFrame_injective

/-- `‖𝔉(b)‖ ≤ ‖b‖`. -/
lemma norm_fRows_le (b : 𝔰.G₁) : ‖fRows b‖ ≤ ‖b.val.val‖ := by
  unfold fRows
  calc ‖𝔰.frameColsᴴ * 𝔰.J₁ * b.val.val‖ ≤ ‖𝔰.frameColsᴴ * 𝔰.J₁‖ * ‖b.val.val‖ := l2_opNorm_mul _ _
    _ ≤ (‖𝔰.frameColsᴴ‖ * ‖𝔰.J₁‖) * ‖b.val.val‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * 1) * ‖b.val.val‖ := by
        gcongr
        · rw [l2_opNorm_conjTranspose]; exact norm_frameCols_le
        · exact norm_J₁_le
    _ = _ := by ring

/-- `|z⁻¹F|_F² = ∑_a |z⁻¹ f_a|²`. -/
lemma frob2_inv_frameCols (z : 𝔰.G₁) :
    frob2 ((z⁻¹).val.val * 𝔰.frameCols) = ∑ a, ‖frameVector z a‖ ^ 2 := by
  rw [mul_frameCols_eq_submatrix, frob2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [frameVector]

/-- `‖ζ(z)‖ ≤ |z⁻¹ z|`. -/
lemma norm_zeta_sq_le (z : 𝔰.G₁) : ‖zeta z‖ ^ 2 ≤ ‖frameVector z 𝔰.top‖ ^ 2 := by
  refine (norm_sq_le_frob2 _).trans (le_of_eq ?_)
  rw [frob2, Finset.sum_comm, EuclideanSpace.norm_sq_eq]
  simp [zeta, frameVector, besselFrame_top, inclMatrix, Matrix.mul_apply, Matrix.one_apply]

/-! ### Corollary 2.4 -/

/-- `𝒜̂(z) = L_w⁻¹ R̂` with `L_w⁻¹ = (frameMatrix u)ᴴ` and `R̂ = 𝔉(u h γ z) [N^⊥(z), z⁻¹F]`. -/
theorem sliceMatN_eq_frameMatrix {u k : 𝔰.G₁} (hu : u ∈ besselU) (hk : k ∈ besselH) (γ z : 𝔰.G₁) :
    sliceMatN γ z = (frameMatrix u)ᴴ *
      (fRows (u * k * (γ * z)) * fromCols (midPerp z) ((z⁻¹).val.val * 𝔰.frameCols)) := by
  have hw := mul_frameCols_of_mem_besselU hu
  have hM : IsUnit (frameMatrix u).det := by rw [det_frameMatrix hu]; exact isUnit_one
  have h := sliceMatN_eq hw hM γ z
  have hβ : fRows (u * k * (γ * z)) = fRows (u * γ * z) := by
    rw [fRows_besselU_mul_H hu hk, mul_assoc, fRows_mul_of_mul_frameCols hw hM]
  have hMM : (frameMatrix u)ᴴ * ((frameMatrix u)ᴴ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_conjTranspose, det_frameMatrix hu, star_one]; exact isUnit_one)
  rw [hβ, ← h, ← Matrix.mul_assoc, hMM, Matrix.one_mul]

/-- The column count of `𝒜̂`. -/
abbrev sliceCols (𝔰 : Shape) : ℕ := Fintype.card (𝔰.κ ⊕ Fin (𝔰.ϱ + 1))

/-- `𝒜̂(z)` with columns reindexed to `Fin p` (the input format of `shearChart`). -/
def sliceMatP (γ z : 𝔰.G₁) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (sliceCols 𝔰)) ℂ :=
  (sliceMatN γ z).submatrix id (Fintype.equivFin _).symm

lemma frob2_submatrix_equiv {m l l' : Type*} [Fintype m] [Fintype l] [Fintype l'] (M : Matrix m l ℂ)
    (e : l' ≃ l) : frob2 (M.submatrix id e) = frob2 M := by
  simp only [frob2, Matrix.submatrix_apply, id]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun j => ‖M i j‖ ^ 2)

/-- `r(A)² ≤ |A|_F²`. -/
lemma shearR2_le_frob2 {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℂ) : shearR2 A ≤ frob2 A := by
  refine Finset.sum_le_sum fun a _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (rowGS_le_norm_row A a) 2).trans (le_of_eq ?_)
  rw [EuclideanSpace.norm_sq_eq]; simp [rowVec]

/-- **Corollary 2.4** (xi): on a slice point, for every `γ`, `r(𝒜̂(z))² ≤ 3 n ρ⁴`. -/
theorem shearR2_sliceMatP_le_three {γ z : 𝔰.G₁} {ρ' : ℝ} (hρ : 1 ≤ ρ') (hz : z ∈ frameBox ρ')
    (hlen : besselLength (γ * z) ≤ ρ') :
    shearR2 (sliceMatP γ z) ≤ 3 * (𝔰.ϱ + 1 : ℕ) * ρ' ^ 4 := by
  obtain ⟨u, hu, k, hk, hlt⟩ := exists_besselU_mul_norm_lt hlen
  set β := fRows (u * k * (γ * z))
  set R := β * fromCols (midPerp z) ((z⁻¹).val.val * 𝔰.frameCols)
  have hA : sliceMatP γ z = (frameMatrix u)ᴴ * R.submatrix id (Fintype.equivFin _).symm := by
    rw [sliceMatP, sliceMatN_eq_frameMatrix hu hk γ z]
    ext i j; rfl
  rw [hA, shearR2, rowGS_mul_of_lowerUnitri (fun a b h => conjTranspose_frameMatrix_upper hu h)
    (conjTranspose_frameMatrix_diag hu)]
  refine (shearR2_le_frob2 _).trans ?_
  rw [frob2_submatrix_equiv]
  have hβ : ‖β‖ ≤ ρ' := (norm_fRows_le _).trans hlt.le
  have hsplit : frob2 R = frob2 (β * midPerp z) + frob2 (β * ((z⁻¹).val.val * 𝔰.frameCols)) := by
    simp only [R, Matrix.mul_fromCols, frob2, Fintype.sum_sum_type, fromCols_apply_inl,
      fromCols_apply_inr, Finset.sum_add_distrib]
  have hζ : ‖zeta z‖ ^ 2 ≤ ρ' ^ 2 :=
    (norm_zeta_sq_le z).trans (pow_le_pow_left₀ (norm_nonneg _) (hz _) 2)
  have hP : ‖midPerp z‖ ^ 2 ≤ 1 + ρ' ^ 2 := (norm_midPerp_sq_le z).trans (by linarith)
  have h1 : frob2 (β * midPerp z) ≤ (𝔰.ϱ + 1 : ℕ) * (ρ' ^ 2 * (1 + ρ' ^ 2)) := by
    refine (frob2_le_card_mul _).trans ?_
    rw [Fintype.card_fin]
    gcongr
    calc ‖β * midPerp z‖ ^ 2 ≤ (‖β‖ * ‖midPerp z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mul _ _) 2
      _ = ‖β‖ ^ 2 * ‖midPerp z‖ ^ 2 := by ring
      _ ≤ ρ' ^ 2 * (1 + ρ' ^ 2) := by
          gcongr
  have hF : frob2 ((z⁻¹).val.val * 𝔰.frameCols) ≤ (𝔰.ϱ + 1 : ℕ) * ρ' ^ 2 := by
    rw [frob2_inv_frameCols]
    calc ∑ a, ‖frameVector z a‖ ^ 2 ≤ ∑ _a : Fin (𝔰.ϱ + 1), ρ' ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hz a) 2
      _ = _ := by simp
  have h2 : frob2 (β * ((z⁻¹).val.val * 𝔰.frameCols)) ≤ ρ' ^ 2 * ((𝔰.ϱ + 1 : ℕ) * ρ' ^ 2) := by
    refine (frob2_mul_le _ _).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hβ 2) hF (frob2_nonneg _) (by positivity)
  rw [hsplit]
  have hn : (0 : ℝ) ≤ (𝔰.ϱ + 1 : ℕ) := by positivity
  have hρ2 : ρ' ^ 2 ≤ ρ' ^ 4 := pow_le_pow_right₀ hρ (by norm_num)
  nlinarith

/-- **Corollary 2.4** as stated: `r(𝒜̂(z))² ≤ R̂_*² = 6nρ⁴`. -/
theorem shearR2_sliceMatP_le {γ z : 𝔰.G₁} {ρ' : ℝ} (hρ : 1 ≤ ρ') (hz : z ∈ frameBox ρ')
    (hlen : besselLength (γ * z) ≤ ρ') :
    shearR2 (sliceMatP γ z) ≤ 6 * (𝔰.ϱ + 1 : ℕ) * ρ' ^ 4 := by
  have := shearR2_sliceMatP_le_three hρ hz hlen
  have : (0 : ℝ) ≤ (𝔰.ϱ + 1 : ℕ) * ρ' ^ 4 := by positivity
  linarith

end New.Strip34.Cover
