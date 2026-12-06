module

public import Strip.New.Strip.Cover.SliceLevi

set_option autoImplicit false

/-! # Cover (part 6): Theorem 2.5, the `S`-part of the own Levi ball

(planned route, bypasses `Γ⁰` and `Ŝ`).

* `canonS z = skew(Φ_E⁺ Γ*)` (Theorem 1.1, the `S`-coordinate of `u_z = n(−𝒴, −𝒮)`),
  `projE z = Π = Φ_E Φ_E⁺`.
* `levi_S_conj`: `D 𝒮 Dᴴ = skew(β Π Γ* Φ_Eᴴ βᴴ)` for any `β`, `D = βΦ_E`.
* `resid_eq`: `(1 − Π) Γ* Φ_Eᴴ = (1 − Π)(J + ζζᴴ) Π + N^⊥ 𝒴ᴴ Φ_Eᴴ` (from `J_eq_cols`).
* **`levi_S_eq`**: `D𝒮Dᴴ = skew(βΓ*Φ_Eᴴβᴴ) − skew(β(1−Π)(J+ζζᴴ)Πβᴴ) − skew(β N^⊥ (D𝒴)ᴴ)`.
* **`leviS_first_eq`** at `γ = γ_Z`: `skew(βΓ*Φ_Eᴴβᴴ) = −skew(ξ (βζ) e_nᴴ)` (Lemma 2.3 (3), `L e_n = e_n`).
* **`norm_levi_S_le`**: on a slice point of `γ_Z`, `‖D𝒮Dᴴ‖ ≤ 9ρ⁴` (paper: 5.5ρ⁴); export `exists_levi`.
-/

@[expose] public section

noncomputable section
open Matrix Fin Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape}

/-- `skew(A) = (A − Aᴴ)/2`. -/
def skewM {m : Type*} (A : Matrix m m ℂ) : Matrix m m ℂ := (2⁻¹ : ℂ) • (A - Aᴴ)

lemma skewM_sub {m : Type*} (A B : Matrix m m ℂ) : skewM (A - B) = skewM A - skewM B := by
  simp only [skewM, conjTranspose_sub, ← smul_sub]; congr 1; abel

lemma skewM_conj {m l : Type*} [Fintype m] [Fintype l] (L : Matrix l m ℂ) (A : Matrix m m ℂ) :
    skewM (L * A * Lᴴ) = L * skewM A * Lᴴ := by
  simp only [skewM, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

lemma norm_skewM_le {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ‖skewM A‖ ≤ ‖A‖ := by
  rw [skewM, norm_smul]
  have h := norm_sub_le A Aᴴ
  rw [l2_opNorm_conjTranspose] at h
  have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  rw [this]; linarith [norm_nonneg (A - Aᴴ)]

/-- `G⁻¹ = (Φ_Eᴴ Φ_E)⁻¹`. -/
def phiGramInv (z : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := ((phiE z)ᴴ * phiE z)⁻¹

/-- `Π = Φ_E Φ_E⁺`. -/
def projE (z : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := phiE z * phiGramInv z * (phiE z)ᴴ

/-- **`𝒮(z) = skew(Φ_E⁺ Γ*(z))`** (Theorem 1.1; `u_z = n(−𝒴(z), −𝒮(z))`). -/
def canonS (z : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := skewM (phiGramInv z * (phiE z)ᴴ * gammaStar z)

lemma phiGramInv_conjTranspose (z : 𝔰.G₁) : (phiGramInv z)ᴴ = phiGramInv z := by
  rw [phiGramInv, conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose]

lemma phiGramInv_mul (z : 𝔰.G₁) : phiGramInv z * ((phiE z)ᴴ * phiE z) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_phiE_gram z))

lemma canonY_eq (z : 𝔰.G₁) : canonY z = -(phiGramInv z * (phiE z)ᴴ * nX z) := rfl

lemma projE_conjTranspose (z : 𝔰.G₁) : (projE z)ᴴ = projE z := by
  simp only [projE, conjTranspose_mul, conjTranspose_conjTranspose, phiGramInv_conjTranspose,
    Matrix.mul_assoc]

lemma projE_mul_phiE (z : 𝔰.G₁) : projE z * phiE z = phiE z := by
  rw [projE, Matrix.mul_assoc, Matrix.mul_assoc, phiGramInv_mul, Matrix.mul_one]

lemma phiE_conj_mul_projE (z : 𝔰.G₁) : (phiE z)ᴴ * projE z = (phiE z)ᴴ := by
  have h := congrArg conjTranspose (projE_mul_phiE z)
  rwa [conjTranspose_mul, projE_conjTranspose] at h

lemma projE_mul_projE (z : 𝔰.G₁) : projE z * projE z = projE z := by
  nth_rewrite 1 [projE]
  rw [Matrix.mul_assoc (phiE z * phiGramInv z), phiE_conj_mul_projE]; rfl

lemma one_sub_projE_mul_phiE (z : 𝔰.G₁) : (1 - projE z) * phiE z = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, projE_mul_phiE, sub_self]

lemma one_sub_projE_mul_nX (z : 𝔰.G₁) : (1 - projE z) * nX z = midPerp z := by
  rw [midPerp, canonY_eq, Matrix.sub_mul, Matrix.one_mul, projE]
  simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]

lemma nX_conj_mul_projE (z : 𝔰.G₁) : (nX z)ᴴ * projE z = -((canonY z)ᴴ * (phiE z)ᴴ) := by
  rw [canonY_eq, conjTranspose_neg, Matrix.neg_mul, neg_neg, projE]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, phiGramInv_conjTranspose,
    Matrix.mul_assoc]

/-- `D 𝒮 Dᴴ = skew(β Π Γ* Φ_Eᴴ βᴴ)` for every `β`, `D = β Φ_E`. -/
theorem levi_S_conj {m : Type*} [Fintype m] (β : Matrix m 𝔰.BesselIndex ℂ) (z : 𝔰.G₁) :
    β * phiE z * canonS z * (β * phiE z)ᴴ =
      skewM (β * projE z * gammaStar z * (phiE z)ᴴ * βᴴ) := by
  have e : β * projE z * gammaStar z * (phiE z)ᴴ * βᴴ =
      (β * phiE z) * (phiGramInv z * (phiE z)ᴴ * gammaStar z) * (β * phiE z)ᴴ := by
    simp only [projE, conjTranspose_mul, Matrix.mul_assoc]
  rw [e, skewM_conj, canonS]

/-- `(1 − Π) Γ* Φ_Eᴴ = (1 − Π)(J + ζζᴴ) Π + N^⊥ 𝒴ᴴ Φ_Eᴴ`. -/
theorem resid_eq (z : 𝔰.G₁) :
    (1 - projE z) * gammaStar z * (phiE z)ᴴ =
      (1 - projE z) * (𝔰.J₁ + zeta z * (zeta z)ᴴ) * projE z +
        midPerp z * (canonY z)ᴴ * (phiE z)ᴴ := by
  have hJ : 𝔰.J₁ + zeta z * (zeta z)ᴴ = phiE z * (gammaStar z)ᴴ + gammaStar z * (phiE z)ᴴ +
      nX z * (nX z)ᴴ := by rw [J_eq_cols z]; abel
  have h1 : (1 - projE z) * (phiE z * (gammaStar z)ᴴ) * projE z = 0 := by
    rw [← Matrix.mul_assoc, one_sub_projE_mul_phiE]; simp
  have h2 : (1 - projE z) * (gammaStar z * (phiE z)ᴴ) * projE z =
      (1 - projE z) * gammaStar z * (phiE z)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, phiE_conj_mul_projE, ← Matrix.mul_assoc]
  have h3 : (1 - projE z) * (nX z * (nX z)ᴴ) * projE z = -(midPerp z * (canonY z)ᴴ * (phiE z)ᴴ) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nX_conj_mul_projE, ← Matrix.mul_assoc,
      one_sub_projE_mul_nX]
    simp [Matrix.mul_assoc]
  rw [hJ, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h1, h2, h3]
  abel

/-- **Theorem 2.5, `S`-part, the identity** (any `β`; `D = βΦ_E`, `Y″ = D𝒴`):
`D𝒮Dᴴ = skew(βΓ*Φ_Eᴴβᴴ) − skew(β(1−Π)(J+ζζᴴ)Πβᴴ) − skew(β N^⊥ Y″ᴴ)`. -/
theorem levi_S_eq {m : Type*} [Fintype m] (β : Matrix m 𝔰.BesselIndex ℂ) (z : 𝔰.G₁) :
    β * phiE z * canonS z * (β * phiE z)ᴴ =
      skewM (β * gammaStar z * (phiE z)ᴴ * βᴴ) -
        skewM (β * (1 - projE z) * (𝔰.J₁ + zeta z * (zeta z)ᴴ) * projE z * βᴴ) -
        skewM (β * midPerp z * (β * phiE z * canonY z)ᴴ) := by
  rw [levi_S_conj, ← skewM_sub, ← skewM_sub]
  congr 1
  have hr := congrArg (fun M => β * M * βᴴ) (resid_eq z)
  have e1 : β * projE z * gammaStar z * (phiE z)ᴴ * βᴴ =
      β * gammaStar z * (phiE z)ᴴ * βᴴ - β * ((1 - projE z) * gammaStar z * (phiE z)ᴴ) * βᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]; abel
  rw [e1, hr]
  simp only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-! ### At `γ = γ_Z`: the first term, and the bound -/

/-- `e_n ∈ ℂ^{n × 1}`. -/
def enCol (𝔰 : Shape) : Matrix (Fin (𝔰.ϱ + 1)) Unit ℂ := inclMatrix ℂ fun _ : Unit => last 𝔰.ϱ

lemma norm_enCol_le : ‖enCol 𝔰‖ ≤ 1 := norm_inclMatrix_le_one fun _ _ _ => rfl

/-- `L_u e_n = e_n` (`L_u` lower unitriangular). -/
lemma frameMatrix_inv_mul_enCol {u : 𝔰.G₁} (hu : u ∈ besselU) :
    ((frameMatrix u)ᴴ)⁻¹ * enCol 𝔰 = enCol 𝔰 := by
  have h : (frameMatrix u)ᴴ * enCol 𝔰 = enCol 𝔰 := by
    have he : ∀ i, ((frameMatrix u)ᴴ * enCol 𝔰) i () = (frameMatrix u)ᴴ i (last 𝔰.ϱ) := by
      intro i; simp [enCol, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
    ext i ⟨⟩
    rw [he]
    by_cases hi : i = last 𝔰.ϱ
    · subst hi; rw [conjTranspose_frameMatrix_diag hu]; simp [enCol, inclMatrix, Matrix.one_apply]
    · rw [conjTranspose_frameMatrix_upper hu (lt_of_le_of_ne (le_last i) hi)]
      simp [enCol, inclMatrix, Matrix.one_apply, hi]
  have hM : IsUnit ((frameMatrix u)ᴴ).det := by
    rw [det_conjTranspose, det_frameMatrix hu]; simp
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.one_mul]

/-- **Lemma 2.3 (3)** in matrix form: `skew(𝔈̂ Z_Eᴴ) = −skew(ξ 𝔷̂ e_nᴴ)`. -/
theorem skew_eHat_matrix {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    skewM (fRows (gramSection Z) * 𝔰.dualCols * (fRows (gramSection Z) * 𝔰.isotropicCols)ᴴ) =
      -skewM (invCorner Z • (fRows (gramSection Z) * 𝔰.zCol * (enCol 𝔰)ᴴ)) := by
  have hE : ∀ i a, (fRows (gramSection Z) * 𝔰.dualCols) i a = fRows (gramSection Z) i (eStar a) := by
    intro i a; simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]
  have hI : ∀ j a, (fRows (gramSection Z) * 𝔰.isotropicCols) j a = Z j a.castSucc := by
    intro j a; rw [fRows_mul_isotropicCols_apply, realFrameGram_gramSection hZ]
  have hz : ∀ i j, (fRows (gramSection Z) * 𝔰.zCol * (enCol 𝔰)ᴴ) i j =
      Z i (last 𝔰.ϱ) * (if j = last 𝔰.ϱ then 1 else 0) := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_unique, fRows_mul_zCol_apply, realFrameGram_gramSection hZ]
    simp [enCol, inclMatrix, Matrix.one_apply, eq_comm]
  have hP : ∀ i j, (fRows (gramSection Z) * 𝔰.dualCols * (fRows (gramSection Z) * 𝔰.isotropicCols)ᴴ) i j =
      ∑ a : Fin 𝔰.ϱ, fRows (gramSection Z) i (eStar a) * starRingEnd ℂ (Z j a.castSucc) := by
    intro i j; rw [Matrix.mul_apply]; simp only [conjTranspose_apply, hE, hI]; rfl
  ext i j
  have h := skew_eHat_mul_ZE hZ i j
  simp only [skewM, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, conjTranspose_apply,
    hP, hz, smul_eq_mul]
  simp only [RCLike.star_def] at h ⊢
  rw [h]
  split_ifs <;> simp only [map_mul, map_one, map_zero] <;> ring

/-- At `γ = γ_Z`: `skew(β Γ* Φ_Eᴴ βᴴ) = −skew(ξ (βζ) e_nᴴ)`. -/
theorem leviS_first_eq {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {u k : 𝔰.G₁} (hu : u ∈ besselU)
    (hk : k ∈ besselH) (z : 𝔰.G₁) :
    skewM (fRows (u * k * (gramSection Z * z)) * gammaStar z * (phiE z)ᴴ *
        (fRows (u * k * (gramSection Z * z)))ᴴ) =
      -skewM (invCorner Z • (fRows (u * k * (gramSection Z * z)) * zeta z * (enCol 𝔰)ᴴ)) := by
  set γ := gramSection Z
  set β := fRows (u * k * (γ * z))
  set L := ((frameMatrix u)ᴴ)⁻¹
  obtain ⟨hΦ, hζ⟩ := phiE_slice_eq hu hk γ z
  have hΓ : β * gammaStar z = L * (fRows γ * 𝔰.dualCols) := by
    simp only [β, fRows_besselU_mul_H hu hk, fRows_mul, gammaStar, Matrix.mul_assoc,
      ← Matrix.mul_assoc z.val.val, val_mul_val_inv, Matrix.one_mul]
    rfl
  have e : β * gammaStar z * (phiE z)ᴴ * βᴴ =
      L * (fRows γ * 𝔰.dualCols * (fRows γ * 𝔰.isotropicCols)ᴴ) * Lᴴ := by
    rw [Matrix.mul_assoc (β * gammaStar z), ← conjTranspose_mul, hΦ, hΓ]
    simp only [L, conjTranspose_mul, Matrix.mul_assoc]
  rw [e, skewM_conj, skew_eHat_matrix hZ, Matrix.mul_neg, Matrix.neg_mul, ← skewM_conj]
  congr 2
  rw [hζ]
  conv_rhs => rw [← frameMatrix_inv_mul_enCol hu]
  simp only [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul, Matrix.mul_assoc]
  rfl

lemma norm_le_one_of_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hH : Pᴴ = P) (hI : P * P = P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [hH, hI] at h
  nlinarith [norm_nonneg P]

lemma norm_projE_le (z : 𝔰.G₁) : ‖projE z‖ ≤ 1 :=
  norm_le_one_of_proj (projE_conjTranspose z) (projE_mul_projE z)

lemma norm_one_sub_projE_le (z : 𝔰.G₁) : ‖1 - projE z‖ ≤ 1 := by
  refine norm_le_one_of_proj ?_ ?_
  · rw [conjTranspose_sub, conjTranspose_one, projE_conjTranspose]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, projE_mul_projE,
      sub_self, sub_zero]

lemma norm_midPerp_le_two {z : 𝔰.G₁} {ρ' : ℝ} (hρ : 1 ≤ ρ') (hζ : ‖zeta z‖ ≤ ρ') :
    ‖midPerp z‖ ≤ 2 * ρ' := by
  have hP : ‖midPerp z‖ ≤ √(1 + ρ' ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (midPerp z))]
    exact Real.sqrt_le_sqrt ((norm_midPerp_sq_le z).trans (by nlinarith [norm_nonneg (zeta z)]))
  have hs : √(1 + ρ' ^ 2) ≤ 2 * ρ' := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  exact hP.trans hs

/-- **Theorem 2.5 (2), `S`-part**: at `γ = γ_Z`, `‖D 𝒮(z) Dᴴ‖ ≤ 9ρ⁴` (`D = βΦ_E`, `‖β‖ ≤ ρ`,
`|ζ(z)| ≤ ρ`, `ρ ≥ 1`). Paper: `5.5ρ⁴`. -/
theorem norm_levi_S_le {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {u k : 𝔰.G₁} (hu : u ∈ besselU)
    (hk : k ∈ besselH) {z : 𝔰.G₁} {ρ' : ℝ} (hρ : 1 ≤ ρ')
    (hβ : ‖fRows (u * k * (gramSection Z * z))‖ ≤ ρ') (hζ : ‖zeta z‖ ≤ ρ') :
    ‖fRows (u * k * (gramSection Z * z)) * phiE z * canonS z *
        (fRows (u * k * (gramSection Z * z)) * phiE z)ᴴ‖ ≤ 9 * ρ' ^ 4 := by
  set β := fRows (u * k * (gramSection Z * z))
  rw [levi_S_eq, levi_Y_eq hZ hu hk z, leviS_first_eq hZ hu hk z]
  have hξ : ‖invCorner Z‖ ≤ 1 := by
    have := oneSubNormSqInvCorner_pos hZ
    unfold oneSubNormSqInvCorner at this; nlinarith [norm_nonneg (invCorner Z)]
  have t1 : ‖-skewM (invCorner Z • (β * zeta z * (enCol 𝔰)ᴴ))‖ ≤ 1 * (ρ' * ρ' * 1) := by
    rw [norm_neg]
    refine (norm_skewM_le _).trans ?_
    rw [norm_smul]
    refine mul_le_mul hξ ?_ (norm_nonneg _) zero_le_one
    refine (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans
      (mul_le_mul hβ hζ (norm_nonneg _) (by linarith))) ?_ (norm_nonneg _) (by positivity))
    rw [l2_opNorm_conjTranspose]; exact norm_enCol_le
  have hJ : ‖𝔰.J₁ + zeta z * (zeta z)ᴴ‖ ≤ 1 + ρ' * ρ' := by
    refine (norm_add_le _ _).trans (add_le_add norm_J₁_le ((l2_opNorm_mul _ _).trans ?_))
    rw [l2_opNorm_conjTranspose]; exact mul_le_mul hζ hζ (norm_nonneg _) (by linarith)
  have hA := norm_one_sub_projE_le z
  have hC := norm_projE_le z
  have hβ' : ‖βᴴ‖ ≤ ρ' := by rw [l2_opNorm_conjTranspose]; exact hβ
  have t2 : ‖skewM (β * (1 - projE z) * (𝔰.J₁ + zeta z * (zeta z)ᴴ) * projE z * βᴴ)‖ ≤
      ρ' * 1 * (1 + ρ' * ρ') * 1 * ρ' := by
    refine (norm_skewM_le _).trans ?_
    calc _ ≤ ‖β‖ * ‖1 - projE z‖ * ‖𝔰.J₁ + zeta z * (zeta z)ᴴ‖ * ‖projE z‖ * ‖βᴴ‖ := by
          refine (l2_opNorm_mul _ _).trans ?_; gcongr
          refine (l2_opNorm_mul _ _).trans ?_; gcongr
          refine (l2_opNorm_mul _ _).trans ?_; gcongr
          exact l2_opNorm_mul _ _
      _ ≤ _ := by gcongr
  have hY := norm_leviY_le hZ hρ hβ hζ
  have hN : ‖β * midPerp z‖ ≤ ρ' * (2 * ρ') :=
    (l2_opNorm_mul _ _).trans (mul_le_mul hβ (norm_midPerp_le_two hρ hζ) (norm_nonneg _) (by linarith))
  have t3 : ‖skewM (β * midPerp z * (leviY Z β z)ᴴ)‖ ≤ ρ' * (2 * ρ') * (3 * ρ' ^ 2) := by
    refine (norm_skewM_le _).trans ((l2_opNorm_mul _ _).trans ?_)
    rw [l2_opNorm_conjTranspose]
    exact mul_le_mul hN hY (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ?_
  have s2 := norm_sub_le (-skewM (invCorner Z • (β * zeta z * (enCol 𝔰)ᴴ)))
    (skewM (β * (1 - projE z) * (𝔰.J₁ + zeta z * (zeta z)ᴴ) * projE z * βᴴ))
  have h2 : ρ' ^ 2 ≤ ρ' ^ 4 := pow_le_pow_right₀ hρ (by norm_num)
  nlinarith

/-- **Theorem 2.5 (1)–(2), export**: every slice point of `γ_Z` has `u ∈ besselU`, `h ∈ besselH`
with `β = 𝔉(u h γ_Z z)`, `‖β‖ < ρ`, `D = βΦ_E = L_u Z_E`, `D𝒴 = Y″`, `‖Y″‖ ≤ 3ρ²`,
`‖D𝒮Dᴴ‖ ≤ 9ρ⁴`. -/
theorem exists_levi {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {z : 𝔰.G₁} {ρ' : ℝ} (hρ : 1 ≤ ρ')
    (hz : z ∈ frameBox ρ') (hlen : besselLength (gramSection Z * z) ≤ ρ') :
    ∃ u : 𝔰.G₁, u ∈ besselU ∧ ∃ k : 𝔰.G₁, k ∈ besselH ∧
      ‖fRows (u * k * (gramSection Z * z))‖ < ρ' ∧
      fRows (u * k * (gramSection Z * z)) * phiE z =
        ((frameMatrix u)ᴴ)⁻¹ * (fRows (gramSection Z) * 𝔰.isotropicCols) ∧
      fRows (u * k * (gramSection Z * z)) * phiE z * canonY z =
        leviY Z (fRows (u * k * (gramSection Z * z))) z ∧
      ‖leviY Z (fRows (u * k * (gramSection Z * z))) z‖ ≤ 3 * ρ' ^ 2 ∧
      ‖fRows (u * k * (gramSection Z * z)) * phiE z * canonS z *
        (fRows (u * k * (gramSection Z * z)) * phiE z)ᴴ‖ ≤ 9 * ρ' ^ 4 := by
  obtain ⟨u, hu, k, hk, hβ, hΦ, hY, hYn⟩ := exists_levi_Y hZ hρ hz hlen
  have hζ : ‖zeta z‖ ≤ ρ' := by
    have h := (norm_zeta_sq_le z).trans (pow_le_pow_left₀ (norm_nonneg _) (hz 𝔰.top) 2)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h
  exact ⟨u, hu, k, hk, hβ, hΦ, hY, hYn, norm_levi_S_le hZ hu hk hρ hβ.le hζ⟩

end New.Strip34.Cover
