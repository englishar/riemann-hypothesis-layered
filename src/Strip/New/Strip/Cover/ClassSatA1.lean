module

public import Strip.New.Strip.Cover.ClassSat
public import Strip.New.Strip.Cover.TubeGram
public import Strip.New.Strip.LetterBudget

set_option autoImplicit false

/-! # Lemma A1: a fixer element joining two points of one
σ-level tube lies in the own Levi ball of twice the radius

Write the fixer element as `f = embedH h · n(q)` (`exists_embedH_mul_of_mem_besselFixer`, up to
the order). If `z` and `f z` both lie in `shiftedBall α R σ`, then `‖α q.1‖ ≤ 2R` and
`‖α sk(q.2) αᴴ‖ ≤ (2R)²`, i.e. `n(q)⁻¹ ∈ InLeviBall α⁻¹ (2R)`.

**Skew convention**: `skewM X = ½(X − Xᴴ)` (`SliceLeviS.lean:27`), so
`‖skewM X‖ ≤ ‖X‖` and the cross term is `R·2R`: the `S`-part is `R² + R² + 2R² = 4R² = (2R)²`.
(Without the `½` it would be `6R²`.) The `U(κ)` factor acts on `𝒴` by a unitary on the right and
fixes `𝒮` (`canonY_embedH_mul`, `canonS_embedH_mul`), so it costs nothing.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.BesselSystem

variable {𝔰 : Shape}

lemma mem_unitary_of_U {m : Type*} [Fintype m] [DecidableEq m] (h : U (1 : Matrix m m ℂ)) :
    h.val.val ∈ unitary (Matrix m m ℂ) := by
  have h1 : star h.val.val * 1 * h.val.val = 1 := Matrix.mem_unitaryGroupOf_iff.mp h.property
  rw [Matrix.mul_one] at h1
  exact Unitary.mem_iff.2 ⟨h1, mul_eq_one_comm.1 h1⟩

lemma norm_le_one_of_mem_unitary {m : Type*} [Fintype m] [DecidableEq m] {u : Matrix m m ℂ}
    (hu : u ∈ unitary (Matrix m m ℂ)) : ‖u‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
    have e := CStarRing.norm_star_mul_self (x := (1 : Matrix m m ℂ))
    rw [star_one, Matrix.one_mul] at e
    nlinarith [norm_nonneg (1 : Matrix m m ℂ)]
  have e := CStarRing.norm_star_mul_self (x := u)
  rw [Unitary.star_mul_self_of_mem hu] at e
  nlinarith [norm_nonneg u]

lemma canonY_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    canonY (embedH h * z) = canonY z * (h⁻¹).val.val := by
  have e : embedH h * z = (embedH h⁻¹)⁻¹ * z := by rw [embedH_inv', inv_inv]
  have hE : phiE (embedH h * z) = phiE z := by
    rw [e, phiE, val_inv_mul_inv, Matrix.mul_assoc, embedH_mul_isotropicCols']; rfl
  have hN : nX (embedH h * z) = nX z * (h⁻¹).val.val := by
    rw [e, nX, val_inv_mul_inv, Matrix.mul_assoc, embedH_mul_definiteCols, ← Matrix.mul_assoc]; rfl
  rw [canonY, canonY, hE, hN, Matrix.neg_mul, ← Matrix.mul_assoc]

lemma canonS_embedH_mul (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
    canonS (embedH h * z) = canonS z := by
  have e : embedH h * z = (embedH h⁻¹)⁻¹ * z := by rw [embedH_inv', inv_inv]
  have hE : phiE (embedH h * z) = phiE z := by
    rw [e, phiE, val_inv_mul_inv, Matrix.mul_assoc, embedH_mul_isotropicCols']; rfl
  have hG : gammaStar (embedH h * z) = gammaStar z := by
    rw [e, gammaStar, val_inv_mul_inv, Matrix.mul_assoc, embedH_mul_dualCols']; rfl
  rw [canonS, canonS, phiGramInv, phiGramInv, hE, hG]

lemma mul_skewM_mul_conjTranspose {m k : Type*} [Fintype m] [Fintype k] (A : Matrix k m ℂ)
    (X : Matrix m m ℂ) : A * skewM X * Aᴴ = skewM (A * X * Aᴴ) := by
  simp only [skewM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Lemma A1** (coordinate form). -/
theorem fixer_coords_le_of_shiftedBall (α : GL (Fin 𝔰.ϱ) ℂ) {R : ℝ}
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))
    {z : 𝔰.G₁} (hz : z ∈ shiftedBall α R σ)
    (hfz : embedH h * (unipotentOf q * z) ∈ shiftedBall α R σ) :
    ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * q.1‖ ≤ 2 * R ∧
      ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * skewOfReal q.2 *
        (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ‖ ≤ (2 * R) ^ 2 := by
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  obtain ⟨hY, hS⟩ := hz
  obtain ⟨hY', hS'⟩ := hfz
  rw [canonY_embedH_mul, canonY_unip_mul] at hY'
  rw [canonS_embedH_mul, canonS_unip_mul] at hS'
  have hR : 0 ≤ R := (norm_nonneg _).trans hY
  have hu : ‖h.val.val‖ ≤ 1 := norm_le_one_of_mem_unitary (mem_unitary_of_U h)
  have hhinv : (h⁻¹).val.val * h.val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  -- `‖A(Y+q₁)‖ ≤ R`
  have hY2 : ‖A * (canonY z + q.1)‖ ≤ R := by
    have e2 : A * (canonY z + q.1) = (A * ((canonY z + q.1) * (h⁻¹).val.val)) * h.val.val := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hhinv, Matrix.mul_one]
    rw [e2]
    calc _ ≤ ‖A * ((canonY z + q.1) * (h⁻¹).val.val)‖ * ‖h.val.val‖ := l2_opNorm_mul _ _
      _ ≤ R * 1 := by
          gcongr
      _ = R := mul_one R
  have hq1 : ‖A * q.1‖ ≤ 2 * R := by
    have e : A * q.1 = A * (canonY z + q.1) - A * canonY z := by rw [Matrix.mul_add]; abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨hq1, ?_⟩
  have hc : ‖A * skewM (canonY z * q.1ᴴ) * Aᴴ‖ ≤ R * (2 * R) := by
    rw [mul_skewM_mul_conjTranspose]
    refine (norm_skewM_le _).trans ?_
    have e : A * (canonY z * q.1ᴴ) * Aᴴ = (A * canonY z) * (A * q.1)ᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_mul hY hq1 (norm_nonneg _) hR
  have e : A * skewOfReal q.2 * Aᴴ = (A * canonS z * Aᴴ - σ) -
      (A * (canonS z - skewM (canonY z * q.1ᴴ) - skewOfReal q.2) * Aᴴ - σ) -
        A * skewM (canonY z * q.1ᴴ) * Aᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  calc _ ≤ ‖(A * canonS z * Aᴴ - σ) -
        (A * (canonS z - skewM (canonY z * q.1ᴴ) - skewOfReal q.2) * Aᴴ - σ)‖ +
          ‖A * skewM (canonY z * q.1ᴴ) * Aᴴ‖ := norm_sub_le _ _
    _ ≤ (R ^ 2 + R ^ 2) + R * (2 * R) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hS hS')
    _ = (2 * R) ^ 2 := by ring

/-- **Lemma A1** (Levi-ball form): `n(q)⁻¹` lies in the Levi ball of `α⁻¹` with radius `2R`. -/
theorem inLeviBall_of_shiftedBall (α : GL (Fin 𝔰.ϱ) ℂ) {R : ℝ}
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))
    {z : 𝔰.G₁} (hz : z ∈ shiftedBall α R σ)
    (hfz : embedH h * (unipotentOf q * z) ∈ shiftedBall α R σ) :
    InLeviBall (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ)) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (2 * R)
      (unipotentOf q)⁻¹ := by
  obtain ⟨h1, h2⟩ := fixer_coords_le_of_shiftedBall α σ q h hz hfz
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  set B := ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  have hBA : B * A = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hBA' : Aᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, hBA, conjTranspose_one]
  refine ⟨q, A * q.1, A * skewOfReal q.2 * Aᴴ, rfl, ?_, ?_, h1, h2⟩
  · rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  · simp only [← Matrix.mul_assoc, hBA, Matrix.one_mul]
    rw [Matrix.mul_assoc, hBA', Matrix.mul_one]

end New.Strip34.Cover
