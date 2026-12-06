module

public import Strip.New.Strip.Cover.LetterOfCell
public import Strip.New.Strip.Cover.CellQinv
public import Strip.New.Strip.Cover.TubeFields

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Merge item 1, batch 5: the column envelopes of `y′⁻¹` (A_rad input)

For `y′ = ℓ(U₀)⁻¹ y` with `U₀` unitary, `y′⁻¹ = y⁻¹ ℓ(U₀)`:
* e-columns: `(Φ_E(y) U₀)_{a,i}`, `|·|² ≤ ϱρ²` on `frameBox ρ` (Cauchy–Schwarz);
* z-column: `(y⁻¹ z)_a`, `|·|² ≤ ρ²`;
* e*-columns: `(Γ*(y) U₀)_{a,i}`, `|·|² ≤ λ_i` when `Γ*ᴴΓ* ≤ Q`, `U₀ᴴQU₀ = diag λ`;
* x-columns: `≤ ‖y′‖`. -/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ
local notation "Mϱ" => Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ

lemma inv_leviInv_mul_val (U₀ : GL (Fin 𝔰.ϱ) ℂ) (y : 𝔰.G₁) :
    (((leviElement U₀)⁻¹ * y)⁻¹ : 𝔰.G₁).val.val = (y⁻¹ : 𝔰.G₁).val.val * leviMatrix U₀ := by
  rw [_root_.mul_inv_rev, inv_inv]; rfl

lemma mul_inl_apply (M : 𝕄) (a : 𝔰.BesselIndex) (i : Fin 𝔰.ϱ) :
    M a (Sum.inl i) = (M * 𝔰.isotropicCols) a i := by
  simp [Matrix.mul_apply, inclMatrix, Matrix.one_apply]

lemma sum_normSq_col_unitary {U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hU : Uᴴ * U = 1)
    (i : Fin 𝔰.ϱ) : ∑ k, ‖U k i‖ ^ 2 = 1 := by
  have h := congrArg (fun M ↦ (M i i).re) hU
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **e-columns**: `|(Φ_E U₀)_{a,i}|² ≤ ϱρ²`. -/
theorem normSq_movedE_mul_unitary_le {ρ : ℝ} {y : 𝔰.G₁} (hy : y ∈ frameBox ρ)
    {U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hU : Uᴴ * U = 1) (a : 𝔰.BesselIndex) (i : Fin 𝔰.ϱ) :
    ‖(movedE y * U) a i‖ ^ 2 ≤ 𝔰.ϱ * ρ ^ 2 := by
  have hE : ∀ k, ‖movedE y a k‖ ≤ ρ := fun k ↦ by
    have h1 := PiLp.norm_apply_le (frameVector y (Fin.castSucc k)) a
    have e : movedE y a k = (frameVector y (Fin.castSucc k)).ofLp a := by
      simp [movedE, frameVector, inclMatrix, Matrix.mul_apply, Shape.besselFrame, Matrix.one_apply]
    rw [e]; exact h1.trans (hy _)
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hE ⟨0, by
    rcases Nat.eq_zero_or_pos 𝔰.ϱ with h | h
    · exact absurd i.2 (by omega)
    · exact h⟩)
  calc ‖(movedE y * U) a i‖ ^ 2 = ‖∑ k, movedE y a k * U k i‖ ^ 2 := by rw [Matrix.mul_apply]
    _ ≤ (∑ k, ‖movedE y a k‖ * ‖U k i‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ (∑ k, ‖movedE y a k‖ ^ 2) * ∑ k, ‖U k i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ _k : Fin 𝔰.ϱ, ρ ^ 2) * 1 := by
        rw [sum_normSq_col_unitary hU]
        gcongr with k
        exact hE k
    _ = 𝔰.ϱ * ρ ^ 2 := by simp

lemma GL_inv_conjTranspose_of_unitary {U₀ : GL (Fin 𝔰.ϱ) ℂ} (hU : (U₀ : Mϱ)ᴴ * (U₀ : Mϱ) = 1) :
    ((U₀⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Mϱ)ᴴ = (U₀ : Mϱ) := by
  rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv hU, conjTranspose_conjTranspose]

/-- **The column envelope** of `y′⁻¹ = y⁻¹ℓ(U₀)`. -/
theorem colEnv_of_piece {ρ RA : ℝ} {y : 𝔰.G₁} (hy : y ∈ frameBox ρ)
    {U₀ : GL (Fin 𝔰.ϱ) ℂ} (hU : (U₀ : Mϱ)ᴴ * (U₀ : Mϱ) = 1)
    (hRA : ‖(((leviElement U₀)⁻¹ * y)⁻¹ : 𝔰.G₁).val.val‖ ≤ RA)
    {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} {lam : Fin 𝔰.ϱ → ℝ}
    (hQ : (dualFrame y)ᴴ * dualFrame y ≤ Q)
    (heig : (U₀ : Mϱ)ᴴ * Q * (U₀ : Mϱ) = diagonal fun i ↦ (lam i : ℂ))
    (a d' : 𝔰.BesselIndex) :
    ‖(((leviElement U₀)⁻¹ * y)⁻¹ : 𝔰.G₁).val.val a d'‖ ^ 2 ≤ colEnvSq ρ RA lam d' := by
  rw [inv_leviInv_mul_val] at hRA ⊢
  set M := (y⁻¹ : 𝔰.G₁).val.val * leviMatrix U₀
  have hMRA : ‖M‖ ≤ RA := hRA
  rcases d' with i | ((k | u) | i)
  · -- e-column
    have e : M a (Sum.inl i) = (movedE y * (U₀ : Mϱ)) a i := by
      rw [mul_inl_apply M a i, Matrix.mul_assoc, leviMatrix_mul_isotropicCols', ← Matrix.mul_assoc]; rfl
    rw [e]; exact normSq_movedE_mul_unitary_le hy hU a i
  · -- x-column
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_apply_le_l2_opNorm M a _).trans hMRA) 2
  · -- z-column
    have e : M a (Sum.inr (Sum.inl (Sum.inr u))) = (frameVector y 𝔰.top).ofLp a := by
      have hz : M * 𝔰.zCol = (y⁻¹ : 𝔰.G₁).val.val * 𝔰.zCol := by
        rw [Matrix.mul_assoc]; congr 1
        simp [leviMatrix, Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
          isotropicCols_zCol, dualCols_zCol]
      have h1 : M a (Sum.inr (Sum.inl (Sum.inr u))) = (M * 𝔰.zCol) a () := by
        simp [Matrix.mul_apply, inclMatrix, Matrix.one_apply, Shape.z]
      rw [h1, hz]
      simp [frameVector, inclMatrix, Matrix.mul_apply, Shape.z,
        Matrix.one_apply]
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ a).trans (hy _)) 2
  · -- e*-column
    have e : M a (Sum.inr (Sum.inr i)) = (dualFrame y * (U₀ : Mϱ)) a i := by
      have h1 : M a (Sum.inr (Sum.inr i)) = (M * 𝔰.dualCols) a i := by
        simp [Matrix.mul_apply, inclMatrix, Matrix.one_apply]
      rw [h1, Matrix.mul_assoc, leviMatrix_mul_dualCols_gen, GL_inv_conjTranspose_of_unitary hU,
        ← Matrix.mul_assoc]; rfl
    rw [e]; exact normSq_dualFrame_entry_le y hQ heig a i


/-! ### Rows via `g = J (g⁻¹)ᴴ J` -/

/-- The `e ↔ e*` swap of the Bessel index. -/
def swapIdx : 𝔰.BesselIndex → 𝔰.BesselIndex
  | Sum.inl i => Sum.inr (Sum.inr i)
  | Sum.inr (Sum.inl m) => Sum.inr (Sum.inl m)
  | Sum.inr (Sum.inr i) => Sum.inl i

lemma norm_J₁_mul_apply (A : 𝕄) (c b : 𝔰.BesselIndex) :
    ‖(𝔰.J₁ * A) c b‖ = ‖A (swapIdx c) b‖ := by
  rw [J₁_eq]
  rcases c with i | ((k | u) | i) <;>
    simp [swapIdx, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_apply, inclMatrix,
      Matrix.one_apply, Shape.z, Shape.indexX₀, Fintype.sum_sum_type]

lemma norm_mul_J₁_apply (A : 𝕄) (c b : 𝔰.BesselIndex) :
    ‖(A * 𝔰.J₁) c b‖ = ‖A c (swapIdx b)‖ := by
  rw [J₁_eq]
  rcases b with i | ((k | u) | i) <;>
    simp [swapIdx, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_apply,
      inclMatrix, Matrix.one_apply, Shape.z, Shape.indexX₀, Fintype.sum_sum_type]

/-- `|g_{c,b}| = |(g⁻¹)_{σb,σc}|`. -/
lemma norm_val_apply_eq_inv (g : 𝔰.G₁) (c b : 𝔰.BesselIndex) :
    ‖(g : 𝔰.G₁).val.val c b‖ = ‖(g⁻¹ : 𝔰.G₁).val.val (swapIdx b) (swapIdx c)‖ := by
  have h := val_inv_eq_J₁ g⁻¹
  rw [inv_inv] at h
  have h' : (g : 𝔰.G₁).val.val = 𝔰.J₁ * ((g⁻¹ : 𝔰.G₁) : 𝕄)ᴴ * 𝔰.J₁ := h
  rw [h', norm_mul_J₁_apply, norm_J₁_mul_apply, conjTranspose_apply, norm_star]

/-- **The row envelope** of `y′ = ℓ(U₀)⁻¹y`, from the column envelope of `y′⁻¹`. -/
theorem rowEnv_of_piece {ρ RA : ℝ} {y : 𝔰.G₁} (hy : y ∈ frameBox ρ)
    {U₀ : GL (Fin 𝔰.ϱ) ℂ} (hU : (U₀ : Mϱ)ᴴ * (U₀ : Mϱ) = 1)
    (hRA : ‖(((leviElement U₀)⁻¹ * y)⁻¹ : 𝔰.G₁).val.val‖ ≤ RA)
    {Q : Mϱ} {lam : Fin 𝔰.ϱ → ℝ} (hQ : (dualFrame y)ᴴ * dualFrame y ≤ Q)
    (heig : (U₀ : Mϱ)ᴴ * Q * (U₀ : Mϱ) = diagonal fun i ↦ (lam i : ℂ))
    (c b : 𝔰.BesselIndex) :
    ‖(((leviElement U₀)⁻¹ * y) : 𝔰.G₁).val.val c b‖ ^ 2 ≤ rowEnvSq ρ RA lam c := by
  rw [norm_val_apply_eq_inv]
  refine (colEnv_of_piece hy hU hRA hQ heig _ _).trans (le_of_eq ?_)
  rcases c with i | ((k | u) | i) <;> rfl


/-- **`A_rad` on a piece** at the envelope radii `REnv`: on `A ⊆ frameBox ρ` with
`Γ*ᴴΓ* ≤ Q`, `U₀ᴴQU₀ = diag λ` (`U₀` unitary) and `‖ℓ(U₀)⁻¹y‖ ≤ RA`. -/
theorem A_rad_of_piece {ρ RA : ℝ} (hRA0 : 0 ≤ RA) {A : Set 𝔰.G₁} (hAρ : A ⊆ frameBox ρ)
    {U₀ : GL (Fin 𝔰.ϱ) ℂ} (hU : (U₀ : Mϱ)ᴴ * (U₀ : Mϱ) = 1)
    (hnorm : ∀ y ∈ A, ‖(((leviElement U₀)⁻¹ * y) : 𝔰.G₁).val.val‖ ≤ RA)
    {Q : Mϱ} {lam : Fin 𝔰.ϱ → ℝ} (hQ : ∀ y ∈ A, (dualFrame y)ᴴ * dualFrame y ≤ Q)
    (heig : (U₀ : Mϱ)ᴴ * Q * (U₀ : Mϱ) = diagonal fun i ↦ (lam i : ℂ)) :
    ∀ y ∈ A, ∀ l : 𝔰.ConvolutionDerivIndex,
      ‖((leviElement U₀)⁻¹ * y)⁻¹.val l.1.1 l.2.2‖ * ‖((leviElement U₀)⁻¹ * y).val l.2.1 l.1.2‖ ≤
        REnv ρ RA lam l ^ 2 := by
  have hinvRA : ∀ y ∈ A, ‖(((leviElement U₀)⁻¹ * y)⁻¹ : 𝔰.G₁).val.val‖ ≤ RA := fun y hy ↦
    (U.norm_inv _).trans_le (hnorm y hy)
  exact A_rad_of_env (A := A) (fun y ↦ ((leviElement U₀)⁻¹ * y)⁻¹.val.val)
    (fun y ↦ ((leviElement U₀)⁻¹ * y).val.val) hRA0
    (fun y hy a d' ↦ colEnv_of_piece (hAρ hy) hU (hinvRA y hy) (hQ y hy) heig a d')
    (fun y hy c b ↦ rowEnv_of_piece (hAρ hy) hU (hinvRA y hy) (hQ y hy) heig c b)
    (fun y hy a d' ↦ (norm_apply_le_l2_opNorm _ a d').trans (hinvRA y hy))
    (fun y hy c b ↦ (norm_apply_le_l2_opNorm _ c b).trans (hnorm y hy))

end New.Strip34.Cover
