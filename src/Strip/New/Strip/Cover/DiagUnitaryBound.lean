module

import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Strip.Lib.General.Analysis.GaussianIntegral
public import Strip.New.Spanning.Bessel.GramSection

set_option autoImplicit false

/-! # `IsBoundedInCell` for `diag(d) · W`, `W` unitary

A direct bound replacing the entry-bound route (`isBoundedInCell_of_inv_le_gramDiscReal_two_scale`)
for the rotated Gram–Schmidt base: only the row lengths `d_a ≤ M` and a floor `g ≤ 𝗀(Z)` enter. -/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator New.RealPlace

namespace New

theorem isBoundedInCell_diag_unitary {𝔰 : Shape} {Z W : 𝔰.FrameMatrix}
    {d : Fin (𝔰.ϱ + 1) → ℝ} {M g P : ℝ}
    (hZ : Z = diagonal (fun a ↦ (d a : ℂ)) * W) (hW : W * Wᴴ = 1) (hd : ∀ a, 0 < d a)
    (hdM : ∀ a, d a ≤ M) (hg : 0 < g) (hgZ : g ≤ gramDiscReal Z)
    (h1 : ((𝔰.ϱ + 1 : ℕ) : ℝ) * ((𝔰.ϱ + 1 : ℕ) : ℝ) * M ≤ P)
    (h2 : ((𝔰.ϱ + 1 : ℕ) : ℝ) * ((𝔰.ϱ + 1 : ℕ) : ℝ) * (M ^ 𝔰.ϱ / √g) ≤ P)
    (h3 : M ^ (𝔰.ϱ + 1) / √g ≤ P) : IsBoundedInCell Z P := by
  have hmem : Z ∈ 𝔰.openCell := mem_openCell_iff.2 (hg.trans_le hgZ)
  have hWu : W ∈ Matrix.unitaryGroup (Fin (𝔰.ϱ + 1)) ℂ := Matrix.mem_unitaryGroup_iff.2 hW
  have hWent (a b) : ‖W a b‖ ≤ 1 := entry_norm_bound_of_unitary hWu a b
  have hM0 : 0 ≤ M := (hd 0).le.trans (hdM 0)
  have hdetW : ‖W.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hWu)
  have hdetZ : ‖Z.det‖ = ∏ a, d a := by
    rw [hZ, det_mul, det_diagonal, norm_mul, hdetW, mul_one, norm_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd a)]
  have hν1 : oneSubNormSqInvCorner Z ≤ 1 := by
    unfold oneSubNormSqInvCorner; nlinarith [norm_nonneg (invCorner Z)]
  have hν0 : 0 < oneSubNormSqInvCorner Z := oneSubNormSqInvCorner_pos hmem
  have hgdet : g ≤ ‖Z.det‖ ^ 2 * oneSubNormSqInvCorner Z :=
    hgZ.trans_eq (gramDiscReal_eq_norm_det_sq_mul (mem_openCell.1 hmem).1)
  have hdet_pos : 0 < ‖Z.det‖ := norm_pos_iff.2 (mem_openCell.1 hmem).1
  have hsg : √g ≤ ‖Z.det‖ := by
    rw [← Real.sqrt_sq hdet_pos.le]
    exact Real.sqrt_le_sqrt (hgdet.trans (mul_le_of_le_one_right (by positivity) hν1))
  have hsg0 : 0 < √g := Real.sqrt_pos.2 hg
  have hdetM : ‖Z.det‖ ≤ M ^ (𝔰.ϱ + 1) := by
    rw [hdetZ]
    calc ∏ a, d a ≤ ∏ _a : Fin (𝔰.ϱ + 1), M :=
          Finset.prod_le_prod₀ (fun a _ ↦ (hd a).le) (fun a _ ↦ hdM a)
      _ = _ := by simp
  -- the inverse
  have hinv : Z⁻¹ = Wᴴ * diagonal (fun a ↦ ((d a)⁻¹ : ℂ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hZ, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext a
    have : (d a : ℂ) ≠ 0 := by exact_mod_cast (hd a).ne'
    field_simp
  have hdinv (b : Fin (𝔰.ϱ + 1)) : (d b)⁻¹ ≤ M ^ 𝔰.ϱ / √g := by
    have hsplit : d b * ∏ c ∈ Finset.univ.erase b, d c = ‖Z.det‖ := by
      rw [hdetZ, Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
    have hprod : ∏ c ∈ Finset.univ.erase b, d c ≤ M ^ 𝔰.ϱ := by
      calc _ ≤ ∏ _c ∈ Finset.univ.erase b, M :=
            Finset.prod_le_prod₀ (fun c _ ↦ (hd c).le) (fun c _ ↦ hdM c)
        _ = M ^ 𝔰.ϱ := by simp [Finset.prod_const, Finset.card_erase_of_mem]
    rw [inv_eq_one_div, div_le_div_iff₀ (hd b) hsg0, one_mul]
    calc √g ≤ ‖Z.det‖ := hsg
      _ = d b * ∏ c ∈ Finset.univ.erase b, d c := hsplit.symm
      _ ≤ d b * M ^ 𝔰.ϱ := mul_le_mul_of_nonneg_left hprod (hd b).le
      _ = M ^ 𝔰.ϱ * d b := mul_comm _ _
  refine ⟨hmem, ?_, ?_, ?_⟩
  · rw [hinv]
    refine (l2_opNorm_le_of_apply fun a b ↦ ?_).trans (by simpa using h2)
    rw [mul_diagonal, norm_mul, conjTranspose_apply, norm_star, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hd b)]
    calc ‖W b a‖ * (d b)⁻¹ ≤ 1 * (M ^ 𝔰.ϱ / √g) :=
          mul_le_mul (hWent b a) (hdinv b) (inv_nonneg.2 (hd b).le) zero_le_one
      _ = _ := one_mul _
  · rw [hZ]
    refine (l2_opNorm_le_of_apply fun a b ↦ ?_).trans (by simpa using h1)
    rw [diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd a)]
    calc d a * ‖W a b‖ ≤ M * 1 := mul_le_mul (hdM a) (hWent a b) (norm_nonneg _) hM0
      _ = M := mul_one _
  · have hsν : 0 < √(oneSubNormSqInvCorner Z) := Real.sqrt_pos.2 hν0
    have hk : √g ≤ ‖Z.det‖ * √(oneSubNormSqInvCorner Z) := by
      rw [← Real.sqrt_sq hdet_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hgdet
    refine le_trans ?_ h3
    rw [inv_eq_one_div, div_le_div_iff₀ hsν hsg0, one_mul]
    calc √g ≤ ‖Z.det‖ * √(oneSubNormSqInvCorner Z) := hk
      _ ≤ M ^ (𝔰.ϱ + 1) * √(oneSubNormSqInvCorner Z) :=
        mul_le_mul_of_nonneg_right hdetM hsν.le

end New
