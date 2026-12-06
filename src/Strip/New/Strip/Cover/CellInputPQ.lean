module

public import Strip.New.Strip.Cover.CellInputPK

set_option autoImplicit false

/-! # The per-piece chart `Q = P_{Λ}^{1/2}` and its determinant bound

* `Qk b Λ = CFC.sqrt (C_E(Λ)ᴴC_E(Λ))`: PSD, `Q·Q = P_Λ`, `QᴴQ = P_Λ`.
* `CEk_gram_eq_typeP`: `P_Λ = typeP (Λ⁻¹Z)` (`𝔉(γ_Z)E = Z_E`).
* **`det_one_add_Qk_le`**: on every chart box, `det(1 + QᴴQ) ≤ (1 + (R₁ + √2·n)²)^ϱ`
  (`det_one_add_typeP_le`, `chartBox_subset`, `#(SLIdx n ⊕ SLIdx n) ≤ n²`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- **The piece chart** `Q = P_Λ^{1/2}`. -/
def Qk (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  CFC.sqrt ((CEk b x)ᴴ * CEk b x)

lemma Qk_posSemidef (b : SliceBase D γ) (x : Coord (n D)) : (Qk b x).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

lemma Qk_mul_self (b : SliceBase D γ) (x : Coord (n D)) :
    Qk b x * Qk b x = (CEk b x)ᴴ * CEk b x :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self _).nonneg

lemma Qk_gram (b : SliceBase D γ) (x : Coord (n D)) :
    (Qk b x)ᴴ * Qk b x = (CEk b x)ᴴ * CEk b x := by
  rw [(Qk_posSemidef b x).isHermitian.eq]; exact Qk_mul_self b x

lemma CEk_eq_submatrix (b : SliceBase D γ) (x : Coord (n D)) :
    CEk b x = ((lam x)⁻¹ * b.Z).submatrix id Fin.castSucc := by
  ext i a
  simp only [CEk, Matrix.submatrix_apply, id, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [← Matrix.mul_apply, fRows_mul_isotropicCols_apply, realFrameGram_gramSection b.hZ]

lemma CEk_gram_eq_typeP (b : SliceBase D γ) (x : Coord (n D)) :
    (CEk b x)ᴴ * CEk b x = typeP ((lam x)⁻¹ * b.Z) := by
  rw [CEk_eq_submatrix]; rfl

lemma sqrt_card_chart_le : √(Fintype.card (SLIdx (n D) ⊕ SLIdx (n D)) : ℝ) ≤ n D := by
  have hc : (Fintype.card (SLIdx (n D) ⊕ SLIdx (n D)) : ℝ) ≤ (n D : ℝ) ^ 2 := by
    rw [Fintype.card_sum, card_SLIdx]
    have h : 2 * (n D * (n D - 1) / 2) ≤ n D ^ 2 :=
      (Nat.mul_div_le _ _).trans (by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h' : n D * (n D - 1) / 2 + n D * (n D - 1) / 2 ≤ n D ^ 2 := by omega
    exact_mod_cast h'
  calc √(Fintype.card (SLIdx (n D) ⊕ SLIdx (n D)) : ℝ) ≤ √((n D : ℝ) ^ 2) := Real.sqrt_le_sqrt hc
    _ = n D := Real.sqrt_sq (Nat.cast_nonneg _)

/-- **(c) The widened chart bound on a box**: `det(1 + P_Λ) ≤ (1 + (R₁ + √2·n)²)^ϱ`. -/
theorem det_one_add_Qk_le (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) :
    (1 + (Qk b x)ᴴ * Qk b x).det.re ≤ (1 + (R1 D + √2 * n D) ^ 2) ^ D.shape.ϱ := by
  rw [Qk_gram, CEk_gram_eq_typeP]
  have h1 := det_one_add_typeP_le (ϱ := D.shape.ϱ) ((lam x)⁻¹ * b.Z)
  have hfr : frobSq ((lam x)⁻¹ * b.Z) = shearQ b.Z x := frobSq_lam_inv_mul x b.Z
  have hr : 0 ≤ shearR2 b.Z := by unfold shearR2; positivity
  have hbox := chartBox_subset (ϱ := n D) b.Z one_pos (R1_nonneg D) hr k hx
  simp only [Set.mem_ofPred_eq, one_mul] at hbox
  have hs := sqrt_card_chart_le (D := D)
  have hs0 := Real.sqrt_nonneg (Fintype.card (SLIdx (n D) ⊕ SLIdx (n D)) : ℝ)
  set s := √(Fintype.card (SLIdx (n D) ⊕ SLIdx (n D)) : ℝ)
  have hR := R1_nonneg D
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : (n D : ℝ) = D.shape.ϱ + 1 := by norm_cast
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have key : (D.shape.ϱ : ℝ) + shearQ b.Z x ≤ 1 + (R1 D + √2 * n D) ^ 2 := by
    have a1 : shearQ b.Z x ≤ (R1 D + n D) ^ 2 :=
      hbox.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have a2 : (R1 D + n D) ^ 2 + (n D : ℝ) ^ 2 ≤ (R1 D + √2 * n D) ^ 2 := by
      nlinarith [mul_nonneg hR (mul_nonneg (by linarith : (0 : ℝ) ≤ √2 - 1) (by linarith : (0 : ℝ) ≤ n D))]
    nlinarith
  refine h1.trans (pow_le_pow_left₀ (by rw [hfr]; have := shearQ_nonneg' b.Z x; positivity) ?_ _)
  rw [hfr]; exact key

end New.Strip34.Cover
