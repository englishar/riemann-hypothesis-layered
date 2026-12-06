module

public import Strip.New.Strip.NegVol

set_option autoImplicit false

/-!
# Levi bases: Lemma 4.1 and Proposition 4.4 of the paper argument

Determinant inequalities (no square roots: `CStarAlgebra.inv_le_one` and Sylvester):
* `det(C⁻¹ + M) ≤ det(1 + M)` for `C ≥ 1`, `M ≥ 0`;
* `det(X + BᴴB) ≤ det X · det(1 + BᴴB)` for `X ≥ 1`;
* `det(1 + (XX′)ᴴXX′) ≤ det(1 + XᴴX) · det(1 + X′ᴴX′)`.
Then `P(u) = 2 + YYᴴ + HᴴH` for `u⁻¹ = n(Y, S)` (Lemma 4.1), `negVol(u) ≤ (1+2n²)ⁿ det P(u)`, and
the Levi-base bound (Prop 4.4).
-/

@[expose] public section

noncomputable section

open Matrix Norms.L2Operator Fintype

open scoped ComplexOrder MatrixOrder

namespace New.RealPlace

section DetIneq

variable {n p : Type} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

lemma posDef_of_one_le {C : Matrix n n ℂ} (hC : 1 ≤ C) : C.PosDef := by
  have h := le_iff.1 hC
  have : C = 1 + (C - 1) := by abel
  rw [this]; exact PosDef.one.add_posSemidef h

lemma isUnit_of_one_le {C : Matrix n n ℂ} (hC : 1 ≤ C) : IsUnit C :=
  (isUnit_iff_isUnit_det C).2 (isUnit_iff_ne_zero.2 (posDef_of_one_le hC).det_pos.ne')

lemma inv_le_one_of_one_le {C : Matrix n n ℂ} (hC : 1 ≤ C) : C⁻¹ ≤ 1 := by
  have hu := isUnit_of_one_le hC
  have h1 : (1 : (Matrix n n ℂ)ˣ) ≤ hu.unit := by
    change ((1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ≤ (hu.unit : Matrix n n ℂ)
    rw [Units.val_one, hu.unit_spec]; exact hC
  have := CStarAlgebra.inv_le_one h1
  rwa [coe_units_inv, hu.unit_spec] at this

lemma one_le_one_add_conjTranspose_mul_self {m : Type} [Fintype m] (X : Matrix m n ℂ) :
    (1 : Matrix n n ℂ) ≤ 1 + Xᴴ * X := by
  rw [le_iff, add_sub_cancel_left]; exact posSemidef_conjTranspose_mul_self X

/-- `det(C⁻¹ + M) ≤ det(1 + M)` for `C ≥ 1`, `M ≥ 0`. -/
lemma det_inv_add_le {C M : Matrix n n ℂ} (hC : 1 ≤ C) (hM : M.PosSemidef) :
    (C⁻¹ + M).det ≤ (1 + M).det :=
  PosSemidef.det_le_det ((posDef_of_one_le hC).inv.posSemidef.add hM)
    (add_le_add (inv_le_one_of_one_le hC) le_rfl)

/-- `det(1 + C M) ≤ det C · det(1 + M)` for `C ≥ 1`, `M ≥ 0`. -/
lemma det_one_add_mul_le {C M : Matrix n n ℂ} (hC : 1 ≤ C) (hM : M.PosSemidef) :
    (1 + C * M).det ≤ C.det * (1 + M).det := by
  have hu := isUnit_of_one_le hC
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det C).1 hu
  have e : 1 + C * M = C * (C⁻¹ + M) := by
    rw [Matrix.mul_add, mul_nonsing_inv _ hdet]
  rw [e, det_mul]
  exact mul_le_mul_of_nonneg_left (det_inv_add_le hC hM) (posDef_of_one_le hC).posSemidef.det_nonneg

/-- `det(X + BᴴB) ≤ det X · det(1 + BᴴB)` for `X ≥ 1`. -/
lemma det_add_conjTranspose_mul_self_le {X : Matrix n n ℂ} (hX : 1 ≤ X) (B : Matrix p n ℂ) :
    (X + Bᴴ * B).det ≤ X.det * (1 + Bᴴ * B).det := by
  have hpd := posDef_of_one_le hX
  have hdet : IsUnit X.det := isUnit_iff_ne_zero.2 hpd.det_pos.ne'
  have e : X + Bᴴ * B = X * (1 + (X⁻¹ * Bᴴ) * B) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [e, det_mul, det_one_add_mul_comm (X⁻¹ * Bᴴ) B, det_one_add_mul_comm Bᴴ B,
    ← Matrix.mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpd.posSemidef.det_nonneg
  refine PosSemidef.det_le_det
    (PosSemidef.one.add (hpd.inv.posSemidef.mul_mul_conjTranspose_same B)) ?_
  rw [le_iff]
  have : (1 + B * Bᴴ) - (1 + B * X⁻¹ * Bᴴ) = B * (1 - X⁻¹) * Bᴴ := by
    rw [add_sub_add_left_eq_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [this]
  exact (le_iff.1 (inv_le_one_of_one_le hX)).mul_mul_conjTranspose_same B

/-- `det(1 + (XX′)ᴴXX′) ≤ det(1 + XᴴX) · det(1 + X′ᴴX′)`. -/
lemma det_one_add_gram_mul_le {m : Type} [Fintype m] [DecidableEq m] (X : Matrix m n ℂ)
    (X' : Matrix n p ℂ) :
    (1 + (X * X')ᴴ * (X * X')).det ≤ (1 + Xᴴ * X).det * (1 + X'ᴴ * X').det := by
  set C := 1 + Xᴴ * X
  have hC : 1 ≤ C := one_le_one_add_conjTranspose_mul_self X
  have h1 : (1 + (X * X')ᴴ * (X * X')).det ≤ (1 + X'ᴴ * (C * X')).det := by
    refine PosSemidef.det_le_det (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)) ?_
    rw [le_iff]
    have : (1 + X'ᴴ * (C * X')) - (1 + (X * X')ᴴ * (X * X')) = X'ᴴ * X' := by
      simp only [C, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_assoc]
      abel
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  rw [det_one_add_mul_comm X'ᴴ (C * X'), Matrix.mul_assoc] at h1
  refine h1.trans ?_
  rw [← det_one_add_mul_comm X' X'ᴴ]
  exact det_one_add_mul_le hC (posSemidef_self_mul_conjTranspose X')

/-- `det(1 + AᴴA) ≤ (1 + ‖A‖²)^card`. -/
lemma det_one_add_gram_le_norm {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m n ℂ) :
    (1 + Aᴴ * A).det ≤ (((1 + ‖A‖ ^ 2 : ℝ) : ℂ)) ^ card n := by
  have h := PosSemidef.det_le_det (PosSemidef.one.add (posSemidef_conjTranspose_mul_self A))
    (add_le_add le_rfl (conjTranspose_mul_self_le A))
  refine h.trans (le_of_eq ?_)
  have e : (1 : Matrix n n ℂ) + ((‖A‖ ^ 2 : ℝ) : ℂ) • 1 = ((1 + ‖A‖ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
  rw [e, det_smul, det_one, mul_one]

end DetIneq

/-! ## Lemma 4.1: `P(u)` for `u⁻¹ = n(Y, S)` -/

section Unipotent

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-- `H = S − ½ Y Yᴴ` of `unipotentOf q`. -/
def unipotentH (q : 𝔰.UnipotentParams) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ)

lemma dualFrame_inv_unipotentOf (q : 𝔰.UnipotentParams) :
    dualFrame (unipotentOf q)⁻¹ =
      𝔰.dualCols + 𝔰.isotropicCols * unipotentH q + 𝔰.definiteCols * -q.1ᴴ := by
  have h := unipotentOf_mul_dualCols_add q 0
  simp only [Matrix.mul_zero, add_zero] at h
  rw [dualFrame, inv_inv]
  change (unipotentOf q).val.val * 𝔰.dualCols = _
  rw [h, unipotentH]

/-- **Lemma 4.1**: `P(u) = 2 + YYᴴ + HᴴH` for `u⁻¹ = n(Y, S)`. -/
lemma dualGram_inv_unipotentOf (q : 𝔰.UnipotentParams) :
    dualGram (unipotentOf q)⁻¹ = 1 + 1 + q.1 * q.1ᴴ + (unipotentH q)ᴴ * unipotentH q := by
  rw [dualGram, dualFrame_inv_unipotentOf]
  have g1 := isotropicCols_gram (𝔰 := 𝔰); have g2 := dualCols_gram (𝔰 := 𝔰)
  have g4 := definiteCols_gram (𝔰 := 𝔰)
  have o1 := isotropicCols_dualCols (𝔰 := 𝔰); have o2 := dualCols_isotropicCols (𝔰 := 𝔰)
  have o3 := definiteCols_isotropicCols (𝔰 := 𝔰); have o4 := definiteCols_dualCols (𝔰 := 𝔰)
  have o10 := isotropicCols_definiteCols (𝔰 := 𝔰); have o11 := dualCols_definiteCols (𝔰 := 𝔰)
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose,
    Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (𝔰.isotropicColsᴴ), ← Matrix.mul_assoc (𝔰.dualColsᴴ),
    ← Matrix.mul_assoc (𝔰.definiteColsᴴ), g1, g2, g4, o1, o2, o3, o4, o10, o11,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, neg_zero, add_zero,
    zero_add, neg_neg]
  abel

lemma norm_frameVector_one (a : Fin (𝔰.ϱ + 1)) : ‖frameVector (1 : 𝔰.G₁) a‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [frameVector, Matrix.one_apply, apply_ite]

lemma mem_frameBox_one_of_mem_besselFixer {f : 𝔰.G₁} (hf : f ∈ besselFixer) :
    f ∈ frameBox 1 := by
  intro a
  have := frameVector_mul_of_mem_besselFixer (y := 1) hf
  rw [mul_one] at this
  rw [this, norm_frameVector_one]

/-- `negVol(u) ≤ (1 + 2n²)ⁿ det P(u)` for `u⁻¹ = n(Y, S)` ((N3) at `ρ = 1`). -/
theorem negVol_inv_unipotentOf_le (q : 𝔰.UnipotentParams) :
    negVol (unipotentOf q)⁻¹ ≤ (1 + 2 * ((𝔰.ϱ : ℝ) + 1) ^ 2) ^ (𝔰.ϱ + 1) *
      (1 + 1 + q.1 * q.1ᴴ + (unipotentH q)ᴴ * unipotentH q).det.re := by
  have h := negVol_le_det_dualGram zero_le_one
    (mem_frameBox_one_of_mem_besselFixer (inv_mem
      (mem_besselFixer_of_mem_besselU0 (unipotentOf_mem_besselU0 q))))
  rwa [dualGram_inv_unipotentOf, mul_one] at h

end Unipotent

/-! ## Proposition 4.4: Levi bases -/

section Levi

variable {k r : Type} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]

/-- **Proposition 4.4**: for `Y = Q Ỹ`, `S = Q S̃ Qᴴ` with
`‖Ỹ‖ ≤ R`, `‖S̃‖ ≤ R²`, and `H = S − ½YYᴴ`:
`det(2 + YYᴴ + HᴴH) ≤ ((2 + R²)(1 + (3R²/2)²))^ϱ · det(1 + QᴴQ)³`. -/
theorem det_unipotentGram_le_levi {Q : Matrix r r ℂ} {Yt : Matrix r k ℂ} {St : Matrix r r ℂ}
    {R : ℝ} (hR : 0 ≤ R) (hYt : ‖Yt‖ ≤ R) (hSt : ‖St‖ ≤ R ^ 2) :
    (1 + 1 + (Q * Yt) * (Q * Yt)ᴴ +
        (Q * St * Qᴴ - (2⁻¹ : ℂ) • ((Q * Yt) * (Q * Yt)ᴴ))ᴴ *
          (Q * St * Qᴴ - (2⁻¹ : ℂ) • ((Q * Yt) * (Q * Yt)ᴴ))).det ≤
      (((2 + R ^ 2) * (1 + (3 / 2 * R ^ 2) ^ 2)) ^ card r : ℝ) * (1 + Qᴴ * Q).det ^ 3 := by
  set Y := Q * Yt
  set Ht := St - (2⁻¹ : ℂ) • (Yt * Ytᴴ)
  have hH : Q * St * Qᴴ - (2⁻¹ : ℂ) • (Y * Yᴴ) = Q * (Ht * Qᴴ) := by
    simp only [Y, Ht, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  rw [hH]
  set X : Matrix r r ℂ := 1 + 1 + Y * Yᴴ
  have hX : 1 ≤ X := by
    rw [le_iff]
    have : X - 1 = 1 + Y * Yᴴ := by simp only [X]; abel
    rw [this]; exact PosSemidef.one.add (posSemidef_self_mul_conjTranspose _)
  have hYY : Yt * Ytᴴ ≤ ((R ^ 2 : ℝ) : ℂ) • (1 : Matrix r r ℂ) := by
    have h := conjTranspose_mul_self_le Ytᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h
    refine h.trans ?_
    rw [le_iff, ← sub_smul]
    refine PosSemidef.one.smul ?_
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (by nlinarith [norm_nonneg Yt])
  have hdetX : X.det ≤ ((2 + R ^ 2 : ℝ) : ℂ) ^ card r * (1 + Q * Qᴴ).det := by
    have hle : X ≤ ((2 + R ^ 2 : ℝ) : ℂ) • (1 + Q * Qᴴ) := by
      rw [le_iff]
      have e : ((2 + R ^ 2 : ℝ) : ℂ) • (1 + Q * Qᴴ) - X =
          ((R ^ 2 : ℝ) : ℂ) • (1 : Matrix r r ℂ) + (2 : ℂ) • (Q * Qᴴ) +
            Q * (((R ^ 2 : ℝ) : ℂ) • (1 : Matrix r r ℂ) - Yt * Ytᴴ) * Qᴴ := by
        simp only [X, Y, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc, smul_add]
        push_cast
        module
      rw [e]
      refine ((PosSemidef.one.smul ?_).add
        ((posSemidef_self_mul_conjTranspose Q).smul (by rw [Complex.le_def]; norm_num))).add
        ((le_iff.1 hYY).mul_mul_conjTranspose_same Q)
      exact Complex.zero_le_real.2 (by positivity)
    have := PosSemidef.det_le_det (posDef_of_one_le hX).posSemidef hle
    rwa [det_smul] at this
  have hHt : ‖Ht‖ ≤ 3 / 2 * R ^ 2 := by
    have h1 : ‖Yt * Ytᴴ‖ ≤ R ^ 2 :=
      calc ‖Yt * Ytᴴ‖ ≤ ‖Yt‖ * ‖Ytᴴ‖ := l2_opNorm_mul _ _
        _ = ‖Yt‖ ^ 2 := by rw [l2_opNorm_conjTranspose, sq]
        _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYt 2
    calc ‖Ht‖ ≤ ‖St‖ + ‖(2⁻¹ : ℂ)‖ * ‖Yt * Ytᴴ‖ := (norm_sub_le _ _).trans (by rw [norm_smul])
      _ ≤ R ^ 2 + 2⁻¹ * R ^ 2 := by
          gcongr
          · simp
      _ = 3 / 2 * R ^ 2 := by ring
  have hdetH : (1 + (Q * (Ht * Qᴴ))ᴴ * (Q * (Ht * Qᴴ))).det ≤
      (1 + Qᴴ * Q).det * ((((1 + (3 / 2 * R ^ 2) ^ 2) ^ card r : ℝ) : ℂ) * (1 + Qᴴ * Q).det) := by
    refine (det_one_add_gram_mul_le Q (Ht * Qᴴ)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (PosSemidef.one.add
      (posSemidef_conjTranspose_mul_self _)).det_nonneg
    refine (det_one_add_gram_mul_le Ht Qᴴ).trans ?_
    rw [conjTranspose_conjTranspose, ← det_one_add_mul_comm Qᴴ Q]
    refine mul_le_mul_of_nonneg_right ?_ (PosSemidef.one.add
      (posSemidef_conjTranspose_mul_self _)).det_nonneg
    refine (det_one_add_gram_le_norm Ht).trans ?_
    rw [← Complex.ofReal_pow]
    refine Complex.real_le_real.2 ?_
    gcongr
  have hD1 := det_add_conjTranspose_mul_self_le hX (Q * (Ht * Qᴴ))
  have hQ : (1 + Q * Qᴴ).det = (1 + Qᴴ * Q).det := det_one_add_mul_comm _ _
  rw [hQ] at hdetX
  have h0X : 0 ≤ X.det := (posDef_of_one_le hX).posSemidef.det_nonneg
  have h0Q : 0 ≤ (1 + Qᴴ * Q).det := (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg
  have h0c : (0 : ℂ) ≤ ((2 + R ^ 2 : ℝ) : ℂ) ^ card r := by
    rw [← Complex.ofReal_pow]; exact Complex.zero_le_real.2 (by positivity)
  have h0H : 0 ≤ (1 + (Q * (Ht * Qᴴ))ᴴ * (Q * (Ht * Qᴴ))).det :=
    (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg
  calc (X + (Q * (Ht * Qᴴ))ᴴ * (Q * (Ht * Qᴴ))).det
      ≤ X.det * (1 + (Q * (Ht * Qᴴ))ᴴ * (Q * (Ht * Qᴴ))).det := hD1
    _ ≤ (((2 + R ^ 2 : ℝ) : ℂ) ^ card r * (1 + Qᴴ * Q).det) *
          ((1 + Qᴴ * Q).det * ((((1 + (3 / 2 * R ^ 2) ^ 2) ^ card r : ℝ) : ℂ) *
            (1 + Qᴴ * Q).det)) := mul_le_mul hdetX hdetH h0H (mul_nonneg h0c h0Q)
    _ = _ := by push_cast [mul_pow]; ring

/-- **Levi bases** (Lemma 4.1 + Prop 4.4): for `u⁻¹ = n(QỸ, QS̃Qᴴ)` with `‖Ỹ‖ ≤ R`, `‖S̃‖ ≤ R²`,
`negVol(u) ≤ (1+2n²)ⁿ ((2+R²)(1+(3R²/2)²))^ϱ det(1+QᴴQ)³`: one determinant per piece. -/
theorem negVol_levi_le {𝔰 : Shape} (q : 𝔰.UnipotentParams) {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}
    {Yt : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ} {St : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hq1 : q.1 = Q * Yt)
    (hq2 : skewOfReal q.2 = Q * St * Qᴴ) {R : ℝ} (hR : 0 ≤ R) (hYt : ‖Yt‖ ≤ R)
    (hSt : ‖St‖ ≤ R ^ 2) :
    negVol (unipotentOf q)⁻¹ ≤ (1 + 2 * ((𝔰.ϱ : ℝ) + 1) ^ 2) ^ (𝔰.ϱ + 1) *
      (((2 + R ^ 2) * (1 + (3 / 2 * R ^ 2) ^ 2)) ^ 𝔰.ϱ * (1 + Qᴴ * Q).det.re ^ 3) := by
  refine (negVol_inv_unipotentOf_le q).trans ?_
  have h := det_unipotentGram_le_levi (Q := Q) (Yt := Yt) (St := St) hR hYt hSt
  rw [← hq1, ← hq2, Fintype.card_fin] at h
  have hz : (0 : ℂ) ≤ (1 + Qᴴ * Q).det :=
    (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)).det_nonneg
  have hzr : (1 + Qᴴ * Q).det = (((1 + Qᴴ * Q).det.re : ℝ) : ℂ) :=
    (Complex.ext rfl (by simpa using (Complex.le_def.1 hz).2.symm))
  rw [hzr, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h
  have h2 := (Complex.le_def.1 h).1
  rw [Complex.ofReal_re] at h2
  unfold unipotentH
  refine mul_le_mul_of_nonneg_left h2 (by positivity)

end Levi

/-! ## Theorem 5.2: sub-pieces from a Löwner net -/

section SubPieces

variable {𝔰 : Shape}

/-- **A Löwner net** for `𝒦_K = {P ≥ 1, det P ≤ e^K}` (Lemma 5.1,
Lemma 3.1): a finite family inside `𝒦_K` such that every
`P ∈ 𝒦_K` has `½P′ ≤ P ≤ 2P′` for some member `P′`. The count `(ϱ−1)K + O(ϱ log K + ϱ² log ϱ)` of
the paper is not formalised (its proof is a Weyl-integration volume count, or a graded flag net
given only as a sketch); downstream constants carry `N.card`. -/
structure LoewnerNet (m : ℕ) (K : ℝ) (N : Finset (Matrix (Fin m) (Fin m) ℂ)) : Prop where
  one_le : ∀ P ∈ N, 1 ≤ P
  det_le : ∀ P ∈ N, P.det.re ≤ Real.exp K
  cover : ∀ P : Matrix (Fin m) (Fin m) ℂ, 1 ≤ P → P.det.re ≤ Real.exp K →
    ∃ P' ∈ N, (2⁻¹ : ℂ) • P' ≤ P ∧ P ≤ (2 : ℂ) • P'

lemma one_le_dualGram (y : 𝔰.G₁) : 1 ≤ dualGram y := by
  rw [le_iff, dualGram, add_sub_cancel_left]; exact posSemidef_conjTranspose_mul_self _

/-- The sub-piece of `A` attached to the net point `P` (before disjointification). -/
def netCell (A : Set 𝔰.G₁) (P : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : Set 𝔰.G₁ :=
  {y | y ∈ A ∧ (2⁻¹ : ℂ) • P ≤ dualGram y ∧ dualGram y ≤ (2 : ℂ) • P}

lemma continuous_dualGram : Continuous (dualGram : 𝔰.G₁ → Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) := by
  unfold dualGram dualFrame
  have h : Continuous fun y : 𝔰.G₁ ↦ ((y⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :=
    (Units.continuous_val.comp continuous_subtype_val).comp continuous_inv
  exact continuous_const.add ((h.matrix_mul continuous_const).matrix_conjTranspose.matrix_mul
    (h.matrix_mul continuous_const))

lemma isClosed_le_set {m : Type} [Fintype m] [DecidableEq m] :
    IsClosed {p : Matrix m m ℂ × Matrix m m ℂ | p.1 ≤ p.2} := by
  exact isClosed_le continuous_fst continuous_snd

lemma measurableSet_netCell {A : Set 𝔰.G₁} (hA : MeasurableSet A)
    (P : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : MeasurableSet (netCell A P) := by
  have e : netCell A P = A ∩ ({y | (2⁻¹ : ℂ) • P ≤ dualGram y} ∩ {y | dualGram y ≤ (2 : ℂ) • P}) := by
    ext y; simp only [netCell, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [e]
  refine hA.inter (MeasurableSet.inter ?_ ?_)
  · exact (isClosed_le_set.preimage (continuous_const.prodMk continuous_dualGram)).measurableSet
  · exact (isClosed_le_set.preimage (continuous_dualGram.prodMk continuous_const)).measurableSet

/-- **The Löwner-net split**: if `det P ≤ e^K` on `A`, a Löwner net
`N` (enumerated as `e : Fin N.card ≃ N`) splits `A` into the disjoint measurable sets
`A_j = netCell A P_j \ ⋃_{j'<j} netCell A P_{j'}`, which cover `A`, and on `A_j`
`Γ*ᴴΓ* ≤ Q_j := 2P_j − 1` with `det(1 + Q_j) ≤ 2^ϱ e^K`. -/
theorem subPieces_of_loewnerNet {A : Set 𝔰.G₁} (hA : MeasurableSet A) {K : ℝ}
    (hK : ∀ y ∈ A, (dualGram y).det.re ≤ Real.exp K)
    {N : Finset (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)} (hN : LoewnerNet 𝔰.ϱ K N)
    (e : Fin N.card ≃ N) :
    let A' : Fin N.card → Set 𝔰.G₁ := fun j ↦
      netCell A (e j) \ ⋃ j' ∈ {j' : Fin N.card | j' < j}, netCell A (e j')
    (∀ j, MeasurableSet (A' j)) ∧ Pairwise (fun i j ↦ Disjoint (A' i) (A' j)) ∧
      A = ⋃ j, A' j ∧
      ∀ j, (∀ y ∈ A' j, (dualFrame y)ᴴ * dualFrame y ≤ (2 : ℂ) • (e j : Matrix _ _ ℂ) - 1) ∧
        ((1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) + ((2 : ℂ) • (e j : Matrix _ _ ℂ) - 1)).det.re ≤
          2 ^ 𝔰.ϱ * Real.exp K := by
  intro A'
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_, fun j ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
  · exact (measurableSet_netCell hA _).diff
      (MeasurableSet.biUnion (Set.to_countable _) fun j' _ ↦ measurableSet_netCell hA _)
  · rcases lt_or_gt_of_ne hij with h | h
    · refine Set.disjoint_left.2 fun y hyi hyj ↦ hyj.2 ?_
      exact Set.mem_biUnion (x := i) h hyi.1
    · refine Set.disjoint_left.2 fun y hyi hyj ↦ hyi.2 ?_
      exact Set.mem_biUnion (x := j) h hyj.1
  · ext y
    constructor
    · intro hy
      obtain ⟨P', hP', h1, h2⟩ := hN.cover (dualGram y) (one_le_dualGram y) (hK y hy)
      -- the least index whose cell contains `y`
      have hex : ∃ j : Fin N.card, y ∈ netCell A (e j) :=
        ⟨e.symm ⟨P', hP'⟩, by simp [netCell, hy, h1, h2]⟩
      classical
      have hexn : ∃ n, ∃ h : n < N.card, y ∈ netCell A (e ⟨n, h⟩) := by
        obtain ⟨i, hi⟩ := hex; exact ⟨i, i.2, hi⟩
      obtain ⟨hjlt, hj⟩ := Nat.find_spec hexn
      refine Set.mem_iUnion.2 ⟨⟨Nat.find hexn, hjlt⟩, hj, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j' hj' hy'
      exact Nat.find_min hexn (Fin.lt_def.1 hj') ⟨j'.2, hy'⟩
    · intro hy
      obtain ⟨j, hj, -⟩ := Set.mem_iUnion.1 hy
      exact hj.1
  · have h2 := hy.1.2.2
    rw [le_iff] at h2 ⊢
    have : (2 : ℂ) • (e j : Matrix _ _ ℂ) - 1 - (dualFrame y)ᴴ * dualFrame y =
        (2 : ℂ) • (e j : Matrix _ _ ℂ) - dualGram y := by
      rw [dualGram]; abel
    rwa [this]
  · have e1 : (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) + ((2 : ℂ) • (e j : Matrix _ _ ℂ) - 1) =
        (2 : ℂ) • (e j : Matrix _ _ ℂ) := by abel
    rw [e1, det_smul, Fintype.card_fin]
    have hP := hN.det_le _ (e j).2
    have hre : ((2 : ℂ) ^ 𝔰.ϱ * (e j).1.det).re = 2 ^ 𝔰.ϱ * (e j).1.det.re := by
      rw [show (2 : ℂ) ^ 𝔰.ϱ = ((2 ^ 𝔰.ϱ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [hre]
    exact mul_le_mul_of_nonneg_left hP (by positivity)

end SubPieces

end New.RealPlace
