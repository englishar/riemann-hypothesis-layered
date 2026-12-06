module

public import Strip.New.Strip.Cover.CellInputPQ
public import Strip.New.Strip.Cover.LoewnerFine

set_option autoImplicit false

/-! # The normalised inverse type `𝒫(Λ) = Ξ·P_Λ⁻¹` on a chart box

The factor-2 Löwner net is applied to `𝒫(Λ) = Ξ·P_Λ⁻¹` (`P_Λ = C_E(Λ)ᴴC_E(Λ)`,
`Ξ = 1 + (R₁ + √2·n)²`):

* `Pk_le_box`: `P_Λ ≤ Ξ·1` on every box (`λ_max ≤ |C_E|_F² ≤ |Λ⁻¹Z|_F² ≤ (R₁ + n)²`);
* `one_le_Pinv`: `1 ≤ 𝒫(Λ)`; `det_Pinv_le`: `det 𝒫(Λ) ≤ Ξ^{ϱ+1}·T`;
* `continuous_Pinv`;
* **`Pk_le_of_Pinv_le`**: `𝒫(Λ) ≤ c·𝒫(Λ′)` gives `P_{Λ′} ≤ c·P_Λ`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

/-! ### Generic: Löwner order reverses under inversion -/

lemma posDef_of_one_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (h : 1 ≤ A) : A.PosDef := by
  have h1 : (A - 1).PosSemidef := (Matrix.le_iff).1 h
  have : A = 1 + (A - 1) := by abel
  rw [this]; exact PosDef.one.add_posSemidef h1

lemma posDef_of_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (h : A ≤ B) :
    B.PosDef := by
  have h1 : (B - A).PosSemidef := (Matrix.le_iff).1 h
  have : B = A + (B - A) := by abel
  rw [this]; exact hA.add_posSemidef h1

/-- `A ≤ B` with `A > 0` gives `B⁻¹ ≤ A⁻¹`. -/
lemma inv_anti {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (h : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hB := posDef_of_le hA h
  have hAu : IsUnit A := (isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hA.det_pos.ne')
  have hBu : IsUnit B := (isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB.det_pos.ne')
  have := CStarAlgebra.inv_le_inv (a := hAu.unit) (b := hBu.unit) hA.posSemidef.nonneg h
  simpa [Matrix.coe_units_inv] using this

/-! ### Cauchy–Schwarz for a Gram matrix -/

lemma frobS_gram_le {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℂ) :
    frobS (Cᴴ * C) ≤ frobSq C ^ 2 := by
  set col : Fin r → EuclideanSpace ℂ (Fin m) := fun a ↦ WithLp.toLp 2 fun i ↦ C i a
  have hentry : ∀ a b, (Cᴴ * C) a b = ⟪col a, col b⟫_ℂ := by
    intro a b
    simp [col, Matrix.mul_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]
  have hcol : ∀ a, ‖col a‖ ^ 2 = ∑ i, ‖C i a‖ ^ 2 := by
    intro a; rw [EuclideanSpace.norm_sq_eq]
  have hF : frobSq C = ∑ a, ‖col a‖ ^ 2 := by
    rw [frobSq, Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (hcol a).symm
  rw [hF, sq, Finset.sum_mul_sum, frobS]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  rw [hentry]
  have := norm_inner_le_norm (𝕜 := ℂ) (col a) (col b)
  calc ‖⟪col a, col b⟫_ℂ‖ ^ 2 ≤ (‖col a‖ * ‖col b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := by ring

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

variable (D) in
/-- `Ξ = 1 + (R₁ + √2·n)²`. -/
def Xi : ℝ := 1 + (R1 D + √2 * n D) ^ 2

lemma one_le_Xi : (1 : ℝ) ≤ Xi D := by unfold Xi; nlinarith [sq_nonneg (R1 D + √2 * n D)]

/-- `P_Λ = C_E(Λ)ᴴC_E(Λ)`. -/
abbrev Pk (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  (CEk b x)ᴴ * CEk b x

/-- `𝒫(Λ) = Ξ·P_Λ⁻¹`. -/
def Pinv (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  ((Xi D : ℝ) : ℂ) • (Pk b x)⁻¹

lemma Pk_posDef (b : SliceBase D γ) (x : Coord (n D)) : (Pk b x).PosDef := by
  refine (posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.2 ?_
  exact (isUnit_iff_isUnit_det _).2 (isUnit_CEk b x)

/-- On a box, `|Λ⁻¹Z|²_F ≤ (R₁ + n)²`. -/
lemma shearQ_le_box (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) : shearQ b.Z x ≤ (R1 D + n D) ^ 2 := by
  have hr : 0 ≤ shearR2 b.Z := by unfold shearR2; positivity
  have hbox := chartBox_subset (ϱ := n D) b.Z one_pos (R1_nonneg D) hr k hx
  simp only [Set.mem_ofPred_eq, one_mul] at hbox
  have hs := sqrt_card_chart_le (D := D)
  have hs0 := Real.sqrt_nonneg (Fintype.card (SLIdx (n D) ⊕ SLIdx (n D)) : ℝ)
  have hR := R1_nonneg D
  exact hbox.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)

lemma R1_add_n_sq_le_Xi : (R1 D + n D) ^ 2 ≤ Xi D := by
  unfold Xi
  have hR := R1_nonneg D
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hn : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 hn]

lemma frobSq_CEk_le (b : SliceBase D γ) (x : Coord (n D)) :
    frobSq (CEk b x) ≤ shearQ b.Z x := by
  rw [← frobSq_lam_inv_mul, CEk_eq_submatrix, frobSq, frobSq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc (f := fun j ↦ ‖((lam x)⁻¹ * b.Z) i j‖ ^ 2)]
  simp only [Matrix.submatrix_apply, id]
  have := sq_nonneg ‖((lam x)⁻¹ * b.Z) i (Fin.last D.shape.ϱ)‖
  linarith

/-- **`P_Λ ≤ Ξ·1` on a box.** -/
lemma Pk_le_box (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) :
    Pk b x ≤ ((Xi D : ℝ) : ℂ) • (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) := by
  have hH : (Pk b x).IsHermitian := isHermitian_conjTranspose_mul_self _
  refine (herm_le_frob hH).trans (real_smul_le_real_smul (by
    rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one) ?_)
  have h1 := frobS_gram_le (CEk b x)
  have h0 : 0 ≤ frobSq (CEk b x) := frobSq_nonneg _
  have h2 : √(frobS (Pk b x)) ≤ frobSq (CEk b x) :=
    (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq h0])
  exact h2.trans ((frobSq_CEk_le b x).trans ((shearQ_le_box b k hx).trans R1_add_n_sq_le_Xi))

/-- **`1 ≤ 𝒫(Λ)` on a box.** -/
lemma one_le_Pinv (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) : 1 ≤ Pinv b x := by
  have hX : (0 : ℝ) < Xi D := lt_of_lt_of_le one_pos one_le_Xi
  have h := inv_anti (Pk_posDef b x) (Pk_le_box b k hx)
  have hu : IsUnit (((Xi D : ℝ) : ℂ)) := isUnit_iff_ne_zero.2 (by exact_mod_cast hX.ne')
  have e : (((Xi D : ℝ) : ℂ) • (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ))⁻¹ =
      (((Xi D)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hX.ne',
      Complex.ofReal_one, one_smul]
  rw [e] at h
  have := smul_le_smul_real h hX.le
  rw [smul_smul_real, mul_inv_cancel₀ hX.ne', Complex.ofReal_one, one_smul] at this
  exact this

/-- **`det 𝒫(Λ) ≤ Ξ^{ϱ+1}·T` on a box.** -/
lemma det_Pinv_le (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) :
    (Pinv b x).det.re ≤ Xi D ^ (D.shape.ϱ + 1) * T D γ := by
  have hX : (0 : ℝ) < Xi D := lt_of_lt_of_le one_pos one_le_Xi
  have hpd := Pk_posDef b x
  have hdp := hpd.det_pos
  set d := (Pk b x).det with hd
  have hdre : d = ((d.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [(Complex.pos_iff.1 hdp).2.symm]
  have hdr : 0 < d.re := (Complex.pos_iff.1 hdp).1
  -- `|det Z|² ≤ det P · |Λ⁻¹Z|²`
  have hge := det_typeP_ge (ϱ := D.shape.ϱ) ((lam x)⁻¹ * b.Z)
  rw [det_lam_inv_mul, frobSq_lam_inv_mul, ← CEk_gram_eq_typeP] at hge
  have hq := (shearQ_le_box b k hx).trans R1_add_n_sq_le_Xi
  have hT : ‖b.Z.det‖⁻¹ ^ 2 ≤ T D γ := b.detZ
  have hZ0 : 0 < ‖b.Z.det‖ := norm_pos_iff.2 (det_ne_zero_of_mem_openCell b.hZ)
  have hinv : d.re⁻¹ ≤ Xi D * T D γ := by
    have h1 : ‖b.Z.det‖ ^ 2 ≤ d.re * Xi D :=
      hge.trans (mul_le_mul_of_nonneg_left hq hdr.le)
    rw [inv_le_iff_one_le_mul₀ hdr]
    have h2 : 1 ≤ ‖b.Z.det‖ ^ 2 * T D γ := by
      have := mul_le_mul_of_nonneg_left hT (sq_nonneg ‖b.Z.det‖)
      rwa [← mul_pow, mul_inv_cancel₀ hZ0.ne', one_pow] at this
    nlinarith [sq_nonneg ‖b.Z.det‖, (show 0 ≤ T D γ by linarith [b.one_le_T])]
  have hdet : (Pinv b x).det = (((Xi D ^ D.shape.ϱ * d.re⁻¹ : ℝ)) : ℂ) := by
    rw [Pinv, det_smul, det_nonsing_inv, Fintype.card_fin, ← hd, Ring.inverse_eq_inv', hdre]
    simp only [Complex.ofReal_re]; push_cast; ring
  rw [hdet, Complex.ofReal_re, pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hinv (by positivity)

lemma continuous_Pk (b : SliceBase D γ) : Continuous (Pk b) := by
  have hC : Continuous fun x : Coord (n D) ↦ CEk b x := continuous_lam_inv_mul (D := D) _
  exact hC.matrix_conjTranspose.matrix_mul hC

lemma continuous_Pinv (b : SliceBase D γ) : Continuous (Pinv b) := by
  have hP := continuous_Pk b
  have hd : Continuous fun x ↦ (Pk b x).det := hP.matrix_det
  have hd0 : ∀ x, (Pk b x).det ≠ 0 := fun x ↦ (Pk_posDef b x).det_pos.ne'
  have e : (fun x ↦ (Pk b x)⁻¹) = fun x ↦ ((Pk b x).det)⁻¹ • (Pk b x).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hi : Continuous fun x ↦ (Pk b x)⁻¹ := by
    rw [e]; exact (hd.inv₀ hd0).smul hP.matrix_adjugate
  exact hi.const_smul (((Xi D : ℝ) : ℂ))

/-- **Back to `P`**: `𝒫(Λ) ≤ c·𝒫(Λ′)` (`c > 0`) gives `P_{Λ′} ≤ c·P_Λ`. -/
lemma Pk_le_of_Pinv_le (b : SliceBase D γ) {x x' : Coord (n D)} {c : ℝ} (hc : 0 < c)
    (h : Pinv b x ≤ ((c : ℝ) : ℂ) • Pinv b x') :
    Pk b x' ≤ ((c : ℝ) : ℂ) • Pk b x := by
  have hX : (0 : ℝ) < Xi D := lt_of_lt_of_le one_pos one_le_Xi
  -- `P_x⁻¹ ≤ c·P_{x'}⁻¹`
  have h1 : (Pk b x)⁻¹ ≤ ((c : ℝ) : ℂ) • (Pk b x')⁻¹ := by
    have := smul_le_smul_real h (inv_nonneg.2 hX.le)
    simp only [Pinv, smul_smul_real] at this
    have e1 : (Xi D)⁻¹ * Xi D = 1 := inv_mul_cancel₀ hX.ne'
    have e2 : (Xi D)⁻¹ * (c * Xi D) = c := by field_simp
    rw [e1, e2, Complex.ofReal_one, one_smul] at this
    exact this
  have hpdi : ((Pk b x)⁻¹).PosDef := (Pk_posDef b x).inv
  have h2 := inv_anti hpdi h1
  have hd' : IsUnit (Pk b x').det := (isUnit_iff_isUnit_det _).1 (Pk_posDef b x').isUnit
  have hd : IsUnit (Pk b x).det := (isUnit_iff_isUnit_det _).1 (Pk_posDef b x).isUnit
  have e : (((c : ℝ) : ℂ) • (Pk b x')⁻¹)⁻¹ = (((c⁻¹ : ℝ)) : ℂ) • Pk b x' := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, Matrix.mul_nonsing_inv _ hd', ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  rw [e, Matrix.nonsing_inv_nonsing_inv _ hd] at h2
  have h3 := smul_le_smul_real h2 hc.le
  rw [smul_smul_real, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul] at h3
  exact h3

end New.Strip34.Cover
