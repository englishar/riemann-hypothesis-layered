module

public import Strip.New.Strip.Cover.ClassBoxes

set_option autoImplicit false

/-! # The type of a class (`c_Q = 1`)

Lemma 3.4. For a class `Λ` with `|Λ⁻¹Z|_F ≤ R₁`, put
`C := Λ⁻¹Z` (`n × n`, `det C = det Z`), `C_E` its first `ϱ` columns and `P_Λ := C_Eᴴ C_E`
(`Q_Λ = P_Λ^{−1/2}`, so `1 + Q_Λ² = 1 + P_Λ⁻¹`). Then

* `det_typeP_ge`: `|det Z|² ≤ det P_Λ · R₁²` (Lemma 1.2 (2), tall block);
* `det_one_add_typeP_le`: `det(1 + P_Λ) ≤ (ϱ + R₁²)^ϱ` (eigenvalues; the paper's AM–GM gives
  `(1 + R₁²/ϱ)^ϱ`, this is the cruder polynomial bound, same `T`-exponent);
* **`det_one_add_typeP_inv_le`**: `det(1 + Q_Λ²) ≤ (ϱ + R₁²)^ϱ · R₁² / |det Z|²`, and with
  `|det Z|⁻² ≤ T`: `≤ (ϱ + R₁²)^ϱ · R₁² · T`, i.e. **`c_Q = 1`**.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder

namespace New.ShearHaar

variable {ϱ : ℕ}

/-- `Σ_{i,j} |C_{ij}|²`. -/
def frobSq {m p : Type*} [Fintype m] [Fintype p] (C : Matrix m p ℂ) : ℝ := ∑ i, ∑ j, ‖C i j‖ ^ 2

/-- The type matrix `P = C_Eᴴ C_E` of `C` (first `ϱ` columns). -/
def typeP (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) : Matrix (Fin ϱ) (Fin ϱ) ℂ :=
  (C.submatrix id Fin.castSucc)ᴴ * C.submatrix id Fin.castSucc

theorem typeP_posSemidef (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) : (typeP C).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem frobSq_nonneg {m p : Type*} [Fintype m] [Fintype p] (C : Matrix m p ℂ) : 0 ≤ frobSq C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- For a positive semidefinite `H`: `det H ≤ (tr H)^ϱ` (each eigenvalue is at most the trace). -/
theorem det_re_le_trace_pow {H : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hH : H.PosSemidef) :
    H.det.re ≤ H.trace.re ^ ϱ := by
  rw [hH.1.det_eq_prod_eigenvalues, hH.1.trace_eq_sum_eigenvalues]
  first
  | simp only [← RCLike.ofReal_prod, ← RCLike.ofReal_sum]
  | simp only [← Complex.ofReal_prod, ← Complex.ofReal_sum, Complex.ofReal_re]
  | norm_cast
  have hev := hH.eigenvalues_nonneg
  calc ∏ i, hH.1.eigenvalues i ≤ ∏ _i : Fin ϱ, ∑ j, hH.1.eigenvalues j :=
        by
          gcongr with i
          all_goals first
            | exact hev _
            | exact fun i _ => hev i
            | exact Finset.single_le_sum (f := hH.1.eigenvalues) (fun j _ => hev j)
                (Finset.mem_univ _)
    _ = (∑ j, hH.1.eigenvalues j) ^ ϱ := by simp

theorem trace_typeP_re (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    (typeP C).trace.re = ∑ j : Fin ϱ, ∑ i, ‖C i j.castSucc‖ ^ 2 := by
  simp only [typeP, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, id, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem trace_typeP_re_le (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    (typeP C).trace.re ≤ frobSq C := by
  rw [trace_typeP_re, frobSq, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  linarith [sq_nonneg ‖C i (Fin.last ϱ)‖]

theorem lastCol_le_frobSq (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    ∑ i, ‖C i (Fin.last ϱ)‖ ^ 2 ≤ frobSq C :=
  Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => ‖C i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

/-- **Lemma 3.4 (1)**: `|det C|² ≤ det P · |C|_F²`. -/
theorem det_typeP_ge (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    ‖C.det‖ ^ 2 ≤ (typeP C).det.re * frobSq C := by
  have h0 : 0 ≤ (typeP C).det.re := re_nonneg_of_nonneg (typeP_posSemidef C).det_nonneg
  exact (normSq_det_le_tallBlock C).trans (mul_le_mul_of_nonneg_left (lastCol_le_frobSq C) h0)

/-- **Lemma 3.4 (2)**: `det(1 + P) ≤ (ϱ + |C|_F²)^ϱ`. -/
theorem det_one_add_typeP_le (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    (1 + typeP C).det.re ≤ ((ϱ : ℝ) + frobSq C) ^ ϱ := by
  have hH : (1 + typeP C).PosSemidef := Matrix.PosSemidef.one.add (typeP_posSemidef C)
  refine (det_re_le_trace_pow hH).trans (pow_le_pow_left₀ ?_ ?_ ϱ)
  · exact re_nonneg_of_nonneg hH.trace_nonneg
  · rw [Matrix.trace_add, Complex.add_re, Matrix.trace_one]
    simp only [Fintype.card_fin, Complex.natCast_re]
    linarith [trace_typeP_re_le C]

theorem det_typeP_ofReal (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    (typeP C).det = ((typeP C).det.re : ℂ) :=
  Complex.ext rfl (by simpa using im_eq_zero_of_nonneg (typeP_posSemidef C).det_nonneg)

/-- **Lemma 3.4 (3)**: `det(1 + Q²) = det(1 + P⁻¹) ≤ (ϱ + |C|_F²)^ϱ · |C|_F² / |det C|²`. -/
theorem det_one_add_typeP_inv_le (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) (hC : C.det ≠ 0) :
    (1 + (typeP C)⁻¹).det.re ≤ ((ϱ : ℝ) + frobSq C) ^ ϱ * frobSq C / ‖C.det‖ ^ 2 := by
  have hge := det_typeP_ge C
  have hd2 : 0 < ‖C.det‖ ^ 2 := by positivity
  have hF : 0 < frobSq C := by
    by_contra h; push_neg at h
    have h0 : frobSq C = 0 := le_antisymm h (frobSq_nonneg C)
    rw [h0, mul_zero] at hge; linarith
  have hdP : 0 < (typeP C).det.re := by
    by_contra h; push_neg at h; nlinarith
  have hPne : (typeP C).det ≠ 0 := fun h => by simp [h] at hdP
  have hU : IsUnit (typeP C) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hPne)
  have e : 1 + (typeP C)⁻¹ = (typeP C)⁻¹ * (1 + typeP C) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU),
      add_comm]
  rw [e, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_typeP_ofReal C,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have h1 := det_one_add_typeP_le C
  have h2 : ((typeP C).det.re)⁻¹ ≤ frobSq C / ‖C.det‖ ^ 2 := by
    rw [inv_le_comm₀ hdP (by positivity), inv_div, div_le_iff₀ hF]; exact hge
  have h3 : 0 ≤ (1 + typeP C).det.re :=
    re_nonneg_of_nonneg (Matrix.PosSemidef.one.add (typeP_posSemidef C)).det_nonneg
  calc ((typeP C).det.re)⁻¹ * (1 + typeP C).det.re
      ≤ frobSq C / ‖C.det‖ ^ 2 * ((ϱ : ℝ) + frobSq C) ^ ϱ :=
        mul_le_mul h2 h1 h3 (by positivity)
    _ = _ := by ring

/-- The class matrix `C_Λ = Λ⁻¹Z` has `det C_Λ = det Z` and `|C_Λ|_F² = q_Z(Λ)`. -/
theorem det_lam_inv_mul (x : Coord (ϱ + 1)) (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    ((lam x)⁻¹ * Z).det = Z.det := by
  rw [Matrix.det_mul, (isLU_lam x).inv.det, one_mul]

theorem frobSq_lam_inv_mul (x : Coord (ϱ + 1)) (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) :
    frobSq ((lam x)⁻¹ * Z) = shearQ Z x := rfl

/-- **The class type, `c_Q = 1`** (+ `|det Z|⁻² ≤ T`): for `|Λ⁻¹Z|_F ≤ R₁`,
`det P_Λ ≥ |det Z|²/R₁²`, `det(1 + P_Λ) ≤ (ϱ + R₁²)^ϱ` and
`det(1 + Q_Λ²) ≤ (ϱ + R₁²)^ϱ · R₁² · T`. -/
theorem classType_le {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ} (hZ : Z.det ≠ 0) {T R₁ : ℝ}
    (hT : ‖Z.det‖⁻¹ ^ 2 ≤ T) {x : Coord (ϱ + 1)} (hx : shearQ Z x ≤ R₁ ^ 2) :
    ‖Z.det‖ ^ 2 ≤ (typeP ((lam x)⁻¹ * Z)).det.re * R₁ ^ 2 ∧
      (1 + typeP ((lam x)⁻¹ * Z)).det.re ≤ ((ϱ : ℝ) + R₁ ^ 2) ^ ϱ ∧
      (1 + (typeP ((lam x)⁻¹ * Z))⁻¹).det.re ≤ ((ϱ : ℝ) + R₁ ^ 2) ^ ϱ * R₁ ^ 2 * T := by
  set C := (lam x)⁻¹ * Z
  have hdet : C.det = Z.det := det_lam_inv_mul x Z
  have hF : frobSq C ≤ R₁ ^ 2 := hx
  have hF0 := frobSq_nonneg C
  have h0 : 0 ≤ (typeP C).det.re := re_nonneg_of_nonneg (typeP_posSemidef C).det_nonneg
  refine ⟨?_, (det_one_add_typeP_le C).trans (pow_le_pow_left₀ (by positivity) (by linarith) _),
    ?_⟩
  · rw [← hdet]; exact (det_typeP_ge C).trans (mul_le_mul_of_nonneg_left hF h0)
  · have h1 := det_one_add_typeP_inv_le C (hdet ▸ hZ)
    rw [hdet] at h1
    have hd : 0 < ‖Z.det‖ ^ 2 := by positivity
    refine h1.trans ?_
    rw [div_eq_mul_inv, ← inv_pow]
    have hp : 0 ≤ ((ϱ : ℝ) + frobSq C) ^ ϱ := by positivity
    calc ((ϱ : ℝ) + frobSq C) ^ ϱ * frobSq C * ‖Z.det‖⁻¹ ^ 2
        ≤ ((ϱ : ℝ) + R₁ ^ 2) ^ ϱ * R₁ ^ 2 * T := by
          gcongr
end New.ShearHaar
