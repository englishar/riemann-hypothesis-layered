module

public import Strip.New.Strip.Tube
public import Strip.New.Strip.Cover.SkewVol

set_option autoImplicit false

/-! # The determinant inequalities of the S-cell step

* `detW_eq`: `|det(1 + S)|² = det(1 + SᴴS)` for `S = skewOf y`.
* `one_add_trace_le_det`, `det_le_one_add_trace_pow`: `1 + tr P ≤ det(1 + P) ≤ (1 + tr P)^card`
  for `P ≥ 0` (spectral theorem).
* `sum_sq_le_trace_skewOf`, `trace_skewOf_le`: `∑ y² ≤ tr(SᴴS) ≤ 2 ∑ y²`.
* `one_add_eNorm_sq_le_detW`: `1 + |y|² ≤ detW y` (gives `X_bdd`).
* `re_det_add_le`: the cube perturbation `det(1 + (A+B)ᴴ(A+B)) ≤ det(1 + A′ᴴA′)·det(1 + B′ᴴB′)`,
  `A′ = (21/20)A`, `B′ = 5B` (from `(A+B)ᴴ(A+B) ≤ (21/20)²AᴴA + 25BᴴB` and Tube's
  `det_add_conjTranspose_mul_self_le`).
* `re_det_gram_mul_le`, `re_det_gram_le_norm`: real-part forms of Tube's gram inequalities.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator New.RealPlace
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

section Real

lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

end Real

section Det

variable {m : Type} [Fintype m] [DecidableEq m]

lemma re_le_of_le {a b : ℂ} (h : a ≤ b) : a.re ≤ b.re := (Complex.le_def.1 h).1

lemma im_det_eq_zero {M : Matrix m m ℂ} (hM : M.PosSemidef) : M.det.im = 0 := by
  have := (Complex.le_def.1 hM.det_nonneg).2; simp at this; exact this.symm

lemma re_det_nonneg {M : Matrix m m ℂ} (hM : M.PosSemidef) : 0 ≤ M.det.re := by
  have := (Complex.le_def.1 hM.det_nonneg).1; simpa using this

lemma psd_one_add_gram {p : Type} [Fintype p] (X : Matrix p m ℂ) : (1 + Xᴴ * X).PosSemidef :=
  PosSemidef.one.add (posSemidef_conjTranspose_mul_self X)

lemma one_le_re_det_gram {p : Type} [Fintype p] (X : Matrix p m ℂ) : 1 ≤ (1 + Xᴴ * X).det.re := by
  have h := PosSemidef.det_le_det PosSemidef.one (one_le_one_add_conjTranspose_mul_self X)
  simpa using re_le_of_le h

lemma re_le_mul_re {a b c : ℂ} (h : a ≤ b * c) (hb : b.im = 0) : a.re ≤ b.re * c.re := by
  have := re_le_of_le h; simpa [Complex.mul_re, hb] using this

/-- `det(1 + P) = ∏ (1 + λᵢ)` for `P` Hermitian. -/
lemma det_one_add_eq_prod {P : Matrix m m ℂ} (hP : P.IsHermitian) :
    (1 + P).det = ∏ i, (1 + (hP.eigenvalues i : ℂ)) := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix m m ℂ, U = (hP.eigenvectorUnitary : Matrix m m ℂ) := ⟨_, rfl⟩
  have hUU : U * star U = 1 := by rw [hU]; exact Unitary.coe_mul_star_self _
  have hsp : P = U * diagonal (RCLike.ofReal ∘ hP.eigenvalues) * star U := by
    rw [hU]; exact hP.spectral_theorem
  have hd : (1 : Matrix m m ℂ) + diagonal (RCLike.ofReal ∘ hP.eigenvalues) =
      diagonal fun i => 1 + (hP.eigenvalues i : ℂ) := by
    rw [← diagonal_one, diagonal_add]; rfl
  have e : 1 + P = U * (diagonal fun i => 1 + (hP.eigenvalues i : ℂ)) * star U := by
    rw [← hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, ← hsp]
  have h1 : U.det * (star U).det = 1 := by rw [← det_mul, hUU, det_one]
  rw [e, det_mul, det_mul, det_diagonal]
  linear_combination (∏ i, (1 + (hP.eigenvalues i : ℂ))) * h1

lemma det_one_add_eq_ofReal_prod {P : Matrix m m ℂ} (hP : P.IsHermitian) :
    (1 + P).det = ((∏ i, (1 + hP.eigenvalues i) : ℝ) : ℂ) := by
  rw [det_one_add_eq_prod hP]; push_cast; rfl

lemma re_trace_eq_sum {P : Matrix m m ℂ} (hP : P.IsHermitian) :
    P.trace.re = ∑ i, hP.eigenvalues i := by
  rw [hP.trace_eq_sum_eigenvalues, Complex.re_sum]; rfl

/-- `1 + tr P ≤ det(1 + P)` for `P ≥ 0`. -/
lemma one_add_trace_le_det {P : Matrix m m ℂ} (hP : P.PosSemidef) :
    1 + P.trace.re ≤ (1 + P).det.re := by
  rw [det_one_add_eq_ofReal_prod hP.1, Complex.ofReal_re, re_trace_eq_sum hP.1]
  exact one_add_sum_le_prod _ _ fun i _ => hP.eigenvalues_nonneg i

/-- `det(1 + P) ≤ (1 + tr P)^card` for `P ≥ 0`. -/
lemma det_le_one_add_trace_pow {P : Matrix m m ℂ} (hP : P.PosSemidef) :
    (1 + P).det.re ≤ (1 + P.trace.re) ^ Fintype.card m := by
  rw [det_one_add_eq_ofReal_prod hP.1, Complex.ofReal_re, re_trace_eq_sum hP.1]
  have hl := hP.eigenvalues_nonneg
  calc ∏ i, (1 + hP.1.eigenvalues i) ≤ ∏ _i : m, (1 + ∑ j, hP.1.eigenvalues j) :=
        Finset.prod_le_prod₀ (fun i _ => by linarith [hl i]) (fun i _ => by
          linarith [Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)])
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

variable {n p : Type} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- Real part of `det_one_add_gram_mul_le`. -/
lemma re_det_gram_mul_le (X : Matrix m n ℂ) (X' : Matrix n p ℂ) :
    (1 + (X * X')ᴴ * (X * X')).det.re ≤ (1 + Xᴴ * X).det.re * (1 + X'ᴴ * X').det.re :=
  re_le_mul_re (det_one_add_gram_mul_le X X') (im_det_eq_zero (psd_one_add_gram X))

/-- Real part of `det_one_add_gram_le_norm`. -/
lemma re_det_gram_le_norm (A : Matrix m n ℂ) :
    (1 + Aᴴ * A).det.re ≤ (1 + ‖A‖ ^ 2) ^ Fintype.card n := by
  have := re_le_of_le (det_one_add_gram_le_norm A)
  rwa [← Complex.ofReal_pow, Complex.ofReal_re] at this

/-- `det(1 + NNᴴ) = det(1 + NᴴN)`. -/
lemma det_one_add_mul_conjTranspose (N : Matrix m n ℂ) :
    (1 + Nᴴᴴ * Nᴴ).det = (1 + Nᴴ * N).det := by
  rw [conjTranspose_conjTranspose, det_one_add_mul_comm]

/-- `det(1 + (XYXᴴ)ᴴ(XYXᴴ)) ≤ det(1 + XᴴX)²·det(1 + YᴴY)`. -/
lemma re_det_gram_conj_le (X : Matrix m n ℂ) (Y : Matrix n n ℂ) :
    (1 + (X * Y * Xᴴ)ᴴ * (X * Y * Xᴴ)).det.re ≤
      (1 + Xᴴ * X).det.re ^ 2 * (1 + Yᴴ * Y).det.re := by
  have h1 := re_det_gram_mul_le X (Y * Xᴴ)
  have h2 := re_det_gram_mul_le Y Xᴴ
  rw [show X * Y * Xᴴ = X * (Y * Xᴴ) from Matrix.mul_assoc _ _ _]
  rw [det_one_add_mul_conjTranspose] at h2
  have hX0 := re_det_nonneg (psd_one_add_gram X)
  have hY0 := re_det_nonneg (psd_one_add_gram Y)
  calc _ ≤ _ := h1
    _ ≤ (1 + Xᴴ * X).det.re * ((1 + Yᴴ * Y).det.re * (1 + Xᴴ * X).det.re) :=
        mul_le_mul_of_nonneg_left h2 hX0
    _ = _ := by ring

/-- **The cube perturbation**: `(A+B)ᴴ(A+B) ≤ (21/20)²AᴴA + 25BᴴB`, then
`det(X + B′ᴴB′) ≤ det X · det(1 + B′ᴴB′)`. -/
lemma re_det_add_le (A B : Matrix m n ℂ) :
    (1 + (A + B)ᴴ * (A + B)).det.re ≤
      (1 + ((21 / 20 : ℂ) • A)ᴴ * ((21 / 20 : ℂ) • A)).det.re *
        (1 + ((5 : ℂ) • B)ᴴ * ((5 : ℂ) • B)).det.re := by
  set A' := (21 / 20 : ℂ) • A
  set B' := (5 : ℂ) • B
  have hX : (1 : Matrix n n ℂ) ≤ 1 + A'ᴴ * A' := one_le_one_add_conjTranspose_mul_self A'
  have hle : 1 + (A + B)ᴴ * (A + B) ≤ (1 + A'ᴴ * A') + B'ᴴ * B' := by
    rw [le_iff]
    set C := (1 / 4 : ℂ) • A - (4 : ℂ) • B
    set C₂ := (1 / 5 : ℂ) • A
    set C₃ := (2 : ℂ) • B
    have e : (1 + A'ᴴ * A') + B'ᴴ * B' - (1 + (A + B)ᴴ * (A + B)) =
        Cᴴ * C + C₂ᴴ * C₂ + C₃ᴴ * C₃ + C₃ᴴ * C₃ := by
      simp only [A', B', C, C₂, C₃, conjTranspose_smul, conjTranspose_add, conjTranspose_sub,
        Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Complex.star_def, map_div₀, map_ofNat, map_one]
      module
    rw [e]
    exact (((posSemidef_conjTranspose_mul_self C).add (posSemidef_conjTranspose_mul_self C₂)).add
      (posSemidef_conjTranspose_mul_self C₃)).add (posSemidef_conjTranspose_mul_self C₃)
  have h1 := re_le_of_le (PosSemidef.det_le_det (psd_one_add_gram _) hle)
  have h2 := re_le_mul_re (det_add_conjTranspose_mul_self_le hX B')
    (im_det_eq_zero (psd_one_add_gram A'))
  exact h1.trans h2

end Det

/-! ### `detW` and the skew coordinates -/

section Skew

variable {r : ℕ}

/-- `|det(1 + S)|² = det(1 + SᴴS)` (`Sᴴ = −S`). -/
lemma detW_eq (y : Fin r × Fin r → ℝ) :
    detW y = (1 + (skewOf y)ᴴ * skewOf y).det.re := by
  have e : (1 + skewOf y)ᴴ * (1 + skewOf y) = 1 + (skewOf y)ᴴ * skewOf y := by
    rw [conjTranspose_add, conjTranspose_one, skewOf_conjTranspose]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul]
    abel
  rw [detW, ← e, det_mul, det_conjTranspose, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma skewOf_add (y y' : Fin r × Fin r → ℝ) : skewOf (y + y') = skewOf y + skewOf y' := by
  ext i j
  simp only [skewOf, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> apply Complex.ext <;> simp <;> ring

lemma normSq_skewOf_le (y : Fin r × Fin r → ℝ) (i j : Fin r) :
    y (i, j) ^ 2 ≤ Complex.normSq (skewOf y i j) ∧
      Complex.normSq (skewOf y i j) ≤ y (i, j) ^ 2 + y (j, i) ^ 2 := by
  unfold skewOf
  split_ifs with h1 h2
  · simp [Complex.normSq_mk]; constructor <;> nlinarith [sq_nonneg (y (j, i))]
  · subst h2; simp [Complex.normSq_mk]; constructor <;> nlinarith [sq_nonneg (y (i, i))]
  · simp [Complex.normSq_mk]; constructor <;> nlinarith [sq_nonneg (y (j, i))]

lemma re_trace_gram (S : Matrix (Fin r) (Fin r) ℂ) :
    (Sᴴ * S).trace.re = ∑ i, ∑ j, Complex.normSq (S i j) := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply, Complex.mul_re]

lemma sum_sq_le_trace_skewOf (y : Fin r × Fin r → ℝ) :
    ∑ q, y q ^ 2 ≤ ((skewOf y)ᴴ * skewOf y).trace.re := by
  rw [re_trace_gram, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (normSq_skewOf_le y i j).1

lemma trace_skewOf_le (y : Fin r × Fin r → ℝ) :
    ((skewOf y)ᴴ * skewOf y).trace.re ≤ 2 * ∑ q, y q ^ 2 := by
  rw [re_trace_gram]
  calc ∑ i, ∑ j, Complex.normSq (skewOf y i j) ≤ ∑ i, ∑ j, (y (i, j) ^ 2 + y (j, i) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (normSq_skewOf_le y i j).2
    _ = 2 * ∑ q, y q ^ 2 := by
        simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
        rw [Finset.sum_comm (f := fun i j => y (j, i) ^ 2)]
        ring

/-- **`1 + |y|² ≤ detW y`** (`det(1 + P) ≥ 1 + tr P`). -/
lemma one_add_sum_sq_le_detW (y : Fin r × Fin r → ℝ) : 1 + ∑ q, y q ^ 2 ≤ detW y := by
  rw [detW_eq]
  linarith [sum_sq_le_trace_skewOf y, one_add_trace_le_det (posSemidef_conjTranspose_mul_self (skewOf y))]

/-- `skewOf` inverts `skewCoords` on skew-Hermitian matrices. -/
lemma skewOf_skewCoords {M : Matrix (Fin r) (Fin r) ℂ} (hM : Mᴴ = -M) :
    skewOf (fun q : Fin r × Fin r => if q.1 < q.2 then (M q.1 q.2).re else (M q.1 q.2).im) = M := by
  have h : ∀ i j, M j i = -star (M i j) := fun i j => by
    have := congrFun (congrFun hM i) j
    simp only [conjTranspose_apply, Matrix.neg_apply] at this
    rw [← star_star (M j i), this, star_neg]
  ext i j
  unfold skewOf
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp only [hij, ite_true, hij.not_gt, ite_false]
    apply Complex.ext <;> simp [h i j]
  · have := h i i
    have hre : (M i i).re = 0 := by
      have := congrArg Complex.re this; simp at this; linarith
    apply Complex.ext <;> simp [hre]
  · simp only [hij, ite_true, hij.not_gt, ite_false, hij.ne']
    apply Complex.ext <;> simp [h j i]

end Skew

end New.Strip34.Cover
