module

public import Strip.New.Strip.Tube

/-!
# The Löwner net count

A pivoted-LDL net for `𝒦_K = {P ≥ 1, det P ≤ e^K}`: Lemma A (`exists_pivoted_ldl`), Lemma B
(`exists_graded_rounding`), Lemma C (`one_add_strictLower_conj_diag`), the label and the cover
(`le_smul_of_loewnerLabel_eq`), and the count (`exists_loewnerNet`).
-/

@[expose] public section

noncomputable section

namespace New.RealPlace

open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace

set_option linter.unusedSectionVars false

section QuadForm

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma star_dotProduct_self_eq (v : n → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
  push_cast; rfl

lemma qf_conjTranspose_mul_self (A : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = ((‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_dotProduct_self_eq, star_mulVec]

lemma qf_smul_one (c : ℝ) (x : n → ℂ) :
    star x ⬝ᵥ (((c : ℂ) • (1 : Matrix n n ℂ)) *ᵥ x) = ((c * ‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, star_dotProduct_self_eq]
  push_cast; simp [smul_eq_mul]

lemma isHermitian_real_smul_one (c : ℝ) : ((c : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one]; simp

/-- Löwner comparison of `AᴴA` with scalars from norm bounds. -/
lemma smul_one_le_conjTranspose_mul_self {A : Matrix n n ℂ} {c : ℝ}
    (h : ∀ x : n → ℂ, c * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2) :
    (c : ℂ) • (1 : Matrix n n ℂ) ≤ Aᴴ * A := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_conjTranspose_mul_self A).sub (isHermitian_real_smul_one c), fun x ↦ ?_⟩
  rw [sub_mulVec, dotProduct_sub, qf_conjTranspose_mul_self, qf_smul_one, ← Complex.ofReal_sub,
    Complex.zero_le_real]
  linarith [h x]

lemma conjTranspose_mul_self_le_smul_one {A : Matrix n n ℂ} {c : ℝ}
    (h : ∀ x : n → ℂ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 x‖ ^ 2) :
    Aᴴ * A ≤ (c : ℂ) • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_real_smul_one c).sub (isHermitian_conjTranspose_mul_self A), fun x ↦ ?_⟩
  rw [sub_mulVec, dotProduct_sub, qf_conjTranspose_mul_self, qf_smul_one, ← Complex.ofReal_sub,
    Complex.zero_le_real]
  linarith [h x]

/-- The Frobenius bound `‖Gx‖ ≤ ‖G‖_F ‖x‖`. -/
lemma norm_mulVec_le_frobenius (G : Matrix n n ℂ) (x : n → ℂ) :
    ‖WithLp.toLp 2 (G *ᵥ x)‖ ^ 2 ≤ (∑ i, ∑ j, ‖G i j‖ ^ 2) * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : (G *ᵥ x) i = ⟪WithLp.toLp 2 (star fun j ↦ G i j), WithLp.toLp 2 x⟫_ℂ := by
    rw [EuclideanSpace.inner_toLp_toLp, star_star, mulVec, dotProduct_comm]
  rw [WithLp.ofLp_toLp, h1]
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (star fun j ↦ G i j)) (WithLp.toLp 2 x)
  have h3 : ‖WithLp.toLp 2 (star fun j ↦ G i j)‖ ^ 2 = ∑ j, ‖G i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  calc ‖⟪WithLp.toLp 2 (star fun j ↦ G i j), WithLp.toLp 2 x⟫_ℂ‖ ^ 2
      ≤ (‖WithLp.toLp 2 (star fun j ↦ G i j)‖ * ‖WithLp.toLp 2 x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = _ := by rw [mul_pow, h3]

/-- `(1 − g)² ≤ (1 + G)(1 + G)ᴴ ≤ (1 + g)²` when `‖G‖_F ≤ g < 1`. -/
lemma one_add_mul_conjTranspose_bounds {G : Matrix n n ℂ} {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hG : ∑ i, ∑ j, ‖G i j‖ ^ 2 ≤ g ^ 2) :
    (((1 - g) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ (1 + G) * (1 + G)ᴴ ∧
      (1 + G) * (1 + G)ᴴ ≤ (((1 + g) ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  set A : Matrix n n ℂ := (1 + G)ᴴ
  have hA : (1 + G) * (1 + G)ᴴ = Aᴴ * A := by simp [A]
  have hGH : ∀ x : n → ℂ, ‖WithLp.toLp 2 (Gᴴ *ᵥ x)‖ ≤ g * ‖WithLp.toLp 2 x‖ := by
    intro x
    have h := norm_mulVec_le_frobenius Gᴴ x
    have hs : ∑ i, ∑ j, ‖Gᴴ i j‖ ^ 2 = ∑ i, ∑ j, ‖G i j‖ ^ 2 := by
      simp only [conjTranspose_apply, norm_star]; exact Finset.sum_comm
    rw [hs] at h
    have h' : ‖WithLp.toLp 2 (Gᴴ *ᵥ x)‖ ^ 2 ≤ (g * ‖WithLp.toLp 2 x‖) ^ 2 := by
      rw [mul_pow]; exact h.trans (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'
  have hAx : ∀ x : n → ℂ, WithLp.toLp 2 (A *ᵥ x) = WithLp.toLp 2 x + WithLp.toLp 2 (Gᴴ *ᵥ x) := by
    intro x; simp [A, add_mulVec]
  rw [hA]
  constructor
  · refine smul_one_le_conjTranspose_mul_self fun x ↦ ?_
    rw [hAx, ← mul_pow]
    have h1 := norm_sub_norm_le (WithLp.toLp 2 x) (-WithLp.toLp 2 (Gᴴ *ᵥ x))
    rw [sub_neg_eq_add, norm_neg] at h1
    have h2 := hGH x
    have h3 : 0 ≤ (1 - g) * ‖WithLp.toLp 2 x‖ := mul_nonneg (by linarith) (norm_nonneg _)
    exact pow_le_pow_left₀ h3 (by nlinarith) 2
  · refine conjTranspose_mul_self_le_smul_one fun x ↦ ?_
    rw [hAx, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by nlinarith [hGH x])) 2

lemma conj_le_conj {A B : Matrix n n ℂ} (h : A ≤ B) (M : Matrix n n ℂ) :
    M * A * Mᴴ ≤ M * B * Mᴴ := by
  rw [Matrix.le_iff] at h ⊢
  have := h.mul_mul_conjTranspose_same M
  rwa [mul_sub, sub_mul] at this

lemma real_smul_le_real_smul {A : Matrix n n ℂ} (hA : 0 ≤ A) {a b : ℝ} (hab : a ≤ b) :
    (a : ℂ) • A ≤ (b : ℂ) • A := by
  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
  rw [Matrix.le_iff, sub_zero] at hA
  exact hA.smul (Complex.zero_le_real.2 (by linarith))

/-- **Lemma C**: with `D = diag(δ²)` and
`Σ (|F_ij| δ_j/δ_i)² ≤ g² < 1`, `(1 − g)² D ≤ (1 + F) D (1 + F)ᴴ ≤ (1 + g)² D`. -/
theorem one_add_strictLower_conj_diag {δ : n → ℝ} (hδ : ∀ i, 0 < δ i)
    {F : Matrix n n ℂ} {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hFg : ∑ i, ∑ j, (‖F i j‖ * δ j / δ i) ^ 2 ≤ g ^ 2) :
    (((1 - g) ^ 2 : ℝ) : ℂ) • diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) ≤
        (1 + F) * diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) * (1 + F)ᴴ ∧
      (1 + F) * diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) * (1 + F)ᴴ ≤
        (((1 + g) ^ 2 : ℝ) : ℂ) • diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) := by
  set Δ : Matrix n n ℂ := diagonal fun i ↦ ((δ i : ℝ) : ℂ)
  set G : Matrix n n ℂ := Matrix.of fun i j ↦ F i j * (δ j : ℂ) / (δ i : ℂ)
  have hδc : ∀ i, ((δ i : ℝ) : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.2 (hδ i).ne'
  have hΔH : Δᴴ = Δ := by simp [Δ, diagonal_conjTranspose]
  have hD : diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) = Δ * Δᴴ := by
    rw [hΔH]; simp [Δ, diagonal_mul_diagonal, sq]
  have hFG : (1 + F) * Δ = Δ * (1 + G) := by
    ext i j
    simp only [Δ, G, mul_diagonal, diagonal_mul, Matrix.add_apply, of_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp only [one_apply_eq]; field_simp [hδc i]
    · simp only [one_apply_ne hij, zero_add]; field_simp [hδc i]
  have hmid : (1 + F) * diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) * (1 + F)ᴴ =
      Δ * ((1 + G) * (1 + G)ᴴ) * Δᴴ := by
    rw [hD, ← Matrix.mul_assoc, hFG, Matrix.mul_assoc, ← conjTranspose_mul, hFG,
      conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hsc : ∀ c : ℝ, (c : ℂ) • diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) =
      Δ * ((c : ℂ) • (1 : Matrix n n ℂ)) * Δᴴ := by
    intro c; rw [hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hG : ∑ i, ∑ j, ‖G i j‖ ^ 2 ≤ g ^ 2 := by
    refine le_trans (le_of_eq ?_) hFg
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [G, of_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hδ i), abs_of_pos (hδ j)]
  obtain ⟨h1, h2⟩ := one_add_mul_conjTranspose_bounds hg0 hg1 hG
  rw [hmid, hsc, hsc]
  exact ⟨conj_le_conj h1 Δ, conj_le_conj h2 Δ⟩

end QuadForm

/-! ## Lemma B: graded rounding -/

section Rounding

lemma abs_round_le (x : ℝ) : |((round x : ℤ) : ℝ)| ≤ |x| + 1 / 2 := by
  have := abs_sub_round x
  calc |((round x : ℤ) : ℝ)| = |x - (x - round x)| := by ring_nf
    _ ≤ |x| + |x - round x| := abs_sub _ _
    _ ≤ |x| + 1 / 2 := by linarith

lemma abs_round_le_floor {x c : ℝ} (hx : |x| ≤ c) : |round x| ≤ ⌊c + 1 / 2⌋ := by
  rw [Int.le_floor, Int.cast_abs]; linarith [abs_round_le x]

/-- Rounding `t` to the Gaussian grid `h ℤ[i]`. -/
lemma round_gaussian (t : ℂ) {h : ℝ} (hh : 0 < h) :
    ‖(h : ℂ) * ((round (t.re / h) : ℂ) + (round (t.im / h) : ℂ) * Complex.I) - t‖ ^ 2 ≤ h ^ 2 / 2 := by
  have e1 := abs_sub_round (t.re / h)
  have e2 := abs_sub_round (t.im / h)
  set a : ℤ := round (t.re / h)
  set b : ℤ := round (t.im / h)
  have hre : ((h : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) - t).re = h * a - t.re := by simp
  have him : ((h : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) - t).im = h * b - t.im := by simp
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have k1 : |h * a - t.re| ≤ h / 2 := by
    have : h * a - t.re = -h * (t.re / h - a) := by field_simp; ring
    rw [this, abs_mul, abs_neg, abs_of_pos hh]; nlinarith
  have k2 : |h * b - t.im| ≤ h / 2 := by
    have : h * b - t.im = -h * (t.im / h - b) := by field_simp; ring
    rw [this, abs_mul, abs_neg, abs_of_pos hh]; nlinarith
  have q1 := sq_le_sq' (abs_le.1 k1).1 (abs_le.1 k1).2
  have q2 := sq_le_sq' (abs_le.1 k2).1 (abs_le.1 k2).2
  nlinarith

variable {m : ℕ}

/-- **Lemma B**: a strictly lower `F` with `L(1 + F)` on the
graded grid `h_ij ℤ[i]` below the diagonal and `|F_ij|² ≤ h_ij²/2`. -/
theorem exists_graded_rounding {L : Matrix (Fin m) (Fin m) ℂ}
    (hL1 : ∀ i, L i i = 1) (hL0 : ∀ i j, i < j → L i j = 0) (hL : ∀ i j, ‖L i j‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : m * ε ≤ 1 / 5) {h : Fin m → Fin m → ℝ}
    (hh : ∀ i j, j < i → 0 < h i j ∧ h i j ≤ ε) :
    ∃ (F : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m → Fin m → ℤ),
      (∀ i j, ¬ j < i → F i j = 0) ∧ (∀ i j, j < i → ‖F i j‖ ^ 2 ≤ h i j ^ 2 / 2) ∧
      (∀ i j, j < i → (L * (1 + F)) i j = (h i j : ℂ) * (a i j + b i j * Complex.I)) ∧
      ∀ i j, j < i → |a i j| ≤ ⌊6 / (5 * h i j) + 1 / 2⌋ ∧ |b i j| ≤ ⌊6 / (5 * h i j) + 1 / 2⌋ := by
  -- invariant: rows `< r` are done, the others are zero
  have key : ∀ r : ℕ, ∃ (F : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m → Fin m → ℤ),
      (∀ i j, ¬ (j < i ∧ i.val < r) → F i j = 0) ∧
      (∀ i j, j < i → i.val < r → ‖F i j‖ ^ 2 ≤ h i j ^ 2 / 2 ∧
        (L * (1 + F)) i j = (h i j : ℂ) * (a i j + b i j * Complex.I) ∧
        |a i j| ≤ ⌊6 / (5 * h i j) + 1 / 2⌋ ∧ |b i j| ≤ ⌊6 / (5 * h i j) + 1 / 2⌋) := by
    intro r
    induction r with
    | zero => exact ⟨0, 0, 0, fun _ _ _ ↦ rfl, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ r ih =>
      obtain ⟨F, a, b, hF0, hF⟩ := ih
      by_cases hr : r < m
      swap
      · refine ⟨F, a, b, fun i j hij ↦ hF0 i j fun h' ↦ hij ⟨h'.1, by omega⟩,
          fun i j hji hi ↦ hF i j hji (by omega)⟩
      set i₀ : Fin m := ⟨r, hr⟩
      have hFε : ∀ q j, ‖F q j‖ ≤ ε := by
        intro q j
        by_cases hq : j < q ∧ q.val < r
        · have h1 := (hF q j hq.1 hq.2).1
          have h2 := hh q j hq.1
          have : ‖F q j‖ ^ 2 ≤ ε ^ 2 := by nlinarith
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε0 two_ne_zero).1 this
        · rw [hF0 q j hq, norm_zero]; exact hε0
      set t : Fin m → ℂ := fun j ↦ (L * (1 + F)) i₀ j
      have ht : ∀ j, ‖t j‖ ≤ 6 / 5 := by
        intro j
        have e : t j = L i₀ j + ∑ q, L i₀ q * F q j := by
          simp only [t]; rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
        rw [e]
        calc ‖L i₀ j + ∑ q, L i₀ q * F q j‖ ≤ 1 + ∑ q : Fin m, ε := by
              refine (norm_add_le _ _).trans (add_le_add (hL _ _) ((norm_sum_le _ _).trans ?_))
              refine Finset.sum_le_sum fun q _ ↦ ?_
              rw [norm_mul]
              exact (mul_le_of_le_one_left (norm_nonneg _) (hL _ _)).trans (hFε q j)
          _ ≤ 6 / 5 := by simp; linarith
      set a' : Fin m → Fin m → ℤ := fun i j ↦ if i = i₀ then round ((t j).re / h i₀ j) else a i j
      set b' : Fin m → Fin m → ℤ := fun i j ↦ if i = i₀ then round ((t j).im / h i₀ j) else b i j
      set E : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦
        if i = i₀ ∧ j < i₀ then (h i₀ j : ℂ) * ((a' i₀ j : ℂ) + (b' i₀ j : ℂ) * Complex.I) - t j
        else 0
      have hLE : ∀ i j, (L * E) i j = L i i₀ * E i₀ j := by
        intro i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · intro q _ hq; simp [E, hq]
        · simp
      have hrow : ∀ i j, (L * (1 + (F + E))) i j = (L * (1 + F)) i j + L i i₀ * E i₀ j := by
        intro i j
        rw [← add_assoc, Matrix.mul_add (L) (1 + F) E, Matrix.add_apply, hLE]
      refine ⟨F + E, a', b', fun i j hij ↦ ?_, fun i j hji hi ↦ ?_⟩
      · rw [Matrix.add_apply, hF0 i j fun h' ↦ hij ⟨h'.1, by omega⟩, zero_add]
        simp only [E, of_apply]
        rw [if_neg]
        rintro ⟨rfl, hj⟩
        exact hij ⟨hj, by simp [i₀]⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
        · -- an old row
          have hne : i ≠ i₀ := fun h' ↦ by rw [h'] at hi'; simp [i₀] at hi'
          have hE : E i j = 0 := by simp [E, hne]
          have hLi : L i i₀ = 0 := hL0 _ _ (by rw [Fin.lt_def]; simpa [i₀] using hi')
          obtain ⟨k1, k2, k3, k4⟩ := hF i j hji hi'
          refine ⟨by rw [Matrix.add_apply, hE, add_zero]; exact k1, ?_, ?_, ?_⟩
          · rw [hrow, hLi, zero_mul, add_zero, k2]; simp [a', b', hne]
          · simpa [a', hne] using k3
          · simpa [b', hne] using k4
        · -- the new row
          have hi₀ : i = i₀ := Fin.ext hi'
          subst hi₀
          have hF00 : F i₀ j = 0 := hF0 _ _ fun h' ↦ by simp [i₀] at h'
          have hEij : E i₀ j = (h i₀ j : ℂ) * ((a' i₀ j : ℂ) + (b' i₀ j : ℂ) * Complex.I) - t j := by
            simp [E, hji]
          have hpos := (hh _ _ hji).1
          have hc : 6 / 5 / h i₀ j = 6 / (5 * h i₀ j) := by field_simp
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Matrix.add_apply, hF00, zero_add, hEij]
            simpa [a', b'] using round_gaussian (t j) hpos
          · rw [hrow, hL1, one_mul, hEij]; simp only [t]; ring
          · simp only [a', if_pos rfl]
            refine abs_round_le_floor ?_
            rw [abs_div, abs_of_pos hpos, ← hc]
            exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (ht j)) hpos.le
          · simp only [b', if_pos rfl]
            refine abs_round_le_floor ?_
            rw [abs_div, abs_of_pos hpos, ← hc]
            exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans (ht j)) hpos.le
  obtain ⟨F, a, b, hF0, hF⟩ := key m
  refine ⟨F, a, b, fun i j hij ↦ hF0 i j fun h' ↦ hij h'.1, fun i j hji ↦ (hF i j hji i.2).1,
    fun i j hji ↦ (hF i j hji i.2).2.1, fun i j hji ↦ (hF i j hji i.2).2.2⟩

end Rounding

/-! ## Lemma A: pivoted LDL -/

section PivotedLDL

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma isHermitian_of_one_le {P : Matrix n n ℂ} (hP : 1 ≤ P) : P.IsHermitian := by
  have h := (Matrix.le_iff.1 hP).1.add isHermitian_one
  rwa [sub_add_cancel] at h

lemma one_le_re_diag {P : Matrix n n ℂ} (hP : 1 ≤ P) (i : n) : 1 ≤ (P i i).re := by
  have h := (Matrix.le_iff.1 hP).diag_nonneg (i := i)
  rw [Matrix.sub_apply, one_apply_eq] at h
  have := (Complex.le_def.1 h).1
  simp at this; linarith

lemma one_le_submatrix_equiv {P : Matrix n n ℂ} (hP : 1 ≤ P) (e : n ≃ n) :
    1 ≤ P.submatrix e e := by
  rw [Matrix.le_iff] at hP ⊢
  have := hP.submatrix e
  have e1 : (P - 1).submatrix e e = P.submatrix e e - 1 := by
    ext i j; simp [Matrix.one_apply]
  rwa [e1] at this

lemma diag_eq_re {P : Matrix n n ℂ} (hP : P.IsHermitian) (i : n) : P i i = ((P i i).re : ℂ) := by
  have h := hP.apply i i
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have := congrArg Complex.im h
    simp at this; linarith

lemma star_dotProduct_swap {k : Type*} [Fintype k] (v x : k → ℂ) :
    star (star v ⬝ᵥ x) = star x ⬝ᵥ v := by
  simp [dotProduct, star_sum, mul_comm]

variable {m : ℕ}

/-- The quadratic form of `Q` at `(y₀, x)` in block form. -/
lemma qf_cons (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (y₀ : ℂ) (x : Fin m → ℂ) :
    star (Fin.cons y₀ x : Fin (m + 1) → ℂ) ⬝ᵥ (Q *ᵥ Fin.cons y₀ x) =
      star y₀ * (Q 0 0 * y₀ + (fun j ↦ Q 0 j.succ) ⬝ᵥ x) +
        star x ⬝ᵥ (fun i ↦ Q i.succ 0 * y₀) +
        star x ⬝ᵥ ((Q.submatrix Fin.succ Fin.succ) *ᵥ x) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.star_apply,
    submatrix_apply, mul_add, Finset.sum_add_distrib]
  ring

lemma star_cons_dotProduct_self (y₀ : ℂ) (x : Fin m → ℂ) :
    star (Fin.cons y₀ x : Fin (m + 1) → ℂ) ⬝ᵥ (Fin.cons y₀ x : Fin (m + 1) → ℂ) =
      star y₀ * y₀ + star x ⬝ᵥ x := by
  simp [dotProduct, Fin.sum_univ_succ]

/-- The Schur complement of the pivot `Q₀₀ = p` is `≥ 1` when `Q ≥ 1`. -/
lemma one_le_schur {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hQ : 1 ≤ Q) {p : ℝ}
    (hp : 0 < p) (hQ00 : Q 0 0 = p) :
    1 ≤ (Matrix.of fun i j : Fin m ↦ Q i.succ j.succ - Q i.succ 0 * star (Q j.succ 0) / p) := by
  have hQh := isHermitian_of_one_le hQ
  have hQ0 : ∀ j : Fin m, Q 0 j.succ = star (Q j.succ 0) := fun j ↦ (hQh.apply 0 j.succ).symm
  set v : Fin m → ℂ := fun i ↦ Q i.succ 0
  set S := Matrix.of fun i j : Fin m ↦ Q i.succ j.succ - Q i.succ 0 * star (Q j.succ 0) / p
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · refine IsHermitian.sub ?_ isHermitian_one
    ext i j
    simp only [S, conjTranspose_apply, of_apply, star_sub, star_div₀, star_mul, star_star]
    rw [hQh.apply i.succ j.succ]
    have : star (p : ℂ) = p := Complex.conj_ofReal p
    rw [this]
  · set c : ℂ := star v ⬝ᵥ x
    have hSx : S *ᵥ x = (Q.submatrix Fin.succ Fin.succ) *ᵥ x - (c / p) • v := by
      funext i
      simp only [S, c, v, mulVec, dotProduct, of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        submatrix_apply, sub_mul, Finset.sum_sub_distrib, Pi.star_apply, Finset.sum_div,
        Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hq := (Matrix.le_iff.1 hQ).dotProduct_mulVec_nonneg (Fin.cons (-(c / p)) x)
    rw [sub_mulVec, dotProduct_sub, one_mulVec, qf_cons, star_cons_dotProduct_self] at hq
    rw [sub_mulVec, dotProduct_sub, one_mulVec, hSx, dotProduct_sub, dotProduct_smul]
    have e1 : (fun j : Fin m ↦ Q 0 j.succ) = star v := by funext j; simp [hQ0, v]
    have e3 : star x ⬝ᵥ v = star c := (star_dotProduct_swap v x).symm
    have e2 : star x ⬝ᵥ (fun i ↦ Q i.succ 0 * -(c / p)) = star c * -(c / p) := by
      rw [← e3]
      simp only [dotProduct, Finset.sum_mul, v]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2, hQ00] at hq
    rw [e3, smul_eq_mul]
    have e4 : star (-(c / p)) = -(star c / p) := by
      rw [star_neg, star_div₀, show star (p : ℂ) = p from Complex.conj_ofReal p]
    rw [e4] at hq
    have key : -(star c / p) * (p * -(c / p) + c) + star c * -(c / p) +
        star x ⬝ᵥ (Q.submatrix Fin.succ Fin.succ *ᵥ x) -
        (-(star c / p) * -(c / p) + star x ⬝ᵥ x) + star c / p * (c / p) =
        star x ⬝ᵥ (Q.submatrix Fin.succ Fin.succ *ᵥ x) - c / p * star c - star x ⬝ᵥ x := by
      field_simp; ring
    rw [← key]
    refine add_nonneg hq ?_
    have : star c / p * (c / p) = ((‖c‖ ^ 2 / p ^ 2 : ℝ) : ℂ) := by
      rw [div_mul_div_comm, Complex.star_def, Complex.conj_mul']; push_cast; ring
    rw [this, Complex.zero_le_real]; positivity

lemma mul_diagonal_mul_conjTranspose_apply {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℂ) (d : k → ℝ) (i j : k) :
    (A * diagonal (fun i ↦ (d i : ℂ)) * Aᴴ) i j = ∑ q, A i q * d q * star (A j q) := by
  rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, conjTranspose_apply]

/-- **Lemma A**: pivoted LDL of `P ≥ 1`. The last conjunct is
the weak form of (A5) used by the induction. -/
theorem exists_pivoted_ldl : ∀ {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}, 1 ≤ P →
    ∃ (σ : Equiv.Perm (Fin m)) (L : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ),
      P.submatrix σ σ = L * diagonal (fun i ↦ (d i : ℂ)) * Lᴴ ∧
      (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i j, ‖L i j‖ ≤ 1) ∧
      Antitone d ∧ (∀ i, 1 ≤ d i) ∧ ∀ i, ∃ a, d i ≤ (P a a).re
  | 0, P, _ => ⟨1, 1, fun _ ↦ 1, by ext i; exact i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, P, hP => by
    obtain ⟨a, -, ha⟩ :=
      Finset.exists_max_image Finset.univ (fun a ↦ (P a a).re) Finset.univ_nonempty
    set s : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 a
    set Q := P.submatrix s s
    have hQ : 1 ≤ Q := one_le_submatrix_equiv hP s
    set p : ℝ := (P a a).re
    have hp1 : 1 ≤ p := one_le_re_diag hP a
    have hp : 0 < p := by linarith
    have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
    have hsp : star (p : ℂ) = p := Complex.conj_ofReal p
    have hQ00 : Q 0 0 = p := by
      simp only [Q, submatrix_apply, s, Equiv.swap_apply_left]
      exact diag_eq_re (isHermitian_of_one_le hP) a
    have hQ0 : ∀ j : Fin m, Q 0 j.succ = star (Q j.succ 0) :=
      fun j ↦ ((isHermitian_of_one_le hQ).apply 0 j.succ).symm
    have hQmax : ∀ i, (Q i i).re ≤ p := fun i ↦ ha (s i) (Finset.mem_univ _)
    set v : Fin m → ℂ := fun i ↦ Q i.succ 0
    set S := Matrix.of fun i j : Fin m ↦ Q i.succ j.succ - Q i.succ 0 * star (Q j.succ 0) / p
    have hS : 1 ≤ S := one_le_schur hQ hp hQ00
    obtain ⟨τ, L₀, d₀, hS₀, hL₁, hL₀, hLn, hanti, hd1, hdmax⟩ := exists_pivoted_ldl hS
    have hvv : ∀ b, v b * star (v b) / p = ((‖v b‖ ^ 2 / p : ℝ) : ℂ) := by
      intro b; rw [Complex.star_def, Complex.mul_conj']; push_cast; ring
    have hSdiag : ∀ b, (S b b).re = (Q b.succ b.succ).re - ‖v b‖ ^ 2 / p := by
      intro b
      have : S b b = Q b.succ b.succ - v b * star (v b) / p := rfl
      rw [this, hvv, Complex.sub_re, Complex.ofReal_re]
    have hd₀p : ∀ i, d₀ i ≤ p := by
      intro i
      obtain ⟨b, hb⟩ := hdmax i
      rw [hSdiag] at hb
      have := hQmax b.succ
      have : 0 ≤ ‖v b‖ ^ 2 / p := by positivity
      linarith
    have hvb : ∀ b, ‖v b‖ ≤ p := by
      intro b
      have h1 := one_le_re_diag hS b
      rw [hSdiag] at h1
      have h2 := hQmax b.succ
      have h3 : ‖v b‖ ^ 2 / p ≤ p := by linarith
      rw [div_le_iff₀ hp] at h3
      nlinarith [norm_nonneg (v b)]
    set ℓ : Fin m → ℂ := fun i ↦ v i / p
    have hℓ : ∀ i, ‖ℓ i‖ ≤ 1 := by
      intro i
      simp only [ℓ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      rw [div_le_one hp]; exact hvb i
    set σ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (a, τ)
    have hσ0 : σ 0 = s 0 := by simp [σ, s]
    have hσs : ∀ i : Fin m, σ i.succ = s (τ i).succ := fun i ↦ by simp [σ, s]
    set L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (ℓ (τ i')) (fun j' ↦ L₀ i' j') j) i
    set d : Fin (m + 1) → ℝ := Fin.cons p d₀
    refine ⟨σ, L, d, ?_, ?_, ?_, ?_, ?_, ?_, fun i ↦ ⟨a, ?_⟩⟩
    · ext i j
      rw [mul_diagonal_mul_conjTranspose_apply, Fin.sum_univ_succ, submatrix_apply]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [hσ0, L, d, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
          Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero, star_one, mul_one, one_mul]
        exact hQ00
      · simp only [hσ0, hσs, L, d, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
          Fin.cons_succ, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
        change Q 0 (τ j').succ = _
        rw [hQ0, star_div₀, hsp]; field_simp; rfl
      · simp only [hσ0, hσs, L, d, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
          Fin.cons_succ, star_zero, mul_zero, Finset.sum_const_zero, add_zero, star_one, mul_one]
        change Q (τ i').succ 0 = _
        simp only [ℓ, v]; field_simp
      · simp only [hσs, L, d, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
          Fin.cons_succ]
        change Q (τ i').succ (τ j').succ = _
        have h0 := congrFun (congrFun hS₀ i') j'
        rw [mul_diagonal_mul_conjTranspose_apply, submatrix_apply] at h0
        rw [← h0]
        simp only [S, ℓ, v, of_apply, star_div₀, hsp]
        field_simp; ring
    · intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp [L]
      · simp [L, hL₁]
    · intro i j hij
      refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i hij <;>
        refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
      · exact absurd hij (lt_irrefl _)
      · simp [L]
      · exact absurd hij (Fin.not_lt_zero _)
      · simp only [L, of_apply, Fin.cases_succ]
        exact hL₀ _ _ (Fin.succ_lt_succ_iff.1 hij)
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [L]
      · simp [L]
      · simp only [L, of_apply, Fin.cases_zero, Fin.cases_succ]; exact hℓ _
      · simp only [L, of_apply, Fin.cases_succ]; exact hLn _ _
    · intro i j hij
      refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i hij <;>
        refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
      · exact le_rfl
      · simp only [d, Fin.cons_zero, Fin.cons_succ]; exact hd₀p j'
      · exact absurd hij (by simp [Fin.le_def])
      · simp only [d, Fin.cons_succ]; exact hanti (Fin.succ_le_succ_iff.1 hij)
    · intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simpa [d] using hp1
      · simpa [d] using hd1 i'
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp [d, p]
      · simpa [d, p] using hd₀p i'

end PivotedLDL

/-! ## The net map and Proposition 5.2 -/

section Net

variable {m : ℕ}

/-- `η = 2 log(8/7)`. -/
def loewnerEta : ℝ := 2 * Real.log (8 / 7)

lemma loewnerEta_pos : 0 < loewnerEta := by
  unfold loewnerEta; have := Real.log_pos (by norm_num : (1 : ℝ) < 8 / 7); linarith

lemma loewnerEta_eq : loewnerEta = Real.log (64 / 49) := by
  rw [loewnerEta, show (64 / 49 : ℝ) = (8 / 7) ^ 2 by norm_num, Real.log_pow]; push_cast; ring

/-- A net label `(σ, k, a, b)`. -/
abbrev LoewnerIndex (m : ℕ) :=
  Equiv.Perm (Fin m) × (Fin m → ℕ) × (Fin m → Fin m → ℤ) × (Fin m → Fin m → ℤ)

/-- The graded mesh `h_ij = ε θ^{k_i}/θ^{k_j}`, `ε = 1/(5m)`, `θ = 8/7`. -/
def loewnerMesh (m : ℕ) (k : Fin m → ℕ) (i j : Fin m) : ℝ :=
  1 / (5 * m) * (8 / 7 : ℝ) ^ k i / (8 / 7 : ℝ) ^ k j

/-- The unit lower triangular matrix `L′` of a label. -/
def loewnerL (ι : LoewnerIndex m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ if j < i then
    (loewnerMesh m ι.2.1 i j : ℂ) * ((ι.2.2.1 i j : ℂ) + (ι.2.2.2 i j : ℂ) * Complex.I)
    else if i = j then 1 else 0

/-- `D′ = diag(θ^{2k})`. -/
def loewnerD (k : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal fun i ↦ ((((8 / 7 : ℝ) ^ k i) ^ 2 : ℝ) : ℂ)

/-- The net point `P′ = L′ D′ L′ᴴ` of a label. -/
def loewnerMat (ι : LoewnerIndex m) : Matrix (Fin m) (Fin m) ℂ :=
  loewnerL ι * loewnerD ι.2.1 * (loewnerL ι)ᴴ

/-- Proposition 5.2 for `P` and the label `ι` (`g = 1/10`):
`(1 − g)² P^σ ≤ P′ ≤ (1 + g)² θ² P^σ`. -/
def LoewnerApprox (P : Matrix (Fin m) (Fin m) ℂ) (ι : LoewnerIndex m) : Prop :=
  ((81 / 100 : ℝ) : ℂ) • P.submatrix ι.1 ι.1 ≤ loewnerMat ι ∧
    loewnerMat ι ≤ ((121 / 100 * (64 / 49) : ℝ) : ℂ) • P.submatrix ι.1 ι.1

/-- The integer bound `M_ij(k)` of (B3). -/
def loewnerM (m : ℕ) (k : Fin m → ℕ) (i j : Fin m) : ℤ :=
  ⌊6 / (5 * loewnerMesh m k i j) + 1 / 2⌋

open Classical in
/-- The admissible `k` (Lemma 5.1 (k2), (k3)). -/
def loewnerKSet (m : ℕ) (K : ℝ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ ↦ Finset.range (⌊K / loewnerEta⌋₊ + 2)).filter fun k ↦
    Antitone k ∧ (64 / 49 : ℝ) ^ (∑ i, k i) ≤ (64 / 49 : ℝ) ^ m * Real.exp K

/-- The admissible grid coordinates for `k` (zero on and above the diagonal). -/
def loewnerABox (k : Fin m → ℕ) : Finset (Fin m → Fin m → ℤ) :=
  Fintype.piFinset fun i ↦ Fintype.piFinset fun j ↦
    if j < i then Finset.Icc (-loewnerM m k i j) (loewnerM m k i j) else {0}

/-- The finite label set `𝓘`. -/
def loewnerIdx (m : ℕ) (K : ℝ) : Finset (LoewnerIndex m) :=
  Finset.univ ×ˢ (loewnerKSet m K).biUnion fun k ↦
    (loewnerABox k ×ˢ loewnerABox k).image fun ab ↦ (k, ab.1, ab.2)

section Order

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma smul_le_smul_real {A B : Matrix n n ℂ} (h : A ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) • A ≤ (r : ℂ) • B := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]; exact h.smul (Complex.zero_le_real.2 hr)

lemma smul_smul_real (A : Matrix n n ℂ) (r s : ℝ) :
    (r : ℂ) • (s : ℂ) • A = ((r * s : ℝ) : ℂ) • A := by
  rw [smul_smul]; push_cast; rfl

lemma submatrix_le_submatrix {A B : Matrix n n ℂ} (h : A ≤ B) (e : n ≃ n) :
    A.submatrix e e ≤ B.submatrix e e := by
  rw [Matrix.le_iff] at h ⊢
  have := h.submatrix e
  rwa [submatrix_sub] at this

lemma diagonal_le_diagonal {d d' : n → ℝ} (h : ∀ i, d i ≤ d' i) :
    diagonal (fun i ↦ (d i : ℂ)) ≤ diagonal (fun i ↦ (d' i : ℂ)) := by
  rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
  intro i; simp only [← Complex.ofReal_sub, Complex.zero_le_real]; linarith [h i]

lemma real_smul_diagonal (r : ℝ) (d : n → ℝ) :
    (r : ℂ) • diagonal (fun i ↦ (d i : ℂ)) = diagonal (fun i ↦ ((r * d i : ℝ) : ℂ)) := by
  ext i j; by_cases h : i = j <;> simp [h, diagonal_apply]

lemma conj_smul (M A : Matrix n n ℂ) (c : ℂ) : M * (c • A) * Mᴴ = c • (M * A * Mᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

end Order

/-- Lower unit triangular products: entries on and above the diagonal. -/
lemma unitLower_mul_one_add_apply {L F : Matrix (Fin m) (Fin m) ℂ} (hL1 : ∀ i, L i i = 1)
    (hL0 : ∀ i j, i < j → L i j = 0) (hF0 : ∀ i j, ¬ j < i → F i j = 0) {i j : Fin m}
    (hij : ¬ j < i) : (L * (1 + F)) i j = if i = j then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hL1, one_mul, Matrix.add_apply, hF0 i j hij, add_zero, Matrix.one_apply]
  · intro q _ hqi
    rcases lt_or_gt_of_ne hqi with hq | hq
    · have hqj : q ≠ j := fun h ↦ hij (h ▸ hq)
      have hjq : ¬ j < q := fun h ↦ hij (h.trans hq)
      rw [Matrix.add_apply, one_apply_ne hqj, hF0 q j hjq, add_zero, mul_zero]
    · rw [hL0 i q hq, zero_mul]
  · simp

lemma two_mul_sum_lt (m : ℕ) : 2 * ∑ i : Fin m, (i : ℕ) = m * (m - 1) := by
  rw [← Finset.sum_range (fun i ↦ i), mul_comm, Finset.sum_range_id_mul_two]

lemma sum_ite_lt (m : ℕ) (c : ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (if j < i then c else 0) = c * ∑ i : Fin m, ((i : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_gt_eq_Iio,
    Fin.card_Iio]

lemma det_eq_prod_of_ldl {σ : Equiv.Perm (Fin m)} {P L : Matrix (Fin m) (Fin m) ℂ} {d : Fin m → ℝ}
    (h : P.submatrix σ σ = L * diagonal (fun i ↦ (d i : ℂ)) * Lᴴ) (hL1 : ∀ i, L i i = 1)
    (hL0 : ∀ i j, i < j → L i j = 0) : P.det.re = ∏ i, d i := by
  have hdetL : L.det = 1 := by
    rw [det_of_isLowerTriangular L (fun i j hij ↦ hL0 i j hij)]; simp [hL1]
  have := congrArg det h
  rw [det_submatrix_equiv_self, det_mul, det_mul, det_conjTranspose, hdetL, det_diagonal] at this
  rw [this]; simp only [star_one, one_mul, mul_one]; rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Proposition 5.2 + Lemma 5.1**: every `P ∈ 𝒦_K` has a label in `𝓘` approximating it. -/
theorem exists_loewnerApprox {P : Matrix (Fin m) (Fin m) ℂ} (hP : 1 ≤ P) {K : ℝ}
    (hK : P.det.re ≤ Real.exp K) : ∃ ι ∈ loewnerIdx m K, LoewnerApprox P ι := by
  obtain ⟨σ, L, d, hPσ, hL1, hL0, hLn, hanti, hd1, -⟩ := exists_pivoted_ldl hP
  have hdet := det_eq_prod_of_ldl hPσ hL1 hL0
  set θ2 : ℝ := 64 / 49
  have hθ2 : (1 : ℝ) < θ2 := by norm_num [θ2]
  have hex : ∀ i, ∃ k : ℕ, d i ≤ θ2 ^ k :=
    fun i ↦ (pow_unbounded_of_one_lt (d i) hθ2).imp fun _ h ↦ h.le
  classical
  set k : Fin m → ℕ := fun i ↦ Nat.find (hex i)
  have hk1 : ∀ i, d i ≤ θ2 ^ k i := fun i ↦ Nat.find_spec (hex i)
  have hk2 : ∀ i, θ2 ^ k i ≤ θ2 * d i := by
    intro i
    rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
    · rw [h0, pow_zero]; nlinarith [hd1 i]
    · have hmin := Nat.find_min (hex i) (Nat.sub_lt hpos one_pos)
      push_neg at hmin
      have : θ2 ^ k i = θ2 * θ2 ^ (k i - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; exact mul_le_mul_of_nonneg_left hmin.le (by norm_num [θ2])
  have hkanti : Antitone k := fun i j hij ↦
    Nat.find_mono fun n hn ↦ (hanti hij).trans hn
  have hδsq : ∀ i, ((8 / 7 : ℝ) ^ k i) ^ 2 = θ2 ^ k i := by
    intro i; rw [← pow_mul, mul_comm, pow_mul]; norm_num [θ2]
  set ε : ℝ := 1 / (5 * m)
  have hε0 : 0 ≤ ε := by positivity
  have hε : (m : ℝ) * ε ≤ 1 / 5 := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · simp [h0]
    · have : (0 : ℝ) < m := by exact_mod_cast hpos
      simp only [ε]; field_simp; rfl
  have hh : ∀ i j, j < i → 0 < loewnerMesh m k i j ∧ loewnerMesh m k i j ≤ ε := by
    intro i j hji
    have hm : (0 : ℝ) < m := by have := i.2; exact_mod_cast (show 0 < m by omega)
    have hε' : 0 < ε := by positivity
    refine ⟨by unfold loewnerMesh; positivity, ?_⟩
    have hk : k i ≤ k j := hkanti hji.le
    have h1 : (8 / 7 : ℝ) ^ k i ≤ (8 / 7 : ℝ) ^ k j := pow_le_pow_right₀ (by norm_num) hk
    unfold loewnerMesh
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hε0 ((div_le_one (by positivity)).2 h1)
  obtain ⟨F, a, b, hF0, hFn, hFL, hab⟩ := exists_graded_rounding hL1 hL0 hLn hε0 hε hh
  set a' : Fin m → Fin m → ℤ := fun i j ↦ if j < i then a i j else 0
  set b' : Fin m → Fin m → ℤ := fun i j ↦ if j < i then b i j else 0
  set ι : LoewnerIndex m := (σ, k, a', b')
  have hL' : loewnerL ι = L * (1 + F) := by
    ext i j
    by_cases hji : j < i
    · simp only [loewnerL, ι, of_apply, if_pos hji, a', b']
      rw [hFL i j hji]
    · simp only [loewnerL, ι, of_apply, if_neg hji]
      rw [unitLower_mul_one_add_apply hL1 hL0 hF0 hji]
  refine ⟨ι, ?_, ?_⟩
  · -- membership
    simp only [loewnerIdx, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    refine ⟨k, ?_, (a', b'), ?_, rfl⟩
    · simp only [loewnerKSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have hprod : ∏ i, d i ≤ Real.exp K := hdet ▸ hK
      have hdi : ∀ i, d i ≤ Real.exp K := by
        intro i
        refine le_trans ?_ hprod
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact le_mul_of_one_le_right (by linarith [hd1 i])
          (Finset.one_le_prod₀ fun j _ ↦ hd1 j)
      refine ⟨fun i ↦ ?_, hkanti, ?_⟩
      · rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
        · rw [h0]; omega
        · have h1 : θ2 ^ (k i - 1) ≤ Real.exp K := by
            have : θ2 * θ2 ^ (k i - 1) ≤ θ2 * Real.exp K := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
              exact (hk2 i).trans (mul_le_mul_of_nonneg_left (hdi i) (by norm_num [θ2]))
            exact le_of_mul_le_mul_left this (by norm_num [θ2])
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow, Real.log_exp, ← loewnerEta_eq] at h2
          have h3 : ((k i - 1 : ℕ) : ℝ) ≤ K / loewnerEta := by
            rw [le_div_iff₀ loewnerEta_pos]; exact h2
          have := Nat.le_floor h3
          omega
      · rw [← Finset.prod_pow_eq_pow_sum]
        calc ∏ i, θ2 ^ k i ≤ ∏ i, (θ2 * d i) :=
              Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ hk2 i
          _ = θ2 ^ m * ∏ i, d i := by rw [Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
          _ ≤ θ2 ^ m * Real.exp K := mul_le_mul_of_nonneg_left hprod (by positivity)
    · simp only [Finset.mem_product, loewnerABox, Fintype.mem_piFinset]
      constructor <;> intro i j <;> by_cases hji : j < i
      · simp only [a', if_pos hji, Finset.mem_Icc]
        exact abs_le.1 (hab i j hji).1
      · simp [a', hji]
      · simp only [b', if_pos hji, Finset.mem_Icc]
        exact abs_le.1 (hab i j hji).2
      · simp [b', hji]
  · -- Proposition 5.2
    set δ : Fin m → ℝ := fun i ↦ (8 / 7 : ℝ) ^ k i
    have hFg : ∑ i, ∑ j, (‖F i j‖ * δ j / δ i) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      calc ∑ i, ∑ j, (‖F i j‖ * δ j / δ i) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m,
            (if j < i then ε ^ 2 / 2 else 0) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hji : j < i
            · rw [if_pos hji]
              have h1 := hFn i j hji
              have hδi : 0 < δ i := by positivity
              have hδj : 0 < δ j := by positivity
              have e : loewnerMesh m k i j = ε * δ i / δ j := rfl
              rw [e] at h1
              rw [div_pow, mul_pow, div_le_iff₀ (by positivity)]
              calc ‖F i j‖ ^ 2 * δ j ^ 2 ≤ (ε * δ i / δ j) ^ 2 / 2 * δ j ^ 2 :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = ε ^ 2 / 2 * δ i ^ 2 := by field_simp
            · rw [if_neg hji, hF0 i j hji, norm_zero, zero_mul, zero_div]; norm_num
        _ = ε ^ 2 / 2 * ∑ i : Fin m, ((i : ℕ) : ℝ) := sum_ite_lt m _
        _ ≤ (1 / 10) ^ 2 := by
            rcases Nat.eq_zero_or_pos m with h0 | hpos
            · have : ∑ i : Fin m, ((i : ℕ) : ℝ) = 0 := by subst h0; exact Fin.sum_univ_zero _
              rw [this]; norm_num
            · have hm : (0 : ℝ) < m := by exact_mod_cast hpos
              have h2 : (2 * ∑ i : Fin m, (i : ℕ) : ℝ) ≤ m ^ 2 := by
                have := two_mul_sum_lt m
                have h3 : 2 * ∑ i : Fin m, (i : ℕ) ≤ m ^ 2 := by
                  rw [this, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
                exact_mod_cast h3
              simp only [ε]
              rw [div_pow, one_pow, mul_pow]
              have : ∑ i : Fin m, ((i : ℕ) : ℝ) ≤ m ^ 2 / 2 := by push_cast at h2 ⊢; linarith
              calc 1 / (5 ^ 2 * (m : ℝ) ^ 2) / 2 * ∑ i : Fin m, ((i : ℕ) : ℝ)
                  ≤ 1 / (5 ^ 2 * (m : ℝ) ^ 2) / 2 * (m ^ 2 / 2) :=
                    mul_le_mul_of_nonneg_left this (by positivity)
                _ = (1 / 10) ^ 2 := by field_simp; norm_num
    obtain ⟨hC1, hC2⟩ := one_add_strictLower_conj_diag (fun i ↦ by positivity : ∀ i, 0 < δ i)
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num) hFg
    have hD : diagonal (fun i ↦ ((δ i ^ 2 : ℝ) : ℂ)) = loewnerD k := rfl
    rw [hD] at hC1 hC2
    have hmat : loewnerMat ι = L * ((1 + F) * loewnerD k * (1 + F)ᴴ) * Lᴴ := by
      simp only [loewnerMat, hL', conjTranspose_mul, Matrix.mul_assoc]; rfl
    set X := L * loewnerD k * Lᴴ
    have hX1 : P.submatrix σ σ ≤ X := by
      rw [hPσ]; refine conj_le_conj (diagonal_le_diagonal fun i ↦ ?_) L
      rw [hδsq]; exact hk1 i
    have hX2 : X ≤ ((64 / 49 : ℝ) : ℂ) • P.submatrix σ σ := by
      rw [hPσ, ← conj_smul, real_smul_diagonal]
      refine conj_le_conj (diagonal_le_diagonal fun i ↦ ?_) L
      rw [hδsq]; exact hk2 i
    have hP1 := conj_le_conj hC1 L
    have hP2 := conj_le_conj hC2 L
    rw [conj_smul, ← hmat] at hP1 hP2
    norm_num at hP1 hP2
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ hP1
      have := smul_le_smul_real hX1 (by norm_num : (0 : ℝ) ≤ 81 / 100)
      convert this using 2 <;> push_cast <;> ring
    · refine hP2.trans ?_
      have := smul_le_smul_real hX2 (by norm_num : (0 : ℝ) ≤ 121 / 100)
      rw [smul_smul_real] at this
      convert this using 2 <;> push_cast <;> ring

end Net

/-! ## The cover and the count -/

section Count

variable {m : ℕ}

/-- **The cover step**: two points with a common label are
within the factor `7744/3969 ≤ 2`. -/
theorem le_two_smul_of_loewnerApprox {P P' : Matrix (Fin m) (Fin m) ℂ} {ι : LoewnerIndex m}
    (h : LoewnerApprox P ι) (h' : LoewnerApprox P' ι) (hP' : 1 ≤ P') :
    P ≤ ((2 : ℝ) : ℂ) • P' := by
  set σ := ι.1
  have hB0 : 0 ≤ P'.submatrix σ σ := by
    refine le_trans ?_ (one_le_submatrix_equiv hP' σ)
    rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one
  have h1 : ((81 / 100 : ℝ) : ℂ) • P.submatrix σ σ ≤
      ((121 / 100 * (64 / 49) : ℝ) : ℂ) • P'.submatrix σ σ := h.1.trans h'.2
  have h2 := smul_le_smul_real h1 (by norm_num : (0 : ℝ) ≤ 100 / 81)
  rw [smul_smul_real, smul_smul_real, show (100 / 81 * (81 / 100) : ℝ) = 1 by norm_num,
    show (100 / 81 * (121 / 100 * (64 / 49)) : ℝ) = 7744 / 3969 by norm_num, Complex.ofReal_one,
    one_smul] at h2
  have h3 : P.submatrix σ σ ≤ ((2 : ℝ) : ℂ) • P'.submatrix σ σ :=
    h2.trans (real_smul_le_real_smul hB0 (by norm_num))
  have h4 := submatrix_le_submatrix h3 σ.symm
  simpa [submatrix_submatrix, submatrix_smul] using h4

lemma prod_ite_lt_const (c : ℝ) :
    ∏ i : Fin m, ∏ j : Fin m, (if j < i then c else 1) = c ^ (∑ i : Fin m, (i : ℕ)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter, Finset.filter_gt_eq_Iio, Finset.prod_const, Fin.card_Iio]

lemma prod_ite_lt_pow_le {θ : ℝ} (hθ : 1 ≤ θ) (k : Fin m → ℕ) :
    ∏ i : Fin m, ∏ j : Fin m, (if j < i then θ ^ k j else 1) ≤ θ ^ ((m - 1) * ∑ i, k i) := by
  rw [Finset.prod_comm, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
  · exact Finset.prod_nonneg fun i _ ↦ by split_ifs <;> positivity
  · rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi, Finset.prod_const, ← pow_mul, mul_comm]
    refine pow_le_pow_right₀ hθ (Nat.mul_le_mul_right _ ?_)
    rw [Fin.card_Ioi]; omega

lemma card_loewnerABox_le {k : Fin m → ℕ} (hk : Antitone k) :
    ((loewnerABox k).card : ℝ) ≤
      (14 * m : ℝ) ^ (∑ i : Fin m, (i : ℕ)) * (8 / 7 : ℝ) ^ ((m - 1) * ∑ i, k i) := by
  rw [loewnerABox, Fintype.card_piFinset, Nat.cast_prod]
  simp_rw [Fintype.card_piFinset, Nat.cast_prod]
  calc ∏ i : Fin m, ∏ j : Fin m,
        (((if j < i then Finset.Icc (-loewnerM m k i j) (loewnerM m k i j) else {0}).card : ℕ) : ℝ)
      ≤ ∏ i : Fin m, ∏ j : Fin m, (if j < i then (14 * m : ℝ) * (8 / 7 : ℝ) ^ k j else 1) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        by_cases hji : j < i
        · simp only [if_pos hji, Int.card_Icc]
          have hm : (0 : ℝ) < m := by have := i.2; exact_mod_cast (show 0 < m by omega)
          have hki : k i ≤ k j := hk hji.le
          set r : ℝ := (8 / 7 : ℝ) ^ k j / (8 / 7 : ℝ) ^ k i
          have hr1 : 1 ≤ r := (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) hki)
          have hr2 : r ≤ (8 / 7 : ℝ) ^ k j :=
            div_le_self (by positivity) (one_le_pow₀ (by norm_num))
          have hmesh : 6 / (5 * loewnerMesh m k i j) = 6 * m * r := by
            simp only [loewnerMesh, r]; field_simp
          have hM0 : 0 ≤ loewnerM m k i j := by
            unfold loewnerM; rw [hmesh]; exact Int.floor_nonneg.2 (by positivity)
          have hM : (loewnerM m k i j : ℝ) ≤ 6 * m * r + 1 / 2 := by
            unfold loewnerM; rw [hmesh]; exact Int.floor_le _
          have hnn : 0 ≤ loewnerM m k i j + 1 - -loewnerM m k i j := by omega
          rw [show (((loewnerM m k i j + 1 - -loewnerM m k i j).toNat : ℕ) : ℝ) =
              ((loewnerM m k i j + 1 - -loewnerM m k i j : ℤ) : ℝ) by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]]
          push_cast
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := i.2; omega)
          nlinarith
        · simp [hji]
    _ = (∏ i : Fin m, ∏ j : Fin m, (if j < i then (14 * m : ℝ) else 1)) *
        ∏ i : Fin m, ∏ j : Fin m, (if j < i then (8 / 7 : ℝ) ^ k j else 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
    _ ≤ _ := by
        rw [prod_ite_lt_const]
        exact mul_le_mul_of_nonneg_left (prod_ite_lt_pow_le (by norm_num) k) (by positivity)

lemma card_loewnerIdx_le (m : ℕ) (K : ℝ) :
    ((loewnerIdx m K).card : ℝ) ≤ m.factorial * ((⌊K / loewnerEta⌋₊ : ℝ) + 2) ^ m *
      (128 * m / 7 : ℝ) ^ (m * (m - 1)) * Real.exp ((m - 1 : ℕ) * K) := by
  set B : ℝ := (128 * m / 7 : ℝ) ^ (m * (m - 1)) * Real.exp ((m - 1 : ℕ) * K)
  have hbox : ∀ k ∈ loewnerKSet m K, ((loewnerABox k).card : ℝ) ^ 2 ≤ B := by
    intro k hk
    simp only [loewnerKSet, Finset.mem_filter] at hk
    obtain ⟨-, hanti, hsum⟩ := hk
    have h1 := card_loewnerABox_le hanti
    have h2 : ((loewnerABox k).card : ℝ) ^ 2 ≤
        ((14 * m : ℝ) ^ (∑ i : Fin m, (i : ℕ)) * (8 / 7 : ℝ) ^ ((m - 1) * ∑ i, k i)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have e : ((14 * m : ℝ) ^ (∑ i : Fin m, (i : ℕ)) * (8 / 7 : ℝ) ^ ((m - 1) * ∑ i, k i)) ^ 2 =
        (14 * m : ℝ) ^ (m * (m - 1)) * ((64 / 49 : ℝ) ^ (∑ i, k i)) ^ (m - 1) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (∑ i : Fin m, (i : ℕ)) 2, two_mul_sum_lt]
      congr 1
      rw [show (64 / 49 : ℝ) = (8 / 7) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      congr 1; ring
    refine (h2.trans e.le).trans ?_
    calc (14 * m : ℝ) ^ (m * (m - 1)) * ((64 / 49 : ℝ) ^ (∑ i, k i)) ^ (m - 1)
          ≤ (14 * m : ℝ) ^ (m * (m - 1)) * ((64 / 49 : ℝ) ^ m * Real.exp K) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _) (by positivity)
        _ = B := by
            simp only [B]
            rw [show (128 * m / 7 : ℝ) = 14 * m * (64 / 49) by ring,
              mul_pow ((64 / 49 : ℝ) ^ m), ← pow_mul, ← Real.exp_nat_mul,
              mul_pow (14 * m : ℝ) (64 / 49)]
            ring
  have hK : ((loewnerKSet m K).card : ℝ) ≤ ((⌊K / loewnerEta⌋₊ : ℝ) + 2) ^ m := by
    have := Finset.card_filter_le (Fintype.piFinset fun _ : Fin m ↦
      Finset.range (⌊K / loewnerEta⌋₊ + 2)) fun k ↦
        Antitone k ∧ (64 / 49 : ℝ) ^ (∑ i, k i) ≤ (64 / 49 : ℝ) ^ m * Real.exp K
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin] at this
    unfold loewnerKSet
    exact_mod_cast this
  have hB0 : 0 ≤ B := by positivity
  calc ((loewnerIdx m K).card : ℝ)
      = m.factorial * (((loewnerKSet m K).biUnion fun k ↦
          (loewnerABox k ×ˢ loewnerABox k).image fun ab ↦ (k, ab.1, ab.2)).card : ℝ) := by
        rw [loewnerIdx, Finset.card_product, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin]; push_cast; ring
    _ ≤ m.factorial * ∑ k ∈ loewnerKSet m K, ((loewnerABox k).card : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
        push_cast
        refine Finset.sum_le_sum fun k _ ↦ ?_
        refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
        rw [Finset.card_product]; push_cast; ring_nf; rfl
    _ ≤ m.factorial * ((loewnerKSet m K).card * B) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := Finset.sum_le_card_nsmul (loewnerKSet m K) _ B hbox
        rwa [nsmul_eq_mul] at this
    _ ≤ m.factorial * (((⌊K / loewnerEta⌋₊ : ℝ) + 2) ^ m * B) := by
        gcongr
    _ = _ := by simp only [B]; ring

/-- **Theorem 1.1**: a Löwner net for `𝒦_K` of size at most
`m! (⌊K/η⌋ + 2)^m (128m/7)^{m(m−1)} e^{(m−1)K}`. -/
theorem exists_loewnerNet (m : ℕ) {K : ℝ} (_hK : 0 ≤ K) :
    ∃ N : Finset (Matrix (Fin m) (Fin m) ℂ), LoewnerNet m K N ∧
      (N.card : ℝ) ≤ m.factorial * ((⌊K / loewnerEta⌋₊ : ℝ) + 2) ^ m *
        (128 * m / 7 : ℝ) ^ (m * (m - 1)) * Real.exp ((m - 1 : ℕ) * K) := by
  classical
  let Good : LoewnerIndex m → Prop := fun ι ↦
    ∃ P : Matrix (Fin m) (Fin m) ℂ, 1 ≤ P ∧ P.det.re ≤ Real.exp K ∧ LoewnerApprox P ι
  let rep : LoewnerIndex m → Matrix (Fin m) (Fin m) ℂ := fun ι ↦
    if h : Good ι then h.choose else 1
  have hrep : ∀ ι, Good ι → 1 ≤ rep ι ∧ (rep ι).det.re ≤ Real.exp K ∧ LoewnerApprox (rep ι) ι := by
    intro ι h; simp only [rep, dif_pos h]; exact h.choose_spec
  refine ⟨((loewnerIdx m K).filter Good).image rep, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.1 hP
    exact (hrep ι (Finset.mem_filter.1 hι).2).1
  · intro P hP
    obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.1 hP
    exact (hrep ι (Finset.mem_filter.1 hι).2).2.1
  · intro P hP hK
    obtain ⟨ι, hι, hA⟩ := exists_loewnerApprox hP hK
    have hG : Good ι := ⟨P, hP, hK, hA⟩
    obtain ⟨h1, -, h3⟩ := hrep ι hG
    refine ⟨rep ι, Finset.mem_image.2 ⟨ι, Finset.mem_filter.2 ⟨hι, hG⟩, rfl⟩, ?_, ?_⟩
    · have := le_two_smul_of_loewnerApprox h3 hA hP
      have h4 := smul_le_smul_real this (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [smul_smul_real] at h4
      norm_num at h4
      simpa using h4
    · simpa using le_two_smul_of_loewnerApprox hA h3 h1
  · exact (Nat.cast_le.2 (Finset.card_image_le.trans (Finset.card_filter_le _ _))).trans
      (card_loewnerIdx_le m K)

end Count

end New.RealPlace
