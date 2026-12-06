module

public import Strip.New.Strip.Cover.ClassCells

set_option autoImplicit false

/-! # The class-count fit for the Λ-side Loewner refinement

* `NsigBound_le_two`: `N_σ ≤ (…)^{n²}·T^{2n}` (tightened from `T^{100n}`).
* **`boxBound_mul_NsigBound_mul_le`**: any extra piece count `X ≤ T^{98n}ρ^{956n²}` fits the frozen
  `NclassBound`: `boxBound·N_σ·X ≤ NclassBound` (no re-freeze).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory New.ShearHaar

namespace New.Strip34.Cover

variable {P : Parameters} (D : Data P)

/-- **Tightened** `N_σ ≤ (4·10¹¹ n⁶ (N̂+1)⁸ ρ⁴⁰)^{n²} · T^{2n}` (the true `T`-exponent is `2ϱ`). -/
lemma NsigBound_le_two (hϱ : 1 ≤ D.shape.ϱ) (γ : D.shape.G₁) (hT : 1 ≤ T D γ) :
    NsigBound D γ ≤
      (4 * (10 ^ 11 * (n D : ℝ) ^ 6 * (Nhat D + 1) ^ 8 * ρ D ^ 32) * ρ D ^ 8) ^ (n D ^ 2) *
        T D γ ^ (2 * n D) := by
  have hρ := one_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hM : (1 : ℝ) ≤ Nhat D + 1 := by linarith [Nhat_nonneg D]
  have key : ∀ p : ℕ, p * (p + 1) / 2 ≤ (p + 1) ^ 2 ∧ p * p ≤ (p + 1) ^ 2 ∧ p ≤ (p + 1) ^ 2 ∧
      2 * p ≤ 2 * (p + 1) := fun p =>
    ⟨(Nat.div_le_self _ _).trans (by nlinarith), by nlinarith, by nlinarith, by omega⟩
  obtain ⟨hE, hϱϱ, hϱn, h2ϱ⟩ := key D.shape.ϱ
  set B := 10 ^ 11 * (n D : ℝ) ^ 6 * (Nhat D + 1) ^ 8 * ρ D ^ 32
  have hB : 1 ≤ B := by
    have h1 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1 : (1 : ℝ) ≤ (n D : ℝ) ^ 6)
        (one_le_pow₀ hM : (1 : ℝ) ≤ (Nhat D + 1) ^ 8)) (one_le_pow₀ hρ : (1 : ℝ) ≤ ρ D ^ 32)
    have h11 : (1 : ℝ) ≤ 10 ^ 11 := by norm_num
    have e : B = 10 ^ 11 * ((n D : ℝ) ^ 6 * (Nhat D + 1) ^ 8 * ρ D ^ 32) := by simp only [B]; ring
    rw [e]; exact one_le_mul_of_one_le_of_one_le h11 h1
  have hC := C3hat_le D hϱ
  have hC0 := C3hat_nonneg D
  have hpi : Real.pi ^ (D.shape.ϱ * D.shape.ϱ) ≤ 4 ^ (n D ^ 2) :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le _).trans
      (pow_le_pow_right₀ (by norm_num) hϱϱ)
  have hD0 : 0 ≤ Dhat D γ ^ D.shape.ϱ := by
    have : 0 ≤ T D γ := by linarith
    unfold Dhat; positivity
  have hD : Dhat D γ ^ D.shape.ϱ ≤ B ^ (n D ^ 2) * ρ D ^ (8 * n D ^ 2) * T D γ ^ (2 * n D) := by
    have e : Dhat D γ ^ D.shape.ϱ = C3hat D ^ (D.shape.ϱ * D.shape.ϱ) * ρ D ^ (8 * D.shape.ϱ) *
        T D γ ^ (2 * D.shape.ϱ) := by unfold Dhat; rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [e]
    have a1 : C3hat D ^ (D.shape.ϱ * D.shape.ϱ) ≤ B ^ (n D ^ 2) :=
      (pow_le_pow_left₀ hC0 hC _).trans (pow_le_pow_right₀ hB hϱϱ)
    have a2 : ρ D ^ (8 * D.shape.ϱ) ≤ ρ D ^ (8 * n D ^ 2) := pow_le_pow_right₀ hρ (Nat.mul_le_mul_left 8 hϱn)
    have a3 : T D γ ^ (2 * D.shape.ϱ) ≤ T D γ ^ (2 * n D) := pow_le_pow_right₀ hT h2ϱ
    exact mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 (by positivity)
      (by positivity)
  calc NsigBound D γ
      ≤ 4 ^ (n D ^ 2) * (B ^ (n D ^ 2) * ρ D ^ (8 * n D ^ 2) * T D γ ^ (2 * n D)) :=
        mul_le_mul hpi hD hD0 (by positivity)
    _ = (4 * B * ρ D ^ 8) ^ (n D ^ 2) * T D γ ^ (2 * n D) := by
        rw [pow_mul (ρ D) 8, mul_pow (4 * B), mul_pow 4]; ring

/-- **The fit with Λ-side pieces (no re-freeze).** -/
theorem boxBound_mul_NsigBound_mul_le (hϱ : 1 ≤ D.shape.ϱ) (γ : D.shape.G₁) (hT : 1 ≤ T D γ)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ T D γ ^ (98 * n D) * ρ D ^ (956 * n D ^ 2)) :
    boxBound D * NsigBound D γ * X ≤ NclassBound D γ := by
  have hρ := one_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hN1 : (1 : ℝ) ≤ Nhat D := by
    rw [Nhat_eq]; exact_mod_cast NhatN_pos D
  set M := Nhat D + 1
  have hM : 2 ≤ M := by linarith
  set N : ℝ := (n D : ℝ)
  set r := ρ D
  have hA : (112 * N ^ 2 * M ^ 2 * r ^ 4) * (4 * (10 ^ 11 * N ^ 6 * M ^ 8 * r ^ 32) * r ^ 8) *
      r ^ 956 ≤ (1000 * N ^ 2 * M ^ 6) ^ 4 * r ^ 1000 := by
    have hM14 : (2 : ℝ) ^ 14 ≤ M ^ 14 := pow_le_pow_left₀ (by norm_num) hM 14
    have e1 : (112 * N ^ 2 * M ^ 2 * r ^ 4) * (4 * (10 ^ 11 * N ^ 6 * M ^ 8 * r ^ 32) * r ^ 8) *
        r ^ 956 = 44800000000000 * (N ^ 8 * M ^ 10 * r ^ 1000) := by ring
    have e2 : (1000 * N ^ 2 * M ^ 6) ^ 4 * r ^ 1000 =
        1000000000000 * (N ^ 8 * M ^ 10 * r ^ 1000) * M ^ 14 := by ring
    rw [e1, e2]
    have h0 : 0 ≤ N ^ 8 * M ^ 10 * r ^ 1000 := by positivity
    generalize N ^ 8 * M ^ 10 * r ^ 1000 = Y at h0 ⊢
    have h1 := mul_le_mul_of_nonneg_left hM14 (by positivity : (0 : ℝ) ≤ 1000000000000 * Y)
    norm_num at h1 ⊢
    linarith
  have hb0 : 0 ≤ boxBound D := by unfold boxBound; positivity
  have hN0 := NsigBound_nonneg D γ hT
  have hT0 : 0 ≤ T D γ := by linarith
  calc boxBound D * NsigBound D γ * X
      ≤ boxBound D * ((4 * (10 ^ 11 * N ^ 6 * M ^ 8 * r ^ 32) * r ^ 8) ^ (n D ^ 2) *
          T D γ ^ (2 * n D)) * (T D γ ^ (98 * n D) * r ^ (956 * n D ^ 2)) := by
        gcongr
        exact NsigBound_le_two D hϱ γ hT
    _ = (((112 * N ^ 2 * M ^ 2 * r ^ 4) * (4 * (10 ^ 11 * N ^ 6 * M ^ 8 * r ^ 32) * r ^ 8) *
          r ^ 956) ^ (n D ^ 2)) * T D γ ^ (100 * n D) := by
        rw [pow_mul r 956, show 100 * n D = 2 * n D + 98 * n D by ring, pow_add]
        unfold boxBound
        simp only [mul_pow]
        ring
    _ ≤ ((1000 * N ^ 2 * M ^ 6) ^ 4 * r ^ 1000) ^ (n D ^ 2) * T D γ ^ (100 * n D) := by
        gcongr
    _ = NclassBound D γ := by
        unfold NclassBound
        rw [mul_pow ((1000 * N ^ 2 * M ^ 6) ^ 4), ← pow_mul, ← pow_mul]; ring

end New.Strip34.Cover
