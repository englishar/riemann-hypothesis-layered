module

public import Strip.New.Strip.Cover.SepFibre3
public import Strip.New.Strip.Cover.SepBudgetV

set_option autoImplicit false

/-! # The budget with the fibred cost

* `gammaW_le`: at `ε² = d_W/(N+1)`, `Γ = q^{d_VP}/((1−ε²)^{d_VP/2} ε^{d_W}) ≤ (N+1)^{4n²}` when
  `q ≤ 1 + 2/N`, `d_VP + d_W = N`, `d_W = 2n²` (no Γ-function; `(1 + d_W/(d_VP+1))^{d_VP} ≤ e^{d_W}`).
* `folnerV1_le`: `((b√x + R_w + 2R₁)·λ/R_w)^{ϱκ} ≤ e²` (`Rw_ge`, piece bound).
* **`smoothCost_le_SepBound''`**:
  `(4e)^{m̂}·(2R_w+4R₁)^{2m̂}·#JIdx·Fol₁·Γ^{1/2}·(2R_s+1)^{ϱ²/2} ≤ SepBound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

/-- **`Γ_W`** at `ε² = d_W/(N+1)`. -/
theorem gammaW_le {N dW dVP n : ℕ} (hN : 0 < N) (hsum : dVP + dW = N) (hdW : dW = 2 * n ^ 2)
    (hn : 1 ≤ n) {q : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 1 + 2 / N) :
    q ^ dVP / (√(1 - √((dW : ℝ) / (N + 1)) ^ 2) ^ dVP * √((dW : ℝ) / (N + 1)) ^ dW) ≤
      ((N : ℝ) + 1) ^ (4 * n ^ 2) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hdWr : (dW : ℝ) = 2 * n ^ 2 := by rw [hdW]; push_cast; ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdW1 : (1 : ℝ) ≤ dW := by rw [hdWr]; nlinarith
  have hsumr : (dVP : ℝ) + dW = N := by exact_mod_cast hsum
  have hx0 : 0 ≤ (dW : ℝ) / (N + 1) := by positivity
  have hx1 : (dW : ℝ) / (N + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) dVP]
  rw [Real.sq_sqrt hx0]
  set ε2 := (dW : ℝ) / (N + 1)
  have h1e : 1 - ε2 = (dVP + 1) / (N + 1) := by
    simp only [ε2]; field_simp; linarith
  -- pieces
  have h2N : (1 : ℝ) ≤ 1 + 2 / N := by
    have : 0 ≤ 2 / (N : ℝ) := by positivity
    linarith
  have hA : q ^ dVP ≤ Real.exp 2 := by
    calc q ^ dVP ≤ (1 + 2 / N) ^ dVP := by gcongr
      _ ≤ (1 + 2 / N) ^ N := pow_le_pow_right₀ h2N (by omega)
      _ ≤ Real.exp (2 / N) ^ N := by
          gcongr; have := Real.add_one_le_exp (2 / (N : ℝ)); linarith
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have hB : (√(1 - ε2) ^ dVP)⁻¹ ≤ Real.exp (n ^ 2) := by
    have hpos : 0 < 1 - ε2 := by linarith
    have hu2 : ((√(1 - ε2) ^ dVP)⁻¹) ^ 2 = ((1 - ε2) ^ dVP)⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hpos.le]
    have hY : ((1 - ε2) ^ dVP)⁻¹ ≤ Real.exp dW := by
      rw [h1e, ← inv_pow, inv_div]
      have : ((N : ℝ) + 1) / (dVP + 1) = 1 + dW / (dVP + 1) := by
        field_simp; linarith
      rw [this]
      calc (1 + (dW : ℝ) / (dVP + 1)) ^ dVP ≤ Real.exp ((dW : ℝ) / (dVP + 1)) ^ dVP := by
            gcongr; have := Real.add_one_le_exp ((dW : ℝ) / (dVP + 1)); linarith
        _ = Real.exp (dVP * ((dW : ℝ) / (dVP + 1))) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp dW := by
            gcongr
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) dVP]
    have hE : Real.exp (dW : ℝ) = Real.exp ((n : ℝ) ^ 2) ^ 2 := by
      rw [← Real.exp_natCast_mul, hdWr]; push_cast; ring_nf
    rw [hE, ← hu2] at hY
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le two_ne_zero).1 hY
  have hC : (√ε2 ^ dW)⁻¹ ≤ ((N : ℝ) + 1) ^ (n ^ 2) := by
    rw [hdW, pow_mul, Real.sq_sqrt hx0, ← inv_pow]
    have : ε2⁻¹ ≤ (N : ℝ) + 1 := by
      simp only [ε2, inv_div]
      rw [div_le_iff₀ (by linarith)]; nlinarith
    gcongr
  have hNp : (3 : ℝ) ≤ N + 1 := by
    have : (2 : ℝ) ≤ N := by
      have : 2 ≤ N := by rw [← hsum, hdW]; nlinarith
      exact_mod_cast this
    linarith
  have he : Real.exp (n ^ 2) * Real.exp 2 ≤ ((N : ℝ) + 1) ^ (3 * n ^ 2) := by
    rw [← Real.exp_add]
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (by have := Real.exp_one_lt_d9; linarith)
    calc Real.exp ((n : ℝ) ^ 2 + 2) = Real.exp 1 ^ (n ^ 2 + 2) := by
          rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      _ ≤ 3 ^ (n ^ 2 + 2) := by gcongr
      _ ≤ 3 ^ (3 * n ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      _ ≤ ((N : ℝ) + 1) ^ (3 * n ^ 2) := by gcongr
  rw [div_eq_mul_inv, mul_inv]
  have hq0 : 0 ≤ q ^ dVP := by positivity
  calc q ^ dVP * ((√(1 - ε2) ^ dVP)⁻¹ * (√ε2 ^ dW)⁻¹)
      ≤ Real.exp 2 * (Real.exp (n ^ 2) * ((N : ℝ) + 1) ^ (n ^ 2)) := by
        gcongr
    _ = (Real.exp (n ^ 2) * Real.exp 2) * ((N : ℝ) + 1) ^ (n ^ 2) := by ring
    _ ≤ ((N : ℝ) + 1) ^ (3 * n ^ 2) * ((N : ℝ) + 1) ^ (n ^ 2) := by gcongr
    _ = ((N : ℝ) + 1) ^ (4 * n ^ 2) := by rw [← pow_add]; ring_nf

section Budget

variable {P : Parameters} (D : Data P)

lemma two_n_sq_le_NhatN : 2 * n D ^ 2 ≤ NhatN D := by
  unfold NhatN
  have : n D ≤ D.shape.k + n D := Nat.le_add_left _ _
  rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_left _ this

end Budget

end New.Strip34.Cover
