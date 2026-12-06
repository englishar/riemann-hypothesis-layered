module

public import Strip.New.Strip.Cover.TubeCA
public import Strip.New.Strip.Cover.SepFibreBudget
public import Strip.New.Strip.Cover.CellCount

set_option autoImplicit false

/-! # The budget variant for the tube cost

* `jBound_le_pow`: `jBound ϱ M ≤ (1 + M)^{2ϱ²}`.
* `tubeCACO_le`: with `Y₀ = √2 R_w`, `CA·CO_𝔅 = CAof(U0K(√2R_w))·jBound(W) ≤ ρ^{16 n²}`.
* **`tubeCost_le_SepBound`**: the frozen budget with `(2R_w+4R₁)^{2m̂}` multiplied by `CA·CO`,
  the piece volume `(R₁^{2n}T)^n`, and a free count factor `E ≤ ρ^{60n²}` (e.g. `mC + 1`),
  still `≤ SepBound`. Total use: `ρ^{(11+16+6)n²}·ρ^{60n²}·(N̂+1)^{2n²}·T^n`.
-/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover
open New.RealPlace Shape

lemma jBound_le_pow (ϱ : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    jBound ϱ M ≤ (1 + M) ^ (2 * ϱ ^ 2) := by
  unfold jBound
  have h1 : (1 : ℝ) ≤ (1 + M) ^ 2 := one_le_pow₀ (by linarith)
  calc ∏ b : Fin ϱ, ((1 + M) ^ 2) ^ Fintype.card {a : Fin ϱ // a < b}
      ≤ ∏ _b : Fin ϱ, ((1 + M) ^ 2) ^ ϱ := by
        gcongr with b
        exact (Fintype.card_subtype_le _).trans (by simp)
    _ = (1 + M) ^ (2 * ϱ ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]
        ring_nf

section Budget
variable {P : Parameters} (D : Data P)

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- `1 + √2·U₀ ≤ ρ⁴` and `1 + W ≤ ρ⁴` at `Y₀ = √2 R_w`. -/
lemma tubeU0_le {Rw : ℝ} (hRw0 : 0 ≤ Rw) (Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)) :
    1 + √2 * U0K D (√2 * Rw) ≤ ρ D ^ 4 ∧ 1 + wBound D (Rbox D) (√2 * Rw) ≤ ρ D ^ 4 := by
  set b := D.filling.b
  set r := ρ D
  have hb := b_ge_1000 D
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hρ : 1 ≤ r := one_le_ρ D
  have hb37 : b ^ 37 ≤ r := b_pow_le_ρ D
  have hN : (NhatN D : ℝ) ≤ b := by rw [← Nhat_eq]; linarith [Nhat_add_one_le_b D]
  have hN0 : (0 : ℝ) ≤ NhatN D := Nat.cast_nonneg _
  have hR1 : R1 D ≤ 2 * b ^ 2 * r ^ 2 := R1_le D
  have hbR : bR D ≤ b ^ 2 * r ^ 2 := bR_le D
  have hRh : Rhat D ≤ b * r ^ 2 := Rhat_le D
  have hR10 := R1_nonneg D
  have hbR0 := (bR_pos D).le
  have hRh0 := Rhat_nonneg D
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hρ
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  set B := b ^ 2 * r ^ 2 with hB
  have hB1 : 1 ≤ B := by nlinarith
  -- n ≤ b
  have hn : (n D : ℝ) ≤ b := by
    have h1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
    have := kappa_le_b D
    have h6 : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [Nhat_nonneg D])
    nlinarith
  have hRw : Rw ≤ 3 * b * B := by
    calc Rw ≤ (NhatN D : ℝ) * (bR D + R1 D) := Rw_le
      _ ≤ b * (B + 2 * B) := by gcongr; linarith
      _ = 3 * b * B := by ring
  have hRbox : Rbox D ≤ 3 * B := by
    unfold Rbox; nlinarith
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hκ1 : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
  have hκ : √(Fintype.card D.shape.κ : ℝ) ≤ r :=
    (sqrt_le_self_of_one_le hκ1).trans (card_kappa_le_rho (D := D))
  have hκ0 : 0 ≤ √(Fintype.card D.shape.κ : ℝ) := Real.sqrt_nonneg _
  have hinner : √2 * Rw + 2 * Rbox D ≤ 12 * b * B := by
    have : √2 * Rw ≤ 2 * (3 * b * B) := mul_le_mul hs2 hRw hRw0 (by norm_num)
    nlinarith
  have hinner0 : 0 ≤ √2 * Rw + 2 * Rbox D := by have := Rbox_nonneg (D := D); positivity
  have hW : wBound D (Rbox D) (√2 * Rw) ≤ 12 * b * B * r := by
    unfold wBound
    calc √(Fintype.card D.shape.κ : ℝ) * (√2 * Rw + 2 * Rbox D) ≤ r * (12 * b * B) :=
          mul_le_mul hκ hinner hinner0 (by linarith)
      _ = _ := by ring
  have hW0 : 0 ≤ wBound D (Rbox D) (√2 * Rw) := by unfold wBound; positivity
  have hU : U0K D (√2 * Rw) ≤ 15 * b * B * r := by
    unfold U0K aR
    have : bR D + Rhat D + bR D ≤ 3 * b * B * r := by
      have h1 : b * r ^ 2 ≤ B := by rw [hB]; nlinarith
      nlinarith
    linarith
  have hU0 : 0 ≤ U0K D (√2 * Rw) := by unfold U0K aR; positivity
  -- 1 + 2·15 b B r ≤ 31 b³ r³ ≤ b^37 r³ ≤ r⁴
  have hkey : 1 + 30 * b * B * r ≤ r ^ 4 := by
    have h31 : 31 * b ^ 3 ≤ b ^ 37 := by
      have : (31 : ℝ) ≤ b ^ 34 := le_trans (by linarith) (le_self_pow₀ hb1 (by norm_num))
      calc 31 * b ^ 3 ≤ b ^ 34 * b ^ 3 := by gcongr
        _ = _ := by ring
    have hbr : 1 ≤ b * B * r := by
      have : 1 ≤ b * B := by nlinarith
      nlinarith
    calc 1 + 30 * b * B * r ≤ 31 * (b * B * r) := by nlinarith
      _ = 31 * b ^ 3 * r ^ 3 := by rw [hB]; ring
      _ ≤ b ^ 37 * r ^ 3 := by gcongr
      _ ≤ r * r ^ 3 := by gcongr
      _ = r ^ 4 := by ring
  have hbBr : 0 ≤ b * B * r := by positivity
  refine ⟨?_, ?_⟩
  · have : √2 * U0K D (√2 * Rw) ≤ 2 * (15 * b * B * r) := mul_le_mul hs2 hU hU0 (by norm_num)
    linarith
  · linarith

/-- **`CA·CO_𝔅 ≤ ρ^{16 n²}`** at `U₀ = U0K(√2R_w)`, `W = wBound(R₁+n, √2R_w)`. -/
theorem tubeCACO_le {Rw : ℝ} (hRw0 : 0 ≤ Rw) (Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)) :
    CAof D (U0K D (√2 * Rw)) * jBound (n D) (wBound D (Rbox D) (√2 * Rw)) ≤
      ρ D ^ (16 * n D ^ 2) := by
  obtain ⟨hA, hW⟩ := tubeU0_le D hRw0 Rw_le
  have hU0 : 0 ≤ U0K D (√2 * Rw) := by
    unfold U0K aR wBound; have := Rbox_nonneg (D := D); have := (bR_pos D).le
    have := Rhat_nonneg D; positivity
  have hW0 : 0 ≤ wBound D (Rbox D) (√2 * Rw) := by
    unfold wBound; have := Rbox_nonneg (D := D); positivity
  have hρ := one_le_ρ D
  unfold CAof
  have h1 := jBound_le_pow (n D) (M := √2 * U0K D (√2 * Rw)) (by positivity)
  have h2 := jBound_le_pow (n D) hW0
  calc jBound (n D) (√2 * U0K D (√2 * Rw)) * jBound (n D) (wBound D (Rbox D) (√2 * Rw))
      ≤ (ρ D ^ 4) ^ (2 * n D ^ 2) * (ρ D ^ 4) ^ (2 * n D ^ 2) := by
        refine mul_le_mul (h1.trans (by gcongr)) (h2.trans (by gcongr))
          (by unfold jBound; positivity) (by positivity)
    _ = ρ D ^ (16 * n D ^ 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring

end Budget
end New.Strip34.Cover
