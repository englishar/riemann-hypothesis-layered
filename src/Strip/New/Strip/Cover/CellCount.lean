module

public import Strip.New.Strip.Cover.CellPieces

set_option autoImplicit false

/-! # The piece count

`#{pieces of box k} ≤ #net · #grid ≤ T^{2n}ρ^{20n²} · ρ^{10n²} ≤ T^{2n}ρ^{900n²}`:

* `card_gridRange_le`: `#grid = (2⌈8ϱ³κ⌉ + 3)^{2ϱ²} ≤ ρ^{10n²}` (`η = 1/(ϱκ)`, `κ ≤ b ≤ ρ`);
* `card_netP_le`: the net count `ϱ!(⌊K/η₀⌋+2)^ϱ(128ϱ/7)^{ϱ(ϱ−1)}e^{(ϱ−1)K}` with
  `e^K = Ξ^{ϱ+1}T`, `Ξ ≤ ρ⁸`, is `≤ T^{2n}ρ^{20n²}`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-! ### Size facts -/

lemma thousand_le_rho : (1000 : ℝ) ≤ ρ D := by
  have hk := kappa_le_b D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hM : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [Nhat_nonneg D])
  have h2 : (1 : ℝ) ≤ (n D : ℝ) ^ 2 := one_le_pow₀ hn1
  have := mul_le_mul h2 hM zero_le_one (by linarith)
  nlinarith [b_le_ρ D]

lemma n_le_rho : (n D : ℝ) ≤ ρ D := by
  have hk := kappa_le_b D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hM : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [Nhat_nonneg D])
  have h2 : (n D : ℝ) ≤ (n D : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul h2 hM zero_le_one (by positivity)
  nlinarith [b_le_ρ D]

lemma card_kappa_le_rho : (Fintype.card D.shape.κ : ℝ) ≤ ρ D := by
  have hk := kappa_le_b D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hN : (Fintype.card D.shape.κ : ℝ) ≤ Nhat D + 1 := by
    rw [Nhat]
    have : (Fintype.card D.shape.κ : ℝ) = D.shape.k := rfl
    rw [this]; nlinarith [(Nat.cast_nonneg D.shape.k : (0 : ℝ) ≤ D.shape.k)]
  have hM1 : (1 : ℝ) ≤ Nhat D + 1 := by linarith [Nhat_nonneg D]
  have hM : Nhat D + 1 ≤ (Nhat D + 1) ^ 6 := le_self_pow₀ hM1 (by norm_num)
  have h2 : (1 : ℝ) ≤ 1000 * (n D : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul h2 hM (by linarith) (by positivity)
  nlinarith [b_le_ρ D]

lemma card_kappa_pos : 0 < Fintype.card D.shape.κ := Fintype.card_pos_iff.2 ⟨D.shape.k₀⟩

lemma Xi_le_rho : Xi D ≤ ρ D ^ 8 := one_add_R1_add_sq_le D

lemma rho_pow_mono {a c : ℕ} (h : a ≤ c) : ρ D ^ a ≤ ρ D ^ c :=
  pow_le_pow_right₀ (one_le_ρ D) h

/-! ### The grid count -/

lemma card_gridRange_le (hϱ : 1 ≤ D.shape.ϱ) :
    ((gridRange D).card : ℝ) ≤ ρ D ^ (10 * n D ^ 2) := by
  have hκ := card_kappa_pos (D := D)
  have hϱr : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
  have hκr : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast hκ
  have hr := thousand_le_rho (D := D)
  set c : ℤ := ⌈2 * (D.shape.ϱ : ℝ) / deltaP D⌉ with hc
  have hratio : 2 * (D.shape.ϱ : ℝ) / deltaP D =
      8 * (D.shape.ϱ : ℝ) ^ 3 * Fintype.card D.shape.κ := by
    unfold deltaP etaP; field_simp; ring
  have hc0 : 0 ≤ c := Int.ceil_nonneg (by rw [hratio]; positivity)
  have hcle : (c : ℝ) ≤ 8 * (D.shape.ϱ : ℝ) ^ 3 * Fintype.card D.shape.κ + 1 := by
    rw [← hratio]; exact (Int.ceil_lt_add_one _).le
  have hcard : (gridRange D).card = ((2 * c + 3).toNat) ^ (D.shape.ϱ * (D.shape.ϱ * 2)) := by
    rw [gridRange, cubeRange, Pi.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Int.card_Icc]
    congr 2; ring
  rw [hcard, Nat.cast_pow]
  have hbase : (((2 * c + 3).toNat : ℕ) : ℝ) ≤ ρ D ^ 5 := by
    rw [show (((2 * c + 3).toNat : ℕ) : ℝ) = ((2 * c + 3 : ℤ) : ℝ) by
      have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ 2 * c + 3 by omega)
      exact_mod_cast h]
    push_cast
    have hϱρ : (D.shape.ϱ : ℝ) ≤ ρ D := (ϱ_le_n D).trans n_le_rho
    have hκρ := card_kappa_le_rho (D := D)
    have h3 : (D.shape.ϱ : ℝ) ^ 3 * Fintype.card D.shape.κ ≤ ρ D ^ 4 := by
      calc (D.shape.ϱ : ℝ) ^ 3 * Fintype.card D.shape.κ ≤ ρ D ^ 3 * ρ D :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hϱρ 3) hκρ (by positivity) (by positivity)
        _ = ρ D ^ 4 := by ring
    have h1 : (1 : ℝ) ≤ (D.shape.ϱ : ℝ) ^ 3 * Fintype.card D.shape.κ :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hϱr) hκr
    have h4 : 21 * ρ D ^ 4 ≤ ρ D ^ 5 := by
      have e : ρ D ^ 5 = ρ D * ρ D ^ 4 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  calc ((((2 * c + 3).toNat : ℕ) : ℝ)) ^ (D.shape.ϱ * (D.shape.ϱ * 2))
      ≤ (ρ D ^ 5) ^ (D.shape.ϱ * (D.shape.ϱ * 2)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
    _ = ρ D ^ (5 * (D.shape.ϱ * (D.shape.ϱ * 2))) := by rw [← pow_mul]
    _ ≤ ρ D ^ (10 * n D ^ 2) := rho_pow_mono (by
        have : n D = D.shape.ϱ + 1 := rfl
        rw [this]; nlinarith)

/-! ### The net count -/

lemma loewnerEta_ge : (1 / 4 : ℝ) ≤ loewnerEta := by
  unfold loewnerEta
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
  norm_num at this ⊢; linarith

lemma card_netP_le (b : SliceBase D γ) (hϱ : 1 ≤ D.shape.ϱ) :
    ((netP b).card : ℝ) ≤ T D γ ^ (2 * n D) * ρ D ^ (20 * n D ^ 2) := by
  have hr := thousand_le_rho (D := D)
  have hρ1 := one_le_ρ D
  have hT := b.one_le_T
  have hϱr : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
  have hϱρ : (D.shape.ϱ : ℝ) ≤ ρ D := (ϱ_le_n D).trans n_le_rho
  have hnE : n D = D.shape.ϱ + 1 := rfl
  set E := Xi D ^ (D.shape.ϱ + 1) * T D γ with hE
  have hE1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_Xi) hT
  have hEK := exp_Kln b
  have hK0 := Kln_nonneg b
  -- the four factors
  have f1 : (D.shape.ϱ.factorial : ℝ) ≤ ρ D ^ (n D ^ 2) := by
    have : (D.shape.ϱ.factorial : ℝ) ≤ (D.shape.ϱ : ℝ) ^ D.shape.ϱ := by
      exact_mod_cast Nat.factorial_le_pow D.shape.ϱ
    refine this.trans ((pow_le_pow_left₀ (by positivity) hϱρ _).trans (rho_pow_mono ?_))
    rw [hnE]; nlinarith
  have f2 : ((⌊Kln b / loewnerEta⌋₊ : ℝ) + 2) ≤ 6 * E := by
    have hη := loewnerEta_ge
    have h1 : (⌊Kln b / loewnerEta⌋₊ : ℝ) ≤ Kln b / loewnerEta :=
      Nat.floor_le (div_nonneg hK0 (by linarith))
    have h2 : Kln b / loewnerEta ≤ 4 * Kln b := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : Kln b ≤ E := by
      have : Kln b ≤ Real.exp (Kln b) := by linarith [Real.add_one_le_exp (Kln b)]
      rw [hEK] at this; exact this
    linarith
  have f3 : (128 * D.shape.ϱ / 7 : ℝ) ^ (D.shape.ϱ * (D.shape.ϱ - 1)) ≤ ρ D ^ (2 * n D ^ 2) := by
    have hb : (128 * D.shape.ϱ / 7 : ℝ) ≤ ρ D ^ 2 := by nlinarith
    refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
    rw [← pow_mul]; refine rho_pow_mono ?_
    rw [hnE]
    have : D.shape.ϱ * (D.shape.ϱ - 1) ≤ D.shape.ϱ * D.shape.ϱ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have f4 : Real.exp ((D.shape.ϱ - 1 : ℕ) * Kln b) ≤ E ^ D.shape.ϱ := by
    rw [Real.exp_natCast_mul, hEK]; exact pow_le_pow_right₀ hE1 (Nat.sub_le _ _)
  have hEle : E ≤ ρ D ^ (8 * n D) * T D γ := by
    have hX8 : Xi D ^ (D.shape.ϱ + 1) ≤ (ρ D ^ 8) ^ (D.shape.ϱ + 1) :=
      pow_le_pow_left₀ (by linarith [one_le_Xi (D := D)]) Xi_le_rho _
    have e : (ρ D ^ 8) ^ (D.shape.ϱ + 1) = ρ D ^ (8 * n D) := by rw [← pow_mul, hnE]
    show Xi D ^ (D.shape.ϱ + 1) * T D γ ≤ _
    exact mul_le_mul_of_nonneg_right (hX8.trans_eq e) (by linarith)
  have hE2 : (6 * E) ^ D.shape.ϱ * E ^ D.shape.ϱ ≤
      ρ D ^ (17 * n D ^ 2) * T D γ ^ (2 * n D) := by
    have h6 : (6 : ℝ) ^ D.shape.ϱ ≤ ρ D ^ (n D ^ 2) :=
      (pow_le_pow_left₀ (by norm_num) (by linarith) _).trans (rho_pow_mono (by rw [hnE]; nlinarith))
    have hEE : E ^ D.shape.ϱ * E ^ D.shape.ϱ ≤ ρ D ^ (16 * n D ^ 2) * T D γ ^ (2 * n D) := by
      rw [← pow_add, ← two_mul]
      calc E ^ (2 * D.shape.ϱ) ≤ (ρ D ^ (8 * n D) * T D γ) ^ (2 * D.shape.ϱ) :=
            pow_le_pow_left₀ (by linarith) hEle _
        _ = ρ D ^ (8 * n D * (2 * D.shape.ϱ)) * T D γ ^ (2 * D.shape.ϱ) := by
            rw [mul_pow, ← pow_mul]
        _ ≤ ρ D ^ (16 * n D ^ 2) * T D γ ^ (2 * n D) := by
            refine mul_le_mul (rho_pow_mono ?_) (pow_le_pow_right₀ hT (by omega))
              (by positivity) (by positivity)
            rw [hnE]; nlinarith
    calc (6 * E) ^ D.shape.ϱ * E ^ D.shape.ϱ = 6 ^ D.shape.ϱ * (E ^ D.shape.ϱ * E ^ D.shape.ϱ) := by
          rw [mul_pow]; ring
      _ ≤ ρ D ^ (n D ^ 2) * (ρ D ^ (16 * n D ^ 2) * T D γ ^ (2 * n D)) :=
          mul_le_mul h6 hEE (by positivity) (by positivity)
      _ = ρ D ^ (17 * n D ^ 2) * T D γ ^ (2 * n D) := by
          rw [show 17 * n D ^ 2 = n D ^ 2 + 16 * n D ^ 2 by ring, pow_add]; ring
  have hB := (netP_spec b).2
  have hf2 : ((⌊Kln b / loewnerEta⌋₊ : ℝ) + 2) ^ D.shape.ϱ ≤ (6 * E) ^ D.shape.ϱ :=
    pow_le_pow_left₀ (by positivity) f2 _
  calc ((netP b).card : ℝ)
      ≤ D.shape.ϱ.factorial * ((⌊Kln b / loewnerEta⌋₊ : ℝ) + 2) ^ D.shape.ϱ *
          (128 * D.shape.ϱ / 7 : ℝ) ^ (D.shape.ϱ * (D.shape.ϱ - 1)) *
          Real.exp ((D.shape.ϱ - 1 : ℕ) * Kln b) := hB
    _ ≤ ρ D ^ (n D ^ 2) * (6 * E) ^ D.shape.ϱ * ρ D ^ (2 * n D ^ 2) * E ^ D.shape.ϱ := by
        gcongr
    _ = ρ D ^ (n D ^ 2) * ρ D ^ (2 * n D ^ 2) * ((6 * E) ^ D.shape.ϱ * E ^ D.shape.ϱ) := by ring
    _ ≤ ρ D ^ (n D ^ 2) * ρ D ^ (2 * n D ^ 2) * (ρ D ^ (17 * n D ^ 2) * T D γ ^ (2 * n D)) :=
        mul_le_mul_of_nonneg_left hE2 (by positivity)
    _ = T D γ ^ (2 * n D) * ρ D ^ (20 * n D ^ 2) := by
        rw [show 20 * n D ^ 2 = n D ^ 2 + 2 * n D ^ 2 + 17 * n D ^ 2 by ring, pow_add, pow_add]
        ring

end New.Strip34.Cover
