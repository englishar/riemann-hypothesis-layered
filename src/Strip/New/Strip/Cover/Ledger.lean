module

public import Strip.New.Strip.Cover.Interface

set_option autoImplicit false

/-! # The cover: the `n³` ledger

The frozen numeric bounds of `Cover/Interface.lean` fit the `n³` open-cell constant
`pairingBoundSq₃` at `strip34`:

* `ledger_fits`: `ledgerLHS D v γ ≤ pairingBoundSq₃ γ deg ρ |I|` for `0 < 𝗀` and `1 ≤ T(γ)`;
* `ledgerLHS_eq`: the left-hand side as the product `NB² N♯² Sep² Lift 𝔇⋆ TubeMass` that the
  assembly meets;
* (`m̂ ≤ k²` is `Strip34.mhat_le_k_sq` on `spike/strip34-geom`.)

Pure real arithmetic. The `k`-linear factor `|I|² / (deg · c_G · (𝗀/2)^{k−1})` is the same on both
sides (`TubeMassBound` carries `|I| / (c_G (𝗀/2)^{k−1})`, `𝔇⋆` carries `|I| / deg`). The rest is at
most `T^{20400 n} · b^{≈ 3.8·10⁶ n³}`, against `T^{10¹⁵ n} · ρ^{10¹⁵ n²} = T^{10¹⁵ n} b^{3.7·10¹⁶ n³}`.
The magnitudes used: `1000 ≤ b`, `1000 n² (N̂+1)⁶ ≤ b` and `n + 1 ≤ b` (`Data.le_of_hasLogBound`),
and, at `strip34`, `r ≤ 3000 n³ log b`, so that `e^{r/(3000n²)} ≤ b^n`. -/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover

open New.RealPlace

variable {P : Parameters} (D : Data P)

/-! ### Magnitudes -/

lemma one_le_n : 1 ≤ n D := D.shape.ϱ.succ_pos

lemma n_le_m : (n D : ℝ) ≤ D.m := by
  have h := D.m_eq_two_mul_varrho_add_two
  have hn : n D = D.ϱ + 1 := rfl
  rw [hn, h]
  push_cast
  linarith [(Nat.cast_nonneg D.ϱ : (0 : ℝ) ≤ D.ϱ)]

lemma Nhat_nonneg : 0 ≤ Nhat D := by
  unfold Nhat
  positivity

/-- The `κ`-polynomial of `NclassBound` is at most `b`. -/
lemma kappa_le_b : 1000 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 6 ≤ D.filling.b := by
  have h : 1000 * (D.m : ℝ) ^ 2 * (2 * D.m * (D.r + D.m) + 1) ^ 6 ≤ D.b := D.le_of_hasLogBound
  have hnm := n_le_m D
  have hk : (D.shape.k : ℝ) ≤ D.r := by exact_mod_cast D.card_X₀.trans_le D.k_le_r
  have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ D.shape.k := Nat.cast_nonneg _
  refine le_trans ?_ h
  unfold Nhat
  gcongr

/-- `N̂ + 1 ≤ b`. -/
lemma Nhat_add_one_le_b : Nhat D + 1 ≤ D.filling.b := by
  have h0 := Nhat_nonneg D
  have hn : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have h1 : (1 : ℝ) ≤ Nhat D + 1 := by linarith
  calc Nhat D + 1 ≤ (Nhat D + 1) ^ 6 := le_self_pow₀ h1 (by norm_num)
    _ ≤ 1000 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 6 := by
      have : (1 : ℝ) ≤ 1000 * (n D : ℝ) ^ 2 := by nlinarith
      nlinarith [pow_nonneg (h0.trans (by linarith : Nhat D ≤ Nhat D + 1)) 6]
    _ ≤ D.filling.b := kappa_le_b D

/-- `n + 1 ≤ b`. -/
lemma n_add_one_le_b : (n D : ℝ) + 1 ≤ D.filling.b := by
  have h : (D.m : ℝ) + 1 ≤ D.b := D.le_of_hasLogBound
  have hb : D.filling.b = D.b := rfl
  rw [hb]
  linarith [n_le_m D]

/-- At `strip34`: `e^{r/(3000 n²)} ≤ b^n` (from `r ≤ 3 e⁵⁰ x^{3/4}`, `m ≥ x^{1/4}`, `m = 2n` and
`log b ≥ e⁵⁰`). -/
lemma exp_le_b_pow (hD : D.profile = .strip34) :
    Real.exp (D.shape.r / (3000 * D.shape.n ^ 2)) ≤ D.filling.b ^ n D := by
  have : Fact (D.profile = .strip34) := ⟨hD⟩
  have h : (D.r : ℝ) ≤ 375 * (D.m : ℝ) ^ 3 * D.logB := D.le_of_hasLogBound
  have hr : (D.shape.r : ℝ) = D.r := by exact_mod_cast D.card_rowIndex
  have hm : (D.m : ℝ) = 2 * n D := by
    have h' := D.m_eq_two_mul_varrho_add_two
    have hn : n D = D.ϱ + 1 := rfl
    rw [h', hn]
    push_cast
    ring
  have hn : (0 : ℝ) < n D := by exact_mod_cast one_le_n D
  have hb : D.filling.b = Real.exp D.logB := rfl
  rw [hb, ← Real.exp_natCast_mul, Real.exp_le_exp, div_le_iff₀ (by positivity), hr]
  rw [hm] at h
  have hshape : (D.shape.n : ℝ) = n D := rfl
  rw [hshape]
  nlinarith

/-- `NB ≤ b^{1000 n² + 1}`. -/
lemma NB_le : NB D ≤ D.filling.b ^ (1000 * n D ^ 2 + 1) := by
  have hb : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  have hnb := n_add_one_le_b D
  have hn0 : (0 : ℝ) ≤ (n D : ℝ) + 1 := by positivity
  unfold NB
  generalize 1000 * n D ^ 2 = E
  have h1 : ((n D : ℝ) + 1) ^ E ≤ D.filling.b ^ E := pow_le_pow_left₀ hn0 hnb _
  have h2 : (1 : ℝ) ≤ D.filling.b ^ E := one_le_pow₀ (by linarith)
  rw [pow_succ]
  nlinarith

/-- `1 + 3b⁵ ≤ b⁶`. -/
lemma one_add_Bkernel_le : 1 + Bkernel D ≤ D.filling.b ^ 6 := by
  have hb : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  have h5 : (1 : ℝ) ≤ D.filling.b ^ 5 := one_le_pow₀ (by linarith)
  unfold Bkernel
  have : D.filling.b ^ 6 = D.filling.b * D.filling.b ^ 5 := by ring
  rw [this]
  nlinarith

/-- `(1 + e^{r/(3000n²)})² ≤ b^{2(n+1)}` at `strip34`. -/
lemma one_add_exp_sq_le (hD : D.profile = .strip34) :
    (1 + Real.exp (D.shape.r / (3000 * D.shape.n ^ 2))) ^ 2 ≤ (D.filling.b ^ (n D + 1)) ^ 2 := by
  have hb : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  have he := exp_le_b_pow D hD
  have h1 : (1 : ℝ) ≤ D.filling.b ^ n D := one_le_pow₀ (by linarith)
  have h2 : D.filling.b ^ (n D + 1) = D.filling.b ^ n D * D.filling.b := pow_succ _ _
  have h3 : 1 + Real.exp (D.shape.r / (3000 * D.shape.n ^ 2)) ≤ D.filling.b ^ (n D + 1) := by
    rw [h2]; nlinarith
  exact pow_le_pow_left₀ (by positivity) h3 2

/-- Five factors at once. -/
private lemma mul_le_mul₅ {a₁ a₂ a₃ a₄ a₅ c₁ c₂ c₃ c₄ c₅ : ℝ} (h₁ : a₁ ≤ c₁) (h₂ : a₂ ≤ c₂)
    (h₃ : a₃ ≤ c₃) (h₄ : a₄ ≤ c₄) (h₅ : a₅ ≤ c₅) (p₁ : 0 ≤ a₁) (p₂ : 0 ≤ a₂) (p₃ : 0 ≤ a₃)
    (p₄ : 0 ≤ a₄) (p₅ : 0 ≤ a₅) : a₁ * a₂ * a₃ * a₄ * a₅ ≤ c₁ * c₂ * c₃ * c₄ * c₅ := by
  have q₁ := p₁.trans h₁
  have q₂ := p₂.trans h₂
  have q₃ := p₃.trans h₃
  have q₄ := p₄.trans h₄
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ p₂ q₁) h₃ p₃ (mul_nonneg q₁ q₂)) h₄ p₄
    (mul_nonneg (mul_nonneg q₁ q₂) q₃)) h₅ p₅ (mul_nonneg (mul_nonneg (mul_nonneg q₁ q₂) q₃) q₄)

/-! ### The ledger -/

lemma openCellFactor_nonneg (v : NumberField.InfinitePlace D.E) {γ : D.shape.G₁}
    (hγ : 0 < gramDiscReal (realFrameGram γ)) : 0 ≤ openCellFactor D v γ :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg D.shape.openCellConst_pos.le
    (pow_nonneg (by linarith) _))

lemma massConst_nonneg (v : NumberField.InfinitePlace D.E) : 0 ≤ massConst D v :=
  mul_nonneg (div_nonneg (by positivity) (D.filling.besselSystem v).deg_pos.le) (Nat.cast_nonneg _)

lemma LiftBound_nonneg {γ : D.shape.G₁} (hT : 1 ≤ T D γ) {B : ℝ} (hB : 0 ≤ 1 + B) :
    0 ≤ LiftBound D γ B := by
  have hb : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  have hρ : (0 : ℝ) ≤ ρ D := pow_nonneg (by linarith) _
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ _))
    (pow_nonneg hB _)) (pow_nonneg (by linarith) _)

lemma TubeMassBound_nonneg (v : NumberField.InfinitePlace D.E) {γ : D.shape.G₁}
    (hγ : 0 < gramDiscReal (realFrameGram γ)) (hT : 1 ≤ T D γ) : 0 ≤ TubeMassBound D v γ := by
  have hb : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  have hρ : (0 : ℝ) ≤ ρ D := pow_nonneg (by linarith) _
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ _))
    (openCellFactor_nonneg D v hγ)

lemma one_add_Bkernel_nonneg : 0 ≤ 1 + Bkernel D := by
  have hb : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  unfold Bkernel
  have : (0 : ℝ) ≤ D.filling.b ^ 5 := pow_nonneg (by linarith) _
  linarith

/-- **The ledger as a product**: `ledgerLHS = NB² · N♯² · Sep² · Lift(3b⁵) · 𝔇⋆ · TubeMass`. -/
theorem ledgerLHS_eq (v : NumberField.InfinitePlace D.E) {γ : D.shape.G₁}
    (hγ : 0 < gramDiscReal (realFrameGram γ)) (hT : 1 ≤ T D γ) :
    ledgerLHS D v γ = NB D ^ 2 * NclassBound D γ ^ 2 * SepBound D γ ^ 2 *
      LiftBound D γ (Bkernel D) * massConst D v * TubeMassBound D v γ := by
  unfold ledgerLHS
  rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (LiftBound_nonneg D hT (one_add_Bkernel_nonneg D)),
    Real.sq_sqrt (massConst_nonneg D v), Real.sq_sqrt (TubeMassBound_nonneg D v hγ hT)]

/-- **The frozen bounds fit the `n³` constant.** At `strip34`, for `0 < 𝗀` and `1 ≤ T(γ)`,
`ledgerLHS D v γ ≤ pairingBoundSq₃ γ deg ρ |I|`. -/
theorem ledger_fits (hD : D.profile = .strip34) (v : NumberField.InfinitePlace D.E)
    {γ : D.shape.G₁} (hγ : 0 < gramDiscReal (realFrameGram γ)) (hT : 1 ≤ T D γ) :
    ledgerLHS D v γ ≤ pairingBoundSq₃ γ (D.filling.besselSystem v).deg D.filling.frameBoxRadius
      (Fintype.card (D.filling.besselSystem v).Index) := by
  have hb : (1000 : ℝ) ≤ D.filling.b := D.filling.thousand_le_b
  have hb1 : (1 : ℝ) ≤ D.filling.b := by linarith
  have hb0 : (0 : ℝ) ≤ D.filling.b := by linarith
  have hT0 : (0 : ℝ) ≤ T D γ := by linarith
  have hdeg : 0 < (D.filling.besselSystem v).deg := (D.filling.besselSystem v).deg_pos
  have hρ : ρ D = D.filling.b ^ (37 * n D) := rfl
  have hN0 := Nhat_nonneg D
  have hn1 := one_le_n D
  -- the `k`-linear factor, common to both sides
  set A : ℝ := (Fintype.card (D.filling.besselSystem v).Index : ℝ) /
    (D.filling.besselSystem v).deg * openCellFactor D v γ with hA
  have hA0 : 0 ≤ A := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hdeg.le)
    (openCellFactor_nonneg D v hγ)
  have hRHS : pairingBoundSq₃ γ (D.filling.besselSystem v).deg D.filling.frameBoxRadius
      (Fintype.card (D.filling.besselSystem v).Index) =
      T D γ ^ (10 ^ 15 * n D) * ρ D ^ (10 ^ 15 * n D ^ 2) * A := by
    rw [hA]
    unfold pairingBoundSq₃ openCellFactor T
    ring
  set κ : ℝ := 1000 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 6 with hκ
  set e : ℝ := Real.exp (D.shape.r / (3000 * D.shape.n ^ 2)) with he
  have hLHS : ledgerLHS D v γ =
      (NB D ^ 2 * κ ^ (8 * n D ^ 2) * (Nhat D + 1) ^ (16 * n D ^ 2) *
        (1 + Bkernel D) ^ (4 * n D ^ 2) * (1 + e) ^ 2) *
        D.filling.b ^ (10000000 * n D ^ 3) * ρ D ^ (103200 * n D ^ 2) *
        T D γ ^ (20400 * n D) * A := by
    rw [ledgerLHS_eq D v hγ hT, hA]
    unfold NclassBound SepBound LiftBound massConst TubeMassBound
    ring
  -- the `b`-powers
  have hbr : NB D ^ 2 * κ ^ (8 * n D ^ 2) * (Nhat D + 1) ^ (16 * n D ^ 2) *
      (1 + Bkernel D) ^ (4 * n D ^ 2) * (1 + e) ^ 2 ≤
      (D.filling.b ^ (1000 * n D ^ 2 + 1)) ^ 2 * D.filling.b ^ (8 * n D ^ 2) *
        D.filling.b ^ (16 * n D ^ 2) * (D.filling.b ^ 6) ^ (4 * n D ^ 2) *
        (D.filling.b ^ (n D + 1)) ^ 2 := by
    have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
    have hN1 : 0 ≤ Nhat D + 1 := by linarith
    have hNB0 : 0 ≤ NB D := by unfold NB; positivity
    refine mul_le_mul₅ (pow_le_pow_left₀ hNB0 (NB_le D) 2)
      (pow_le_pow_left₀ hκ0 (kappa_le_b D) _) (pow_le_pow_left₀ hN1 (Nhat_add_one_le_b D) _)
      (pow_le_pow_left₀ (one_add_Bkernel_nonneg D) (one_add_Bkernel_le D) _)
      (one_add_exp_sq_le D hD) (by positivity) (pow_nonneg hκ0 _) (pow_nonneg hN1 _)
      (pow_nonneg (one_add_Bkernel_nonneg D) _) (by positivity)
  have hexp : (D.filling.b ^ (1000 * n D ^ 2 + 1)) ^ 2 * D.filling.b ^ (8 * n D ^ 2) *
        D.filling.b ^ (16 * n D ^ 2) * (D.filling.b ^ 6) ^ (4 * n D ^ 2) *
        (D.filling.b ^ (n D + 1)) ^ 2 * D.filling.b ^ (10000000 * n D ^ 3) *
        ρ D ^ (103200 * n D ^ 2) ≤ ρ D ^ (10 ^ 15 * n D ^ 2) := by
    rw [hρ]
    simp only [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ hb1 ?_
    have h2 : n D ^ 2 ≤ n D ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    have h1 : n D ≤ n D ^ 3 := by
      calc n D = n D ^ 1 := (pow_one _).symm
        _ ≤ n D ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    have h0 : 1 ≤ n D ^ 3 := Nat.one_le_pow _ _ hn1
    have e1 : 37 * n D * (103200 * n D ^ 2) = 3818400 * n D ^ 3 := by ring
    have e2 : 37 * n D * (10 ^ 15 * n D ^ 2) = 37 * 10 ^ 15 * n D ^ 3 := by ring
    rw [e1, e2]
    generalize n D ^ 3 = c at *
    generalize n D ^ 2 = q at *
    generalize n D = t at *
    omega
  have hTT : T D γ ^ (20400 * n D) ≤ T D γ ^ (10 ^ 15 * n D) :=
    pow_le_pow_right₀ hT (Nat.mul_le_mul_right _ (by norm_num))
  rw [hLHS, hRHS]
  have hbpos : 0 ≤ D.filling.b ^ (10000000 * n D ^ 3) := pow_nonneg hb0 _
  have hρpos : 0 ≤ ρ D ^ (103200 * n D ^ 2) := pow_nonneg (by rw [hρ]; positivity) _
  have hstep : (NB D ^ 2 * κ ^ (8 * n D ^ 2) * (Nhat D + 1) ^ (16 * n D ^ 2) *
        (1 + Bkernel D) ^ (4 * n D ^ 2) * (1 + e) ^ 2) *
        D.filling.b ^ (10000000 * n D ^ 3) * ρ D ^ (103200 * n D ^ 2) ≤
      ρ D ^ (10 ^ 15 * n D ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbr hbpos) hρpos) hexp
  have hρ0 : 0 ≤ ρ D ^ (10 ^ 15 * n D ^ 2) := pow_nonneg (by rw [hρ]; positivity) _
  calc _ ≤ ρ D ^ (10 ^ 15 * n D ^ 2) * T D γ ^ (10 ^ 15 * n D) * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul hstep hTT (pow_nonneg hT0 _) hρ0) hA0
    _ = _ := by ring

end New.Strip34.Cover
