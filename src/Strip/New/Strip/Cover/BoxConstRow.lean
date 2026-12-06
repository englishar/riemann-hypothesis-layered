module

public import Strip.New.Strip.Cover.BoxConst

set_option autoImplicit false

/-! # The telescoped box constant

`|det Z|^{−2N} ∏_{i<j}(a_j/a_i)² ≤ A^{2N(N−1)} |det Z|^{−(4N−2)}` when every `a_k ≤ A`: no ordering
bound is needed. Hence `𝔳 ≤ T^{2n} ρ^{6n²}` from `a_k ≤ ρ³`.
-/

@[expose] public section

noncomputable section

open Matrix Fintype Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

/-- The pair product in double-product form. -/
def pairsF {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  ∏ j, ∏ i, if i < j then (a j / a i) ^ 2 else 1

lemma pairsF_castSucc {N : ℕ} (a : Fin (N + 1) → ℝ) :
    pairsF a = pairsF (fun k ↦ a (Fin.castSucc k)) *
      ∏ i : Fin N, (a (Fin.last N) / a (Fin.castSucc i)) ^ 2 := by
  unfold pairsF
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff]
    rw [if_neg (not_lt.2 (Fin.castSucc_lt_last j).le), mul_one]
  · rw [Fin.prod_univ_castSucc]
    simp [Fin.castSucc_lt_last]

/-- **The telescoped bound.** -/
theorem pairsF_mul_inv_le : ∀ (N : ℕ) (a : Fin N → ℝ) (_ : ∀ k, 0 < a k) {A : ℝ} (_ : 1 ≤ A)
    (_ : ∀ k, a k ≤ A),
    pairsF a * ((∏ k, a k) ^ (2 * N))⁻¹ ≤ A ^ (2 * N * (N - 1)) * ((∏ k, a k) ^ (4 * N - 2))⁻¹
  | 0, a, _, A, _, _ => by simp [pairsF, Finset.univ_eq_empty]
  | N + 1, a, ha, A, hA, haA => by
    set a' : Fin N → ℝ := fun k ↦ a (Fin.castSucc k)
    set x := a (Fin.last N)
    have hx : 0 < x := ha _
    have hxA : x ≤ A := haA _
    have ih := pairsF_mul_inv_le N a' (fun k ↦ ha _) hA (fun k ↦ haA _)
    set D' := ∏ k, a' k
    have hD' : 0 < D' := Finset.prod_pos fun k _ ↦ ha _
    have hD : ∏ k, a k = D' * x := by rw [Fin.prod_univ_castSucc]
    have hlast : ∏ i : Fin N, (x / a' i) ^ 2 = x ^ (2 * N) / D' ^ 2 := by
      rw [Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, div_pow, ← pow_mul, mul_comm N 2]
    rw [pairsF_castSucc, hD, hlast]
    change pairsF a' * (x ^ (2 * N) / D' ^ 2) * ((D' * x) ^ (2 * (N + 1)))⁻¹ ≤ _
    have hA0 : 0 < A := by linarith
    have hpF : 0 ≤ pairsF a' := Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun i _ ↦ by
      split_ifs <;> positivity
    -- LHS = (pairsF a' / D'^(2N)) * x⁻² * D'⁻⁴
    have e1 : pairsF a' * (x ^ (2 * N) / D' ^ 2) * ((D' * x) ^ (2 * (N + 1)))⁻¹ =
        (pairsF a' * ((D') ^ (2 * N))⁻¹) * ((x ^ 2)⁻¹ * ((D') ^ 4)⁻¹) := by
      field_simp
      ring
    rw [e1]
    have hxpow : x ^ (4 * N) ≤ A ^ (4 * N) := pow_le_pow_left₀ hx.le hxA _
    calc (pairsF a' * ((D') ^ (2 * N))⁻¹) * ((x ^ 2)⁻¹ * ((D') ^ 4)⁻¹)
        ≤ (A ^ (2 * N * (N - 1)) * ((D') ^ (4 * N - 2))⁻¹) * ((x ^ 2)⁻¹ * ((D') ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ A ^ (2 * (N + 1) * (N + 1 - 1)) * ((D' * x) ^ (4 * (N + 1) - 2))⁻¹ := by
          rcases Nat.eq_zero_or_pos N with rfl | hN
          · have h1 : D' = 1 := by simp [D', Finset.univ_eq_empty]
            simp [h1]
          have e2 : 4 * (N + 1) - 2 = (4 * N - 2) + 4 := by omega
          have e3 : 2 * (N + 1) * (N + 1 - 1) = 2 * N * (N - 1) + 4 * N := by
            obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
            simp only [Nat.add_sub_cancel]; ring
          rw [e2, e3, pow_add, mul_pow, pow_add]
          have hx2 : (x ^ 2)⁻¹ ≤ A ^ (4 * N) * ((x ^ (4 * N - 2 + 4)))⁻¹ := by
            have e4 : 4 * N - 2 + 4 = 4 * N + 2 := by omega
            rw [e4, pow_add, mul_inv, ← mul_assoc]
            have : 1 ≤ A ^ (4 * N) * (x ^ (4 * N))⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact hxpow
            nlinarith [inv_pos.2 (pow_pos hx 2)]
          have hP : 0 ≤ A ^ (2 * N * (N - 1)) := by positivity
          calc A ^ (2 * N * (N - 1)) * (D' ^ (4 * N - 2))⁻¹ * ((x ^ 2)⁻¹ * (D' ^ 4)⁻¹)
              ≤ A ^ (2 * N * (N - 1)) * (D' ^ (4 * N - 2))⁻¹ *
                  (A ^ (4 * N) * ((x ^ (4 * N - 2 + 4)))⁻¹ * (D' ^ 4)⁻¹) := by
                gcongr
            _ = _ := by
                rw [mul_inv, mul_inv]
                ring

lemma pairProd_le_pairsF {𝔰 : Shape} (a : Fin (𝔰.ϱ + 1) → ℝ) (ha : ∀ k, 0 < a k) :
    pairProd (𝔰 := 𝔰) a ≤ pairsF a := by
  have hn : (1 : ℝ) ≤ (𝔰.ϱ : ℝ) + 1 := by linarith [(Nat.cast_nonneg 𝔰.ϱ : (0 : ℝ) ≤ 𝔰.ϱ)]
  calc pairProd (𝔰 := 𝔰) a
      ≤ ∏ q : {q : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // q.1 < q.2}, (a q.1.2 / a q.1.1) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg Real.pi_pos.le (sq_nonneg _)) ?_
        intro q _
        have hi := ha q.1.1
        have e : Real.pi * (a q.1.2 / (7 * ((𝔰.ϱ : ℝ) + 1) * a q.1.1)) ^ 2 =
            (Real.pi / (7 * ((𝔰.ϱ : ℝ) + 1)) ^ 2) * (a q.1.2 / a q.1.1) ^ 2 := by
          field_simp
        rw [e]
        have hc : Real.pi / (7 * ((𝔰.ϱ : ℝ) + 1)) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [Real.pi_lt_four]
        exact mul_le_of_le_one_left (sq_nonneg _) hc
    _ = ∏ q : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1), if q.1 < q.2 then (a q.2 / a q.1) ^ 2 else 1 := by
        rw [← Finset.prod_filter]
        exact (Finset.prod_subtype _ (by simp)
          (fun q : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) ↦ (a q.2 / a q.1) ^ 2)).symm
    _ = pairsF a := by
        rw [Fintype.prod_prod_type, Finset.prod_comm]; rfl

lemma norm_det_Z_eq {𝔰 : Shape} (C : RotCell 𝔰) : ‖C.Z.det‖ = ∏ k, C.a k := by
  have hκ : ‖C.κm.det‖ = 1 := by
    have h := congrArg Matrix.det C.κm_unitary
    rw [det_mul, det_conjTranspose, det_one] at h
    have h2 : ‖C.κm.det‖ ^ 2 = 1 := by
      have h3 : ((Complex.normSq C.κm.det : ℝ) : ℂ) = 1 := by rw [← Complex.mul_conj]; exact h
      rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast h3
    have := norm_nonneg C.κm.det
    nlinarith [sq_nonneg (‖C.κm.det‖ - 1)]
  rw [RotCell.Z, det_mul, det_diagonal, norm_mul, hκ, mul_one, norm_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (C.a_pos k)]

variable {P : Parameters} (D : Data P)

/-- **The telescoped box constant**: `𝔳 ≤ T^{2n} ρ^{6n²}` from `J ≤ 2`,
`|det Z|^{−2} ≤ T` and `a_k ≤ ρ³`. No ordering of the `a_k` is used. -/
theorem RotCell.𝔳_toReal_le_of_rowBound {γ : D.shape.G₁} (C : RotCell D.shape) (hT : 1 ≤ T D γ)
    (hJ : C.J ≤ ENNReal.ofReal 2) (hdet : ‖C.Z.det‖⁻¹ ^ 2 ≤ T D γ)
    (ha : ∀ k, C.a k ≤ ρ D ^ 3) :
    C.𝔳.toReal ≤ T D γ ^ (2 * n D) * ρ D ^ (6 * n D ^ 2) := by
  rw [C.𝔳_eq, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (pairProd_nonneg _)]
  have hJ' : C.J.toReal ≤ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hρ := one_le_ρ D
  have h2 : (2 : ℝ) ≤ ρ D := by
    have h := thousand_le_b D
    have : D.filling.b ≤ ρ D := by
      rw [rho_eq]
      exact le_self_pow₀ (by linarith) (by have := one_le_n D; omega)
    linarith
  set N := D.shape.ϱ + 1 with hN
  have hNn : n D = N := rfl
  set Dt := ∏ k, C.a k
  have hDt : 0 < Dt := Finset.prod_pos fun k _ ↦ C.a_pos k
  have hdetD : ‖C.Z.det‖ = Dt := norm_det_Z_eq C
  rw [hdetD] at hdet ⊢
  have hA : (1 : ℝ) ≤ ρ D ^ 3 := one_le_pow₀ hρ
  have htel := pairsF_mul_inv_le N C.a C.a_pos hA ha
  have hpp := pairProd_le_pairsF (𝔰 := D.shape) C.a C.a_pos
  have hinv : (Dt ^ (4 * N - 2))⁻¹ ≤ T D γ ^ (2 * N - 1) := by
    have e : 4 * N - 2 = 2 * (2 * N - 1) := by omega
    rw [e, pow_mul, ← inv_pow]
    have : (Dt ^ 2)⁻¹ = Dt⁻¹ ^ 2 := by rw [inv_pow]
    rw [this]; exact pow_le_pow_left₀ (by positivity) hdet _
  have hmain : (Dt ^ (2 * N))⁻¹ * pairProd (𝔰 := D.shape) C.a ≤
      (ρ D ^ 3) ^ (2 * N * (N - 1)) * T D γ ^ (2 * N - 1) := by
    calc (Dt ^ (2 * N))⁻¹ * pairProd (𝔰 := D.shape) C.a
        ≤ pairsF C.a * (Dt ^ (2 * N))⁻¹ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hpp (by positivity)
      _ ≤ (ρ D ^ 3) ^ (2 * N * (N - 1)) * (Dt ^ (4 * N - 2))⁻¹ := htel
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
  have hT0 : 0 ≤ T D γ := by linarith
  have hNpos : 1 ≤ N := by omega
  calc C.J.toReal * ((Dt ^ (2 * N))⁻¹ * pairProd (𝔰 := D.shape) C.a)
      ≤ ρ D * ((ρ D ^ 3) ^ (2 * N * (N - 1)) * T D γ ^ (2 * N - 1)) :=
        mul_le_mul (hJ'.trans h2) hmain
          (mul_nonneg (by positivity) (pairProd_nonneg _)) (by linarith)
    _ ≤ T D γ ^ (2 * N) * ρ D ^ (6 * N ^ 2) := by
        have e1 : (ρ D ^ 3) ^ (2 * N * (N - 1)) = ρ D ^ (6 * N * (N - 1)) := by
          rw [← pow_mul]; congr 1; ring
        rw [e1]
        have hTp : T D γ ^ (2 * N - 1) ≤ T D γ ^ (2 * N) := pow_le_pow_right₀ hT (by omega)
        have hρp : ρ D * ρ D ^ (6 * N * (N - 1)) ≤ ρ D ^ (6 * N ^ 2) := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hρ (by
            obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
            rw [hM]; simp only [Nat.add_sub_cancel]; nlinarith)
        calc ρ D * (ρ D ^ (6 * N * (N - 1)) * T D γ ^ (2 * N - 1))
            = (ρ D * ρ D ^ (6 * N * (N - 1))) * T D γ ^ (2 * N - 1) := by ring
          _ ≤ ρ D ^ (6 * N ^ 2) * T D γ ^ (2 * N) :=
            mul_le_mul hρp hTp (by positivity) (by positivity)
          _ = _ := by ring

end New.Strip34.Cover
