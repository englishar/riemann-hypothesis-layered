module

public import Strip.New.Strip.LetterBudget

/-!
# The eigen half of `LetterData`

For a Hermitian `Q` (the sub-piece matrix `P⁻¹`), Mathlib's `eigenvectorUnitary` gives `U`, `lam`
with `Uᴴ Q U = diag lam`; the eigen-index `letterIdx (t, castSucc j, castSucc i) = some i`
(last row/column `none`) has fibres of size `2ϱ` and vanishes on the last row.
-/

@[expose] public section

noncomputable section

open Matrix Fintype
open New
open scoped ComplexOrder MatrixOrder

namespace New.RealPlace

variable {𝔰 : Shape}

/-- The eigen-index of a frame coordinate: `(t, castSucc j, castSucc i) ↦ some i`, else `none`. -/
def letterIdx (d : 𝔰.FrameCoord) : Option (Fin 𝔰.ϱ) :=
  if d.2.1 = Fin.last 𝔰.ϱ then none
  else if h : d.2.2 = Fin.last 𝔰.ϱ then none
  else some (d.2.2.castPred h)

lemma letterIdx_last (d : 𝔰.FrameCoord) (hd : lastRow 𝔰 d) : letterIdx d = none := by
  simp [letterIdx, hd]

lemma letterIdx_row_ne {d : 𝔰.FrameCoord} {i : Fin 𝔰.ϱ} (h : letterIdx d = some i) :
    d.2.1 ≠ Fin.last 𝔰.ϱ := by
  intro e; simp [letterIdx, e] at h

lemma letterIdx_col_eq {d : 𝔰.FrameCoord} {i : Fin 𝔰.ϱ} (h : letterIdx d = some i) :
    d.2.2 = i.castSucc := by
  simp only [letterIdx, letterIdx_row_ne h, ite_false] at h
  split_ifs at h with h2
  simp only [Option.some.injEq] at h
  rw [← h]; simp

/-- The fibre of `letterIdx` over `i` is `Fin 2 × Fin ϱ`. -/
def letterIdxFiberEquiv (i : Fin 𝔰.ϱ) :
    {d : 𝔰.FrameCoord // letterIdx d = some i} ≃ Fin 2 × Fin 𝔰.ϱ where
  toFun d := (d.1.1, d.1.2.1.castPred (letterIdx_row_ne d.2))
  invFun q := ⟨(q.1, q.2.castSucc, i.castSucc), by simp [letterIdx, Fin.castSucc_ne_last]⟩
  left_inv := by
    rintro ⟨⟨t, j, c⟩, h⟩
    have hc := letterIdx_col_eq h
    apply Subtype.ext
    simp only at hc
    simp [hc]
  right_inv q := by simp

lemma card_letterIdx_fiber (i : Fin 𝔰.ϱ) :
    card {d : 𝔰.FrameCoord // letterIdx d = some i} = 2 * 𝔰.ϱ := by
  rw [Fintype.card_congr (letterIdxFiberEquiv i)]; simp

/-- The eigen frame of a Hermitian matrix: `Uᴴ U = 1`, `U Uᴴ = 1`, `Uᴴ Q U = diag lam`. -/
lemma eigenFrame {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.IsHermitian) :
    let U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := hQ.eigenvectorUnitary
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * Q * U = diagonal fun i ↦ (hQ.eigenvalues i : ℂ) := by
  intro U
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  refine ⟨h1, h2, ?_⟩
  have hs := hQ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  conv_lhs => rw [hs]
  change Uᴴ * (U * _ * Uᴴ) * U = _
  rw [show Uᴴ * (U * diagonal (RCLike.ofReal ∘ hQ.eigenvalues) * Uᴴ) * U =
      (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hQ.eigenvalues) * (Uᴴ * U) by
    simp only [Matrix.mul_assoc]]
  rw [h1, Matrix.one_mul, Matrix.mul_one]
  rfl

/-- `lam_nonneg` for a positive semidefinite `Q`. -/
lemma eigenFrame_lam_nonneg {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef) (i : Fin 𝔰.ϱ) :
    0 ≤ hQ.isHermitian.eigenvalues i :=
  hQ.eigenvalues_nonneg i

/-- **The eigen-column envelope** : if `MᴴM ≤ Q` (i.e. `Q − MᴴM` PSD) and `Uᴴ Q U = diag lam`,
then the `i`-th eigen-column of `M` has `Σ_a |(M U)_{a,i}|² ≤ λ_i`. -/
lemma sum_normSq_col_le {m : Type*} [Fintype m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix m ι ℂ) (Q U : Matrix ι ι ℂ) (lam : ι → ℝ)
    (hMQ : (Q - Mᴴ * M).PosSemidef) (heig : Uᴴ * Q * U = diagonal fun i ↦ (lam i : ℂ)) (i : ι) :
    ∑ a, ‖(M * U) a i‖ ^ 2 ≤ lam i := by
  have h := (hMQ.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  have e : Uᴴ * (Q - Mᴴ * M) * U = diagonal (fun i ↦ (lam i : ℂ)) - (M * U)ᴴ * (M * U) := by
    rw [← heig, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e] at h
  rw [Matrix.sub_apply, diagonal_apply_eq, Matrix.mul_apply] at h
  simp only [conjTranspose_apply] at h
  have hs : ∑ a, star ((M * U) a i) * (M * U) a i = ((∑ a, ‖(M * U) a i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.mul_conj', mul_comm]; rfl
  rw [hs, sub_nonneg, Complex.real_le_real] at h
  exact h

/-- Entrywise form: `|(M U)_{a,i}|² ≤ λ_i`. -/
lemma normSq_entry_le {m : Type*} [Fintype m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix m ι ℂ) (Q U : Matrix ι ι ℂ) (lam : ι → ℝ)
    (hMQ : (Q - Mᴴ * M).PosSemidef) (heig : Uᴴ * Q * U = diagonal fun i ↦ (lam i : ℂ))
    (a : m) (i : ι) : ‖(M * U) a i‖ ^ 2 ≤ lam i :=
  (Finset.single_le_sum (f := fun a ↦ ‖(M * U) a i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ a)).trans (sum_normSq_col_le M Q U lam hMQ heig i)

/-! ### The letter budget from the support pattern -/

section Budget

/-- Indicator of the `e*`-block. -/
def isEStar : 𝔰.BesselIndex → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

/-- Indicator of the `e`-block. -/
def isE : 𝔰.BesselIndex → ℝ
  | Sum.inl _ => 1
  | _ => 0

lemma isEStar_nonneg (c : 𝔰.BesselIndex) : 0 ≤ isEStar c := by
  rcases c with _ | ((_ | _) | _) <;> simp [isEStar]

lemma isE_nonneg (c : 𝔰.BesselIndex) : 0 ≤ isE c := by
  rcases c with _ | ((_ | _) | _) <;> simp [isE]

lemma sum_isEStar : ∑ c : 𝔰.BesselIndex, isEStar c = 𝔰.ϱ := by
  simp [Fintype.sum_sum_type, isEStar]

lemma sum_isE : ∑ c : 𝔰.BesselIndex, isE c = 𝔰.ϱ := by
  simp [Fintype.sum_sum_type, isE]

/-- **α-coordinate budget** : if the letter `ξ` of an α-coordinate with eigen-index `i`
is supported on `(e_k, e_i)` and `(e*_i, e*_k)` with entries `≤ B`, then
`Σ ξ² env env ≤ 2ϱ · B² · ϱρ² · λ_i`. -/
lemma xξ_budget_alpha {ρ RA : ℝ} {lam : Fin 𝔰.ϱ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (ξ : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ) {B : ℝ} (i : Fin 𝔰.ϱ)
    (hξ0 : ∀ d' c, 0 ≤ ξ d' c) (hle : ∀ d' c, ξ d' c ≤ B)
    (hsupp : ∀ d' c, ξ d' c ≠ 0 →
      (isE d' = 1 ∧ c = Sum.inl i) ∨ (d' = Sum.inr (Sum.inr i) ∧ isEStar c = 1)) :
    ∑ d', ∑ c, ξ d' c ^ 2 * colEnvSq ρ RA lam d' * rowEnvSq ρ RA lam c ≤
      2 * 𝔰.ϱ * (B ^ 2 * (𝔰.ϱ * ρ ^ 2) * lam i) := by
  set K := B ^ 2 * (𝔰.ϱ * ρ ^ 2) * lam i
  have hK : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hlam i)
  let G : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ := fun d' c ↦
    K * ((if c = Sum.inl i then isE d' else 0) + (if d' = Sum.inr (Sum.inr i) then isEStar c else 0))
  have hpt : ∀ d' c, ξ d' c ^ 2 * colEnvSq ρ RA lam d' * rowEnvSq ρ RA lam c ≤ G d' c := by
    intro d' c
    have hG : 0 ≤ G d' c := by
      refine mul_nonneg hK (add_nonneg ?_ ?_) <;> split_ifs <;>
        first | exact le_rfl | exact isE_nonneg _ | exact isEStar_nonneg _
    by_cases h0 : ξ d' c = 0
    · simpa [h0] using hG
    have hsq : ξ d' c ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hξ0 _ _) (hle _ _) 2
    rcases hsupp d' c h0 with ⟨hd, rfl⟩ | ⟨rfl, hc⟩
    · rcases d' with k | ((_ | _) | _) <;> simp [isE] at hd
      have : G (Sum.inl k) (Sum.inl i) = K * (1 + 0) := by simp [G, isE]
      rw [this]
      simp only [colEnvSq, rowEnvSq, K]
      have := hlam i
      nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg 𝔰.ϱ)
        (sq_nonneg ρ)) this)]
    · rcases c with _ | ((_ | _) | k) <;> simp [isEStar] at hc
      have : G (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr k)) = K * (0 + 1) := by simp [G, isEStar]
      rw [this]
      simp only [colEnvSq, rowEnvSq, K]
      have := hlam i
      nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg 𝔰.ϱ)
        (sq_nonneg ρ)) this)]
  calc _ ≤ ∑ d', ∑ c, G d' c := Finset.sum_le_sum fun d' _ ↦ Finset.sum_le_sum fun c _ ↦ hpt d' c
    _ = 2 * 𝔰.ϱ * K := by
      simp only [G, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [Finset.sum_comm (f := fun d' c ↦ if d' = Sum.inr (Sum.inr i) then isEStar c else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sum_isE, sum_isEStar]
      ring

/-- Indicator of the `z`-block. -/
def isZ : 𝔰.BesselIndex → ℝ
  | Sum.inr (Sum.inl (Sum.inr _)) => 1
  | _ => 0

lemma isZ_nonneg (c : 𝔰.BesselIndex) : 0 ≤ isZ c := by
  rcases c with _ | ((_ | _) | _) <;> simp [isZ]

/-- **β-coordinate budget** : a letter supported on `(e, z)`, `(z, e*)`, `(e, e*)` with
entries `≤ B` has `Σ ξ² env env ≤ B² (2 ϱ c_z ϱρ⁴ + ϱ² ϱ²ρ⁴)`, `c_z = Σ isZ` (no `λ`). -/
lemma xξ_budget_beta {ρ RA : ℝ} {lam : Fin 𝔰.ϱ → ℝ}
    (ξ : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ) {B : ℝ}
    (hξ0 : ∀ d' c, 0 ≤ ξ d' c) (hle : ∀ d' c, ξ d' c ≤ B)
    (hsupp : ∀ d' c, ξ d' c ≠ 0 →
      (isE d' = 1 ∧ isZ c = 1) ∨ (isZ d' = 1 ∧ isEStar c = 1) ∨ (isE d' = 1 ∧ isEStar c = 1)) :
    ∑ d', ∑ c, ξ d' c ^ 2 * colEnvSq ρ RA lam d' * rowEnvSq ρ RA lam c ≤
      B ^ 2 * (2 * (𝔰.ϱ * (∑ c : 𝔰.BesselIndex, isZ c)) * (𝔰.ϱ * ρ ^ 4) +
        (𝔰.ϱ : ℝ) ^ 2 * ((𝔰.ϱ : ℝ) ^ 2 * ρ ^ 4)) := by
  set a : ℝ := 𝔰.ϱ * ρ ^ 4
  set b : ℝ := (𝔰.ϱ : ℝ) ^ 2 * ρ ^ 4
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  let G : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ := fun d' c ↦
    B ^ 2 * (isE d' * isZ c * a + isZ d' * isEStar c * a + isE d' * isEStar c * b)
  have hpt : ∀ d' c, ξ d' c ^ 2 * colEnvSq ρ RA lam d' * rowEnvSq ρ RA lam c ≤ G d' c := by
    intro d' c
    have hG : 0 ≤ G d' c := by
      have := isE_nonneg d'; have := isZ_nonneg c; have := isZ_nonneg d'
      have := isEStar_nonneg c
      exact mul_nonneg hB2 (by positivity)
    by_cases h0 : ξ d' c = 0
    · simpa [h0] using hG
    have hsq : ξ d' c ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hξ0 _ _) (hle _ _) 2
    have hρ4 : ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
    rcases hsupp d' c h0 with ⟨hd, hc⟩ | ⟨hd, hc⟩ | ⟨hd, hc⟩ <;>
    · rcases d' with _ | ((_ | _) | _) <;> simp [isE, isZ] at hd
      all_goals rcases c with _ | ((_ | _) | _) <;> simp [isZ, isEStar] at hc
      all_goals simp only [G, colEnvSq, rowEnvSq, isE, isZ, isEStar, a, b]
      all_goals nlinarith [mul_le_mul_of_nonneg_right hsq hb, mul_le_mul_of_nonneg_right hsq ha]
  have key : ∀ (f g : 𝔰.BesselIndex → ℝ) (k : ℝ),
      ∑ d', ∑ c, f d' * g c * k = (∑ d', f d') * (∑ c, g c) * k := by
    intro f g k
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Finset.sum_mul]
  calc _ ≤ ∑ d', ∑ c, G d' c := Finset.sum_le_sum fun d' _ ↦ Finset.sum_le_sum fun c _ ↦ hpt d' c
    _ = B ^ 2 * (∑ d', ∑ c, isE d' * isZ c * a + ∑ d', ∑ c, isZ d' * isEStar c * a +
          ∑ d', ∑ c, isE d' * isEStar c * b) := by
      simp only [G, ← Finset.mul_sum, Finset.sum_add_distrib]
      rfl
    _ = _ := by
      rw [key, key, key, sum_isE, sum_isEStar]
      ring

lemma sixteen_rsq_le_n4 : 16 * (𝔰.ϱ : ℝ) ^ 2 ≤ (𝔰.n : ℝ) ^ 4 := by
  have hn : (𝔰.n : ℝ) = 𝔰.ϱ + 1 := by norm_cast
  set r : ℝ := (𝔰.ϱ : ℝ)
  have h : 4 * r ≤ (r + 1) ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  have hr : 0 ≤ r := Nat.cast_nonneg _
  rw [hn]; nlinarith [mul_le_mul h h (by positivity) (by positivity)]

lemma two_rsq_add_r4_le_n4 : 2 * (𝔰.ϱ : ℝ) ^ 2 + (𝔰.ϱ : ℝ) ^ 4 ≤ (𝔰.n : ℝ) ^ 4 := by
  have hn : (𝔰.n : ℝ) = 𝔰.ϱ + 1 := by norm_cast
  have hr : 0 ≤ (𝔰.ϱ : ℝ) := Nat.cast_nonneg _
  rw [hn]; nlinarith [pow_nonneg hr 3, pow_nonneg hr 2]

/-- The α-budget with the uniform operator-norm constant: `B² ≤ 32`. -/
lemma alpha_budget_le' {ρ B lam : ℝ} (hρ : 1 ≤ ρ) (hB : B ^ 2 ≤ 32) (hlam : 0 ≤ lam) :
    2 * 𝔰.ϱ * (B ^ 2 * (𝔰.ϱ * ρ ^ 2) * lam) ≤ letterBudgetConst 𝔰 ρ * (1 + lam) := by
  unfold letterBudgetConst
  have h16 := sixteen_rsq_le_n4 (𝔰 := 𝔰)
  set r : ℝ := (𝔰.ϱ : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hρ2 : ρ ^ 2 ≤ ρ ^ 4 := pow_le_pow_right₀ hρ (by norm_num)
  have h1 : 2 * r * (B ^ 2 * (r * ρ ^ 2) * lam) ≤ 64 * r ^ 2 * ρ ^ 2 * lam := by
    have : 0 ≤ r ^ 2 * ρ ^ 2 * lam := by positivity
    nlinarith
  have h2 : 64 * r ^ 2 * ρ ^ 2 * lam ≤ 4 * (𝔰.n : ℝ) ^ 4 * ρ ^ 4 * lam := by
    have := mul_le_mul h16 hρ2 (by positivity) (by positivity)
    nlinarith
  have h3 : 4 * (𝔰.n : ℝ) ^ 4 * ρ ^ 4 * lam ≤ 4 * (𝔰.n : ℝ) ^ 4 * ρ ^ 4 * (1 + lam) := by
    have : 0 ≤ 4 * (𝔰.n : ℝ) ^ 4 * ρ ^ 4 := by positivity
    nlinarith
  linarith

/-- The β-budget with the uniform operator-norm constant: `B² ≤ 4`. -/
lemma beta_budget_le' {ρ B cz w : ℝ} (hρ : 1 ≤ ρ) (hB : B ^ 2 ≤ 4) (hcz0 : 0 ≤ cz)
    (hcz : cz ≤ 1) (hw : 1 ≤ w) :
    B ^ 2 * (2 * (𝔰.ϱ * cz) * (𝔰.ϱ * ρ ^ 4) + (𝔰.ϱ : ℝ) ^ 2 * ((𝔰.ϱ : ℝ) ^ 2 * ρ ^ 4)) ≤
      letterBudgetConst 𝔰 ρ * w := by
  unfold letterBudgetConst
  have e2 := two_rsq_add_r4_le_n4 (𝔰 := 𝔰)
  set r : ℝ := (𝔰.ϱ : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hρ4 : 0 ≤ ρ ^ 4 := by positivity
  have e1 : 2 * (r * cz) * (r * ρ ^ 4) + r ^ 2 * (r ^ 2 * ρ ^ 4) ≤ (2 * r ^ 2 + r ^ 4) * ρ ^ 4 := by
    have : r * cz ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hr hρ4)]
  have hS0 : 0 ≤ 2 * (r * cz) * (r * ρ ^ 4) + r ^ 2 * (r ^ 2 * ρ ^ 4) := by positivity
  have hN : 0 ≤ 4 * (𝔰.n : ℝ) ^ 4 * ρ ^ 4 := by positivity
  calc _ ≤ 4 * ((𝔰.n : ℝ) ^ 4 * ρ ^ 4) := by
        refine mul_le_mul hB ?_ hS0 (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right e2 hρ4]
    _ = 4 * (𝔰.n : ℝ) ^ 4 * ρ ^ 4 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw hN

end Budget

end New.RealPlace
