module

public import Strip.New.Strip.Cover.LiftBaseVol
public import Strip.New.Strip.Cover.SepGram

set_option autoImplicit false

/-! # The q-side majorant, the `canonQ` bound, the numeric budget

* **Step 1** (`measure_affineSlice_le`): in a finite-dimensional real space with an add-Haar
  measure, the slice `{y : ‖L y + w‖ ≤ a}` (preimage of a ball under an affine map, e.g. the
  `𝒴`-slice `𝒴 ↦ frobL(C𝒴) + w`, or the `S`-slice under the `Q`-chart) has measure at most
  `(2λa/R)^{dim}·μ{‖L' y‖ ≤ R}` whenever `‖L' y‖ ≤ λ‖L y‖` (Loewner comparison of the two
  charts). No determinant is computed: the determinant factors cancel through the comparison.
* **Step 2** (`canonQ_le_of_slices`): a canonical majorant `canonPull φ ≤ K·1_{S_Y}·1_{S_S}`
  together with `base_sup` on `B_Y ×ˢ B_S` gives
  `canonQ φ ≤ (K·r_Y·r_S·vol(U(κ))⁻¹)^{1/2}` whenever `vol S_Y ≤ r_Y vol B_Y`,
  `vol S_S ≤ r_S vol B_S`. The fixer constant `C_c` and the base volumes cancel exactly.
* **Step 3** (numeric budget): `cubeRad_le` (`2R_s + 1 ≤ ρ⁵` at `R_s = R_S + 2R_ω`),
  `card_JIdx_le` (`#JIdx ϱ p ≤ (4(p+1)(ϱ+1))^{ϱ²}`), `ballRatio` (the Følner ball ratio), and
  **`smoothCost_le_SepBound`**: the per-class bound of `smoothFamCost_le_on` (at
  `R = R_w + 2R₁`, `R_s = R_S + 2R_ω`, `m = μ_c|𝔅` a probability) is `≤ SepBound`, given the
  `LiftBase` fields and the Følner hypothesis `hFol` on the product of the ball ratio and the
  `q`-side ratio. `hFol` is where the budget does **not** close in general.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Metric Set
open scoped Pointwise

namespace New.Strip34.Cover

/-! ### Step 1: slices of affine maps -/

section Slice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]
  {W W' : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W] [SeminormedAddCommGroup W']
  [NormedSpace ℝ W']

/-- The chart ball `{y : ‖L y‖ ≤ R}` of a linear map. -/
def linBall (L : V →ₗ[ℝ] W') (R : ℝ) : Set V := {y | ‖L y‖ ≤ R}

lemma linBall_smul (L : V →ₗ[ℝ] W') {t : ℝ} (ht : 0 < t) (R : ℝ) :
    linBall L (t * R) = t • linBall L R := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [linBall, Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos ht]
  rw [inv_mul_le_iff₀ ht]

end Slice

/-! ### Step 2: the `canonQ` bound from `base_sup` -/

section Canon

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

open New.RealPlace Shape

end Canon

/-! ### Step 3: the numeric budget -/

section Budget

variable {P : Parameters} (D : Data P)

lemma b_ge_1000 : (1000 : ℝ) ≤ D.filling.b := by
  have h := kappa_le_b D
  have h1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have h2 : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [(Nhat_pos D).le])
  nlinarith

lemma Rhat_le : Rhat D ≤ D.filling.b * ρ D ^ 2 := by
  unfold Rhat
  have h1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hN := Nhat_add_one_le_b D
  have hk := kappa_le_b D
  have h6 : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [(Nhat_pos D).le])
  have hs : √(6 * (n D : ℝ)) ≤ D.filling.b := by
    calc √(6 * (n D : ℝ)) ≤ 6 * n D := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
      _ ≤ D.filling.b := by nlinarith
  gcongr

lemma R1_le : R1 D ≤ 2 * D.filling.b ^ 2 * ρ D ^ 2 := by
  have hb := Nhat_add_one_le_b D
  have h0 : 0 ≤ Rhat D := Rhat_nonneg D
  have hN0 : 0 ≤ Nhat D := (Nhat_pos D).le
  unfold R1
  rw [show 2 * ((Nhat D + 1) * Rhat D) ^ 2 = (√2 * ((Nhat D + 1) * Rhat D)) ^ 2 by
    rw [mul_pow (√2), Real.sq_sqrt (by norm_num)], Real.sqrt_sq (by positivity)]
  have hb0 : 0 ≤ D.filling.b := by linarith
  have := Rhat_le D
  have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc √2 * ((Nhat D + 1) * Rhat D) ≤ 2 * (D.filling.b * (D.filling.b * ρ D ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma bR_le : bR D ≤ D.filling.b ^ 2 * ρ D ^ 2 := by
  have hb := Nhat_add_one_le_b D
  have := Rhat_le D
  have h0 : 0 ≤ Rhat D := Rhat_nonneg D
  have hN0 := (Nhat_pos D).le
  unfold bR
  have : Nhat D * Rhat D / 2 ≤ Nhat D * Rhat D := by nlinarith
  calc Nhat D * Rhat D / 2 ≤ Nhat D * Rhat D := this
    _ ≤ D.filling.b * (D.filling.b * ρ D ^ 2) := by
        have hb0 : 0 ≤ D.filling.b := by linarith
        gcongr
        linarith
    _ = _ := by ring

lemma b_pow_le_ρ : D.filling.b ^ 37 ≤ ρ D := by
  have hb : 1 ≤ D.filling.b := D.filling.one_le_b
  have h := one_le_n D
  calc D.filling.b ^ 37 ≤ D.filling.b ^ (37 * n D) :=
        pow_le_pow_right₀ hb (by simp only [n] at h ⊢; omega)
    _ = ρ D := rfl

/-- **The `J`-term count** of `shearJ_add_finiteRank`: `#JIdx ϱ p ≤ (4(p+1)(ϱ+1))^{ϱ²}`. -/
lemma card_JIdx_le (ϱ p : ℕ) : Fintype.card (JIdx ϱ p) ≤ (4 * (p + 1) * (ϱ + 1)) ^ (ϱ * ϱ) := by
  rw [Fintype.card_pi]
  calc ∏ b : Fin ϱ, Fintype.card (Equiv.Perm {a : Fin ϱ // a < b} ×
        ({a : Fin ϱ // a < b} → Fin p × Bool × Bool))
      ≤ ∏ _b : Fin ϱ, (4 * (p + 1) * (ϱ + 1)) ^ ϱ := by
        refine Finset.prod_le_prod fun b _ ↦ ?_
        rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        set m := Fintype.card {a : Fin ϱ // a < b}
        have hm : m ≤ ϱ := by
          simpa using Fintype.card_subtype_le (fun a : Fin ϱ ↦ a < b)
        calc m.factorial * (p * (2 * 2)) ^ m ≤ (ϱ + 1) ^ m * (4 * (p + 1)) ^ m :=
              Nat.mul_le_mul ((Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) m))
                (Nat.pow_le_pow_left (by omega) m)
          _ = (4 * (p + 1) * (ϱ + 1)) ^ m := by rw [← mul_pow]; ring_nf
          _ ≤ (4 * (p + 1) * (ϱ + 1)) ^ ϱ := Nat.pow_le_pow_right (by positivity) hm
    _ = (4 * (p + 1) * (ϱ + 1)) ^ (ϱ * ϱ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

end Budget

end New.Strip34.Cover
