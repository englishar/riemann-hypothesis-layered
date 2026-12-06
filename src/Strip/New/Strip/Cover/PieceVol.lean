module

public import Strip.New.Strip.Cover.CellInputConcrete
public import Strip.New.Strip.Cover.SepGram
public import Strip.New.Strip.Cover.SepBudget

set_option autoImplicit false

/-! # The piece volume

* `normSq_det_eq_prod_rowGS`: for a square `A`, `|det A|² = ∏_a d_a²`.
* `shearJ_inv_le`: if `r(A)² = Σ d_a² ≤ R²` (`R ≥ 1`) then `J(A)⁻¹ ≤ (R^{2ϱ}/|det A|²)^ϱ`
  (each leading minor is `|det A|²/∏_{a≥b} d_a² ≥ |det A|²/R^{2ϱ}`).
* **`volume_pieceSet_le`**: a concrete piece has Lebesgue volume
  `≤ J(Z)⁻¹ ≤ (R₁^{2n}·T)^n` (`volume_chartBox` at side `1`, `boxIdx` gives `r(Z) ≤ R₁`,
  `SliceBase.detZ` gives `|det Z|⁻² ≤ T`).
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory

namespace New.Strip34.Cover
open New.ShearHaar New.RealPlace Shape

variable {ϱ : ℕ}

lemma det_gsL_eq_one {p : ℕ} (A : Matrix (Fin ϱ) (Fin p) ℂ) : (gsL A).det = 1 := by
  rw [det_of_isLowerTriangular (gsL A) (fun i j hij ↦ by
    have h1 : i < j := hij
    simp [gsL, not_lt.2 h1.le, h1.ne'])]
  exact Finset.prod_eq_one fun i _ ↦ by simp [gsL]

theorem normSq_det_eq_prod_rowGS (A : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    ‖A.det‖ ^ 2 = ∏ a, rowGS A a ^ 2 := by
  have h1 : A.det = (gsMatR A).det := by
    conv_lhs => rw [eq_gsL_mul_gsMatR A]
    rw [det_mul, det_gsL_eq_one, one_mul]
  have h2 : (gsMatR A * (gsMatR A)ᴴ).det = ∏ a, ((rowGS A a ^ 2 : ℝ) : ℂ) := by
    rw [gsMatR_mul_conjTranspose, det_diagonal]
  rw [det_mul, det_conjTranspose, ← h1] at h2
  have h3 : ((‖A.det‖ ^ 2 : ℝ) : ℂ) = A.det * star A.det := by
    rw [mul_comm, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [h3, h2]; push_cast; rfl

lemma rowGS_sq_le_shearR2 {p : ℕ} (A : Matrix (Fin ϱ) (Fin p) ℂ) (a : Fin ϱ) :
    rowGS A a ^ 2 ≤ shearR2 A :=
  Finset.single_le_sum (f := fun a ↦ rowGS A a ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)

theorem shearJ_inv_le (A : Matrix (Fin ϱ) (Fin ϱ) ℂ) (hA : LinearIndependent ℂ (rowVec A))
    {R : ℝ} (hR : 1 ≤ R) (hr : shearR2 A ≤ R ^ 2) :
    (shearJ A)⁻¹ ≤ (R ^ (2 * ϱ) / ‖A.det‖ ^ 2) ^ ϱ := by
  have hpos : ∀ a, 0 < rowGS A a := rowGS_pos A hA
  have hdet : 0 < ‖A.det‖ ^ 2 := by
    rw [normSq_det_eq_prod_rowGS]; exact Finset.prod_pos fun a _ ↦ by have := hpos a; positivity
  -- J = ∏_b ∏_{a<b} d_a²
  have hJ : shearJ A = ∏ b : Fin ϱ, ∏ a : {a : Fin ϱ // a < b}, rowGS A a.1 ^ 2 := by
    have h := shearJ_eq_prod_leadGram A
    simp_rw [leadGram_eq_prod_rowGS] at h
    exact_mod_cast h
  -- each leading block `≥ |det|²/R^{2ϱ}`
  have hb : ∀ b : Fin ϱ, ‖A.det‖ ^ 2 / R ^ (2 * ϱ) ≤ ∏ a : {a : Fin ϱ // a < b}, rowGS A a.1 ^ 2 := by
    intro b
    have hsplit : (∏ a : {a : Fin ϱ // a < b}, rowGS A a.1 ^ 2) *
        ∏ a ∈ Finset.univ.filter (fun a : Fin ϱ ↦ ¬ a < b), rowGS A a ^ 2 = ‖A.det‖ ^ 2 := by
      rw [normSq_det_eq_prod_rowGS, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun a : Fin ϱ ↦ a < b)]
      congr 1
      exact (Finset.prod_subtype (p := fun a : Fin ϱ ↦ a < b) (Finset.univ.filter (· < b))
        (fun x ↦ by simp) (fun a ↦ rowGS A a ^ 2)).symm
    have hrest : ∏ a ∈ Finset.univ.filter (fun a : Fin ϱ ↦ ¬ a < b), rowGS A a ^ 2 ≤
        R ^ (2 * ϱ) := by
      calc ∏ a ∈ Finset.univ.filter (fun a : Fin ϱ ↦ ¬ a < b), rowGS A a ^ 2
          ≤ ∏ _a ∈ Finset.univ.filter (fun a : Fin ϱ ↦ ¬ a < b), R ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun a _ ↦ (rowGS_sq_le_shearR2 A a).trans hr
        _ = (R ^ 2) ^ (Finset.univ.filter (fun a : Fin ϱ ↦ ¬ a < b)).card := Finset.prod_const _
        _ ≤ (R ^ 2) ^ ϱ := pow_le_pow_right₀ (one_le_pow₀ hR)
            ((Finset.card_filter_le _ _).trans (by simp))
        _ = R ^ (2 * ϱ) := by rw [← pow_mul]
    have hrest0 : 0 < ∏ a ∈ Finset.univ.filter (fun a : Fin ϱ ↦ ¬ a < b), rowGS A a ^ 2 :=
      Finset.prod_pos fun a _ ↦ by have := hpos a; positivity
    have hR0 : 0 < R ^ (2 * ϱ) := by positivity
    rw [div_le_iff₀ hR0, ← hsplit]
    exact mul_le_mul_of_nonneg_left hrest (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have hlow : (‖A.det‖ ^ 2 / R ^ (2 * ϱ)) ^ ϱ ≤ shearJ A := by
    rw [hJ]
    calc (‖A.det‖ ^ 2 / R ^ (2 * ϱ)) ^ ϱ = ∏ _b : Fin ϱ, ‖A.det‖ ^ 2 / R ^ (2 * ϱ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun b _ ↦ hb b
  have hl0 : 0 < (‖A.det‖ ^ 2 / R ^ (2 * ϱ)) ^ ϱ := by positivity
  calc (shearJ A)⁻¹ ≤ ((‖A.det‖ ^ 2 / R ^ (2 * ϱ)) ^ ϱ)⁻¹ := inv_anti₀ hl0 hlow
    _ = (R ^ (2 * ϱ) / ‖A.det‖ ^ 2) ^ ϱ := by rw [← inv_pow, inv_div]

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {b : SliceBase D γ}

/-- **The piece volume.** -/
theorem volume_pieceSet_le {ρ' : ℝ} (s : SliceShear D ρ' b) (k : ClassIdx b) (p) :
    volume (pieceSet b k p) ≤
      ENNReal.ofReal ((R1 D ^ (2 * n D) * T D γ) ^ n D) := by
  have hZ := linIndep_Z s
  have hk : shearR2 (ϱ := n D) b.Z ≤ R1 D ^ 2 := by
    classical exact (Finset.mem_filter.1 k.2).2.1
  have hR1 : 1 ≤ R1 D := by
    unfold R1
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h2 : (1 : ℝ) ≤ Nhat D + 1 := by linarith [(Nhat_pos D).le]
    have h3 : (1 : ℝ) ≤ Rhat D := by
      unfold Rhat
      have hn : (1 : ℝ) ≤ √(6 * (n D : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
        linarith
      have hρ := one_le_ρ D
      have : (1 : ℝ) ≤ ρ D ^ 2 := one_le_pow₀ hρ
      nlinarith
    have : (1 : ℝ) ≤ (Nhat D + 1) * Rhat D := one_le_mul_of_one_le_of_one_le h2 h3
    nlinarith
  calc volume (pieceSet b k p) ≤ volume (chartBox (ϱ := n D) b.Z 1 k.1) :=
        measure_mono (pieceSet_subset_box b k p)
    _ = ENNReal.ofReal (shearJ (ϱ := n D) b.Z)⁻¹ * ENNReal.ofReal (1 ^ _) :=
        volume_chartBox b.Z hZ one_pos k.1
    _ ≤ ENNReal.ofReal ((R1 D ^ (2 * n D) * T D γ) ^ n D) := by
        rw [one_pow, ENNReal.ofReal_one, mul_one]
        refine ENNReal.ofReal_le_ofReal ((shearJ_inv_le b.Z hZ hR1 hk).trans ?_)
        gcongr
        rw [div_eq_mul_inv]
        gcongr
        have := b.detZ
        rw [inv_pow] at this
        exact this

end New.Strip34.Cover
