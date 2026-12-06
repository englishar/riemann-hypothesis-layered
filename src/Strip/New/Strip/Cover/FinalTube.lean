module

public import Strip.New.Strip.Cover.FinalFields
public import Strip.New.Strip.Cover.TubeMassCanon

set_option autoImplicit false

/-! # Final integration: field 6 of `SplitInputs` (the tube mass)

`tubeMass_le_canonZ0` (mb) at the radii `R_w = RwF = ϱκ(2b + 2R₁)`, `R_S = 1`:
* `hka_RwF`: `2ϱk·√ϱ R_cap ≤ 11n·R_w`;
* `hR5_RwF`: `(R_w + √ϱ R_cap)² ≤ ρ⁵`;
* **`tubeMass_le_RwF`**: the `tubeMass_le` field of `SplitInputs`, given a slice point of `γ_{Z₀}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

/-- `R_cap² ≤ 34R₁²`. -/
lemma Rcap_sq_le_R1 : Rcap D ^ 2 ≤ 34 * R1 D ^ 2 := by
  have hR0 := R1_nonneg D
  have hN0 := Nhat_nonneg D
  have hRh : 0 ≤ Rhat D := by unfold Rhat; positivity
  have hbm : bm D ≤ R1 D := by
    rw [R1_eq]; unfold bm bR
    have : Nhat D * Rhat D / 2 ≤ (Nhat D + 1) * Rhat D := by nlinarith
    exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
  have hbm0 : 0 ≤ bm D := by unfold bm bR; positivity
  have hϱ : (D.shape.ϱ : ℝ) ≤ R1 D ^ 2 := by
    rw [R1_sq_eq12]
    have h1 := one_le_ρ D
    have hn : (D.shape.ϱ : ℝ) ≤ n D := by rw [n_eq]; push_cast; linarith
    have hM : (1 : ℝ) ≤ (Nhat D + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h4 : (1 : ℝ) ≤ ρ D ^ 4 := one_le_pow₀ h1
    have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
    have : (n D : ℝ) ≤ n D * (Nhat D + 1) ^ 2 * ρ D ^ 4 := by
      calc (n D : ℝ) = n D * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    linarith
  have hs2 : √2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hin : 0 ≤ Rc D + Romega D + D.shape.ϱ := by unfold Rc Romega; positivity
  unfold Rcap
  rw [Real.sq_sqrt (by positivity)]
  have hRo : Romega D ≤ 4 * R1 D ^ 2 := by unfold Romega; nlinarith
  have : √2 * (Rc D + Romega D + D.shape.ϱ) ≤ 2 * (13 * R1 D ^ 2) := by
    unfold Rc at hin ⊢
    exact mul_le_mul hs2 (by linarith) hin (by norm_num)
  nlinarith

lemma bR_le_R1 : bR D ≤ R1 D := by
  have hN0 := Nhat_nonneg D
  have hRh : 0 ≤ Rhat D := by unfold Rhat; positivity
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [R1_eq]; unfold bR
  have h3 : Nhat D * Rhat D / 2 ≤ (Nhat D + 1) * Rhat D := by nlinarith
  have h4 : 0 ≤ (Nhat D + 1) * Rhat D := by positivity
  nlinarith

/-- `(√ϱ·R_cap)² ≤ 34n·R₁²`. -/
lemma sqrt_varrho_Rcap_sq_le : (√(D.shape.ϱ : ℝ) * Rcap D) ^ 2 ≤ 34 * n D * R1 D ^ 2 := by
  have hn : (D.shape.ϱ : ℝ) ≤ n D := by rw [n_eq]; push_cast; linarith
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := Rcap_sq_le_R1 (D := D)
  have h0 : (0 : ℝ) ≤ D.shape.ϱ := Nat.cast_nonneg _
  have h1 : 0 ≤ R1 D ^ 2 := sq_nonneg _
  calc (D.shape.ϱ : ℝ) * Rcap D ^ 2 ≤ (D.shape.ϱ : ℝ) * (34 * R1 D ^ 2) :=
        mul_le_mul_of_nonneg_left h h0
    _ ≤ (n D : ℝ) * (34 * R1 D ^ 2) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

/-- `√ϱ·R_cap ≤ 11n·R₁`. -/
lemma sqrt_varrho_Rcap_le : √(D.shape.ϱ : ℝ) * Rcap D ≤ 11 * n D * R1 D := by
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hR0 := R1_nonneg D
  have h := sqrt_varrho_Rcap_sq_le (D := D)
  have h2 : (√(D.shape.ϱ : ℝ) * Rcap D) ^ 2 ≤ (11 * n D * R1 D) ^ 2 := by
    have h1 : 0 ≤ R1 D ^ 2 := sq_nonneg _
    have : 34 * (n D : ℝ) * R1 D ^ 2 ≤ 121 * (n D : ℝ) ^ 2 * R1 D ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) h1
    nlinarith
  exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Rcap_nonneg (D := D)))
    (by positivity) two_ne_zero).1 h2

/-- **`2ϱk·√ϱ R_cap ≤ 11n·R_w`** at `R_w = RwF`. -/
lemma hka_RwF : 2 * (D.shape.ϱ : ℝ) * D.shape.k * (√(D.shape.ϱ : ℝ) * Rcap D) ≤
    11 * n D * RwF D := by
  have h := sqrt_varrho_Rcap_le (D := D)
  have hb := (bR_pos D).le
  have hR0 := R1_nonneg D
  have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
  have h' : √(D.shape.ϱ : ℝ) * Rcap D ≤ 11 * n D * (bR D + R1 D) := by nlinarith
  have hk : (D.shape.k : ℝ) = (Fintype.card D.shape.κ : ℝ) := rfl
  have h0 : (0 : ℝ) ≤ 2 * (D.shape.ϱ : ℝ) * D.shape.k := by positivity
  calc 2 * (D.shape.ϱ : ℝ) * D.shape.k * (√(D.shape.ϱ : ℝ) * Rcap D)
      ≤ 2 * (D.shape.ϱ : ℝ) * D.shape.k * (11 * n D * (bR D + R1 D)) :=
        mul_le_mul_of_nonneg_left h' h0
    _ = 11 * n D * RwF D := by unfold RwF; rw [hk]; ring

/-- **`(R_w + √ϱ R_cap)² ≤ ρ⁵`** at `R_w = RwF`. -/
lemma hR5_RwF (hD : D.profile = .strip34) : (RwF D + √(D.shape.ϱ : ℝ) * Rcap D) ^ 2 ≤ ρ D ^ 5 := by
  have hk := kappa_le_b D
  have hbρ := b_le_ρ D
  have hρ1 := one_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hN0 := Nhat_nonneg D
  have hR0 := R1_nonneg D
  have hb := (bR_pos D).le
  have ha := sqrt_varrho_Rcap_sq_le (D := D)
  have hw0 := (RwF_pos hD).le
  have hw : RwF D ≤ 2 * Nhat D * R1 D := by
    have h1 := RwF_le (D := D)
    rw [← Nhat_eq] at h1
    have h2 := bR_le_R1 (D := D)
    have : Nhat D * (bR D + R1 D) ≤ Nhat D * (2 * R1 D) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0
    linarith
  have hw2 : RwF D ^ 2 ≤ 4 * Nhat D ^ 2 * R1 D ^ 2 := by
    calc RwF D ^ 2 ≤ (2 * Nhat D * R1 D) ^ 2 := pow_le_pow_left₀ hw0 hw 2
      _ = _ := by ring
  set a := √(D.shape.ϱ : ℝ) * Rcap D with ha_def
  have h3 : (RwF D + a) ^ 2 ≤ 2 * RwF D ^ 2 + 2 * a ^ 2 := by nlinarith [sq_nonneg (RwF D - a)]
  have h4 : (RwF D + a) ^ 2 ≤ (8 * Nhat D ^ 2 + 68 * n D) * R1 D ^ 2 := by nlinarith
  set M := Nhat D + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
  have hM4 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
  have hM6 : M ^ 4 ≤ M ^ 6 := pow_le_pow_right₀ hM1 (by norm_num)
  have hNM : Nhat D ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hN0 (by linarith) 2
  have hn2 : (n D : ℝ) ≤ n D ^ 2 := by nlinarith
  have hc : (8 * Nhat D ^ 2 + 68 * n D) * (12 * n D * M ^ 2) ≤ ρ D := by
    have e1 : (8 * Nhat D ^ 2 + 68 * n D) * (12 * n D * M ^ 2) ≤
        (8 * M ^ 2 + 68 * (n D * M ^ 2)) * (12 * n D * M ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (n D : ℝ) ≤ n D * M ^ 2 := le_mul_of_one_le_right (by positivity) hM2
      linarith
    have e2 : (8 * M ^ 2 + 68 * (n D * M ^ 2)) * (12 * n D * M ^ 2) =
        (96 * n D + 816 * n D ^ 2) * M ^ 4 := by ring
    have e3 : (96 * (n D : ℝ) + 816 * n D ^ 2) * M ^ 4 ≤ 912 * n D ^ 2 * M ^ 6 := by
      calc (96 * (n D : ℝ) + 816 * n D ^ 2) * M ^ 4 ≤ (912 * n D ^ 2) * M ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (912 * n D ^ 2) * M ^ 6 := mul_le_mul_of_nonneg_left hM6 (by positivity)
    have e4 : 912 * (n D : ℝ) ^ 2 * M ^ 6 ≤ 1000 * (n D : ℝ) ^ 2 * M ^ 6 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  calc (RwF D + a) ^ 2 ≤ (8 * Nhat D ^ 2 + 68 * n D) * R1 D ^ 2 := h4
    _ = (8 * Nhat D ^ 2 + 68 * n D) * (12 * n D * M ^ 2) * ρ D ^ 4 := by rw [R1_sq_eq12]; ring
    _ ≤ ρ D * ρ D ^ 4 := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ρ D ^ 5 := by ring

variable {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

/-- **Field 6** (`tubeMass_le`) of `SplitInputs` at `R_w = RwF`, `R_S = 1`, given a slice point
`z₀` of `γ_{Z₀}` (`tubeMass_le_canonZ0`, mb). -/
theorem tubeMass_le_RwF (hD : D.profile = .strip34) (v : NumberField.InfinitePlace D.E)
    (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (k : CellClassIdxP (cK hD B hB)) {z₀ : D.shape.G₁} (hz₀ : z₀ ∈ frameBox (ρ D))
    (hlen₀ : besselLength (gramSection (gsMat B.Z) * z₀) ≤ ρ D)
    (j : Fin (capNet86 (B.canonZ0 hB).one_le_T).card) :
    (D.shape.fixerMeasure (netC (B.canonZ0 hB)) (baseK hD B hB k (RwF D) 1))⁻¹ *
      (cellK hD B hB hent k (RwF_pos hD) one_pos j).toRotCell.𝔳 *
      tubeMeas (D.filling.besselSystem v)
        (tubeCap D.shape.fixerShift (baseK hD B hB k (RwF D) 1) ((wCut hD B hB).region k)) 1
          .univ ≤ ENNReal.ofReal (TubeMassBound D v (gramSection (gsMat B.Z))) := by
  have e : (fun x ↦ (kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x) = D.shape.fixerShift := by
    funext x; rw [kTw_canonZ0, inv_one, one_mul]
  have hAρ : tubeCap (fun x ↦ (kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x)
      (baseK hD B hB k (RwF D) 1) ((wCut hD B hB).region k) ⊆ frameBox (ρ D) := by
    rw [e]
    refine hAρ_canonZ0 fun x _ z hz ↦ ?_
    have hz' : z ∈ frameBox (ρ D) := by rw [wCut_region] at hz; exact hz.2.1
    simpa only [frameBox, Set.mem_ofPred_eq, frameVector_mul_of_mem_besselFixer
      (inv_mem (fixerShift_mem_besselFixer x))] using hz'
  have h := tubeMass_le_canonZ0 v B hB (canonZ0_hB B hB) (B.canonZ0 hB).one_le_T (cK hD B hB)
    (fun _ ↦ rfl) k (isUnit_qK hD B hB k) (RwF_pos hD) one_pos (hRS_RwF hD) le_rfl hka_RwF
    (hR5_RwF hD) (Ω := (wCut hD B hB).region k) (fun z hz ↦ hz.1) (one_le_ρ D) le_rfl
    (fun z hz ↦ by
      obtain ⟨hbox, f, hf, hlen, -⟩ := hz.2
      exact ⟨hbox, f, hf, hlen⟩) hAρ hz₀ hlen₀ (hent_canonZ0 B hB hent)
    (chartK (qK hD B hB k) (RwF D) 1)
    (hKn_canonZ0_chart B hB (isUnit_qK hD B hB k) (RwF_pos hD).le zero_le_one)
    (capNet86_net (B.canonZ0 hB).one_le_T) (capE86 (B.canonZ0 hB).one_le_T) j
  rw [e] at h
  exact h

end New.Strip34.Cover
