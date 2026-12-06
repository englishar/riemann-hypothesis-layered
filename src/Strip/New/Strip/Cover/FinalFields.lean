module

public import Strip.New.Strip.Cover.Final34

set_option autoImplicit false

/-! # Final integration: the routine fields of `SplitInputs`

* **Field 1** (`RwF`, `RSF = 1`): the radii `R_w = ϱκ(2b + 2R₁)`, `R_S = 1` lie in the separation
  window and in the Theorem A window.
* **Field 4** (`hZ_cellK`), **Field 5** (`hdet_capE86`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar

variable {P : Parameters}

/-! ### Field 1: the radii -/

section Radii

variable (D : Data P)

/-- `R_w = ϱκ(2b + 2R₁)`, the bottom of the separation window. -/
def RwF : ℝ := (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D)

lemma one_le_bR : 1 ≤ bR D :=
  le_trans (by exact_mod_cast NhatN_pos D) (NhatN_le_bR D)

variable {D}

lemma two_le_RwF (hD : D.profile = .strip34) : 2 ≤ RwF D := by
  have h1 : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast one_le_varrho D hD
  have h2 : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
  have hb := one_le_bR D
  have hR := R1_nonneg D
  have h3 : (1 : ℝ) ≤ D.shape.ϱ * Fintype.card D.shape.κ := by nlinarith
  unfold RwF
  nlinarith

lemma RwF_pos (hD : D.profile = .strip34) : 0 < RwF D := by linarith [two_le_RwF hD]

lemma RwF_le : RwF D ≤ (NhatN D : ℝ) * (bR D + R1 D) := by
  have h : (2 * (D.shape.ϱ * Fintype.card D.shape.κ : ℕ) : ℝ) ≤ (NhatN D : ℝ) := by
    exact_mod_cast two_rk_le_NhatN D
  push_cast at h
  have hb := one_le_bR D
  have hR := R1_nonneg D
  unfold RwF
  nlinarith

lemma RSF_le (hD : D.profile = .strip34) : (1 : ℝ) ≤ RwF D * (bR D + R1 D) := by
  have := two_le_RwF hD
  have hb := one_le_bR D
  have hR := R1_nonneg D
  nlinarith

lemma RwF_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ RwF D := le_rfl

/-- `R_w ≤ ρ³`. -/
lemma RwF_le_ρ_cube : RwF D ≤ ρ D ^ 3 := by
  have hb := thousand_le_b D
  have hN := Nhat_add_one_le_b D
  have hN0 := (Nhat_pos D).le
  have h1 := bR_le D
  have h2 := R1_le D
  have hρ := one_le_ρ D
  have hbρ : D.filling.b ^ 37 ≤ ρ D := b_pow_le_ρ D
  have hb4 : 3 * D.filling.b ^ 3 ≤ D.filling.b ^ 37 := by
    have : D.filling.b ^ 3 * 3 ≤ D.filling.b ^ 3 * D.filling.b ^ 34 :=
      mul_le_mul_of_nonneg_left
        ((by linarith : (3 : ℝ) ≤ D.filling.b).trans (le_self_pow₀ (by linarith) (by norm_num)))
        (by positivity)
    calc 3 * D.filling.b ^ 3 = D.filling.b ^ 3 * 3 := by ring
      _ ≤ D.filling.b ^ 3 * D.filling.b ^ 34 := this
      _ = D.filling.b ^ 37 := by ring
  have hbR0 := (bR_pos D).le
  have hR0 := R1_nonneg D
  calc RwF D ≤ (NhatN D : ℝ) * (bR D + R1 D) := RwF_le
    _ ≤ D.filling.b * (3 * D.filling.b ^ 2 * ρ D ^ 2) := by
        rw [← Nhat_eq]
        refine mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    _ = 3 * D.filling.b ^ 3 * ρ D ^ 2 := by ring
    _ ≤ ρ D * ρ D ^ 2 := by gcongr; exact hb4.trans hbρ
    _ = ρ D ^ 3 := by ring

/-- **Theorem A's `R_w` window**: `(R_w + 2R_cap + 2)² ≤ ρ¹⁰`. -/
lemma hRw_RwF (hD : D.profile = .strip34) : (RwF D + 2 * Rcap D + 2) ^ 2 ≤ ρ D ^ 10 := by
  have hρ := thousand_le_rho (D := D)
  have hw := RwF_le_ρ_cube (D := D)
  have hw0 := (RwF_pos hD).le
  have hc := Rcap_sq_le (D := D)
  have hc0 := Rcap_nonneg (D := D)
  have h3 : (RwF D + 2 * Rcap D + 2) ^ 2 ≤ 3 * (RwF D ^ 2 + 4 * Rcap D ^ 2 + 4) := by
    nlinarith [sq_nonneg (RwF D - 2 * Rcap D), sq_nonneg (RwF D - 2), sq_nonneg (2 * Rcap D - 2)]
  have hw2 : RwF D ^ 2 ≤ ρ D ^ 6 := by
    calc RwF D ^ 2 ≤ (ρ D ^ 3) ^ 2 := pow_le_pow_left₀ hw0 hw 2
      _ = ρ D ^ 6 := by ring
  have h69 : ρ D ^ 6 ≤ ρ D ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h19 : (1 : ℝ) ≤ ρ D ^ 9 := one_le_pow₀ (by linarith)
  have h910 : 27 * ρ D ^ 9 ≤ ρ D ^ 10 := by
    have : ρ D ^ 10 = ρ D * ρ D ^ 9 := by ring
    rw [this]; nlinarith
  linarith

/-- **Theorem A's `R_S` window** at `R_S = 1`: `2ϱ ≤ R_w²`. -/
lemma hRS_RwF (hD : D.profile = .strip34) : 2 * (D.shape.ϱ : ℝ) * 1 ≤ RwF D ^ 2 := by
  have h1 : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast one_le_varrho D hD
  have h2 : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
  have hb := one_le_bR D
  have hR := R1_nonneg D
  have h3 : 2 * (D.shape.ϱ : ℝ) ≤ RwF D := by
    unfold RwF
    have : (D.shape.ϱ : ℝ) ≤ D.shape.ϱ * Fintype.card D.shape.κ := by nlinarith
    nlinarith
  have := two_le_RwF hD
  nlinarith

end Radii

variable {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-! ### Field 5: `det(1 + Q_j)` on the net at `capExp86` (the 200 route) -/

/-- `det(1 + 2P′) ≤ 3^ϱ·det P′` for `1 ≤ P′`. -/
lemma det_one_add_two_smul_le {m : ℕ} {P' : Matrix (Fin m) (Fin m) ℂ} (h1 : 1 ≤ P') :
    (1 + (2 : ℂ) • P').det.re ≤ 3 ^ m * P'.det.re := by
  have hP : (P' - 1).PosSemidef := Matrix.le_iff.1 h1
  have hP' : P'.PosSemidef := by
    have := PosSemidef.one.add hP
    rwa [add_sub_cancel] at this
  have h0 : (1 + (2 : ℂ) • P').PosSemidef := PosSemidef.one.add (hP'.smul (by norm_num))
  have hle : 1 + (2 : ℂ) • P' ≤ (3 : ℂ) • P' := by
    rw [Matrix.le_iff]
    have e : (3 : ℂ) • P' - (1 + (2 : ℂ) • P') = P' - 1 := by module
    rw [e]; exact hP
  have hd := (Complex.le_def.1 (PosSemidef.det_le_det h0 hle)).1
  rw [det_smul, Fintype.card_fin] at hd
  have e2 : ((3 : ℂ) ^ m * P'.det).re = 3 ^ m * P'.det.re := by
    rw [show (3 : ℂ) ^ m = ((3 ^ m : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rwa [e2] at hd

/-- **Field 5** (`hdet`, 200 route): `det(1 + Q_j) ≤ T⁶ρ^{87ϱ+56}` on the net at `capExp86`. -/
theorem hdet_capE86 (hT : 1 ≤ T D γ) (j : Fin (capNet86 hT).card) :
    (1 + netQ (capE86 hT) j).det.re ≤ T D γ ^ 6 * ρ D ^ (87 * D.shape.ϱ + 56) := by
  have hN := capNet86_net hT
  have hmem := (capE86 hT j).2
  have h1 := hN.one_le _ hmem
  have hdet := hN.det_le _ hmem
  rw [Real.exp_log (lt_of_lt_of_le one_pos (one_le_capExp86 hT)), capExp86_eq] at hdet
  have hρ := thousand_le_rho (D := D)
  have hT0 : (0 : ℝ) ≤ T D γ := by linarith
  refine (det_one_add_two_smul_le h1).trans ?_
  have h3 : (3 : ℝ) ^ D.shape.ϱ ≤ ρ D ^ D.shape.ϱ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hr0 : (0 : ℝ) ≤ T D γ ^ 6 * ρ D ^ (86 * D.shape.ϱ + 56) := by positivity
  calc (3 : ℝ) ^ D.shape.ϱ * ((capE86 hT j : Mϱ)).det.re
      ≤ (3 : ℝ) ^ D.shape.ϱ * (T D γ ^ 6 * ρ D ^ (86 * D.shape.ϱ + 56)) :=
        mul_le_mul_of_nonneg_left hdet (by positivity)
    _ ≤ ρ D ^ D.shape.ϱ * (T D γ ^ 6 * ρ D ^ (86 * D.shape.ϱ + 56)) :=
        mul_le_mul_of_nonneg_right h3 hr0
    _ = T D γ ^ 6 * ρ D ^ (87 * D.shape.ϱ + 56) := by ring

lemma heT_six : 2 * n D * 6 ≤ 1000 * n D := by omega

lemma heρ_87 : 2 * n D * (87 * D.shape.ϱ + 56) ≤ 200 * n D ^ 2 := by
  rw [n_eq]; nlinarith

/-! ### Field 4: the cell matrix -/

/-- **Field 4** (`hZ`): `‖Z_j‖ ≤ 2Tρ^{4n}` for the net cells. -/
theorem hZ_netCell' (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {K : ℝ}
    {N : Finset Mϱ} (hN : LoewnerNet D.shape.ϱ K N) (e : Fin N.card ≃ N)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    {S : Set D.shape.UnipotentParams} (hSc : IsCompact S) (hS0 : volume S ≠ 0) (KB : ℝ)
    (hKn : ∀ ω ∈ twistBase (kTw B) (S),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (j : Fin N.card) :
    ‖(netCell' B hB hN e hent hSc hS0 KB hKn j).Z‖ ≤ 2 * (T D γ * ρ D ^ (4 * n D)) := by
  have h := (isBoundedInCell_gs B hB (netU hN e j) (netU_unitary hN e j) hent).norm_le
  have h0 : 0 ≤ T D γ * ρ D ^ (4 * n D) := (norm_nonneg _).trans h
  exact h.trans (by linarith)

end New.Strip34.Cover
