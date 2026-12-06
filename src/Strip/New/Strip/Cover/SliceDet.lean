module

public import Strip.New.Strip.Cover.SliceLeviS

set_option autoImplicit false

/-! # Cover (part 8): Theorem 2.5 (3), the type of the own Levi ball

Cor 2.3 (last line). On a slice point of `γ_Z`
put `D = βΦ_E` (`β = 𝔉(u h γ_Z z)`), `P = DᴴD` (`typeP` of `LZ = [D | βζ]`).

* `prod_le_mean_pow`, **`det_one_add_le_amgm`**: `det(1 + H) ≤ (1 + tr H/ϱ)^ϱ` (AM–GM on eigenvalues).
* **`typeP_bounds`** (matrix form): for `M = [D | c]` with `|c|² ≤ ρ⁴`, `|D|_F² ≤ ϱρ⁴`, `det M ≠ 0`:
  `det P ≥ |det M|²/ρ⁴` (Schur complement, `normSq_det_le_tallBlock`), `det(1 + P) ≤ (1 + ρ⁴)^ϱ`,
  `det(1 + P⁻¹) ≤ (1 + ρ⁴)^ϱ ρ⁴/|det M|²`.
* **`exists_levi_det`**: on a slice point of `γ_Z`, `LZ = [D | βζ]` (`L = L_u`, `det L = 1`), so the
  three bounds hold with `|det M| = |det Z|`.
-/

@[expose] public section

noncomputable section
open Matrix Fin Matrix.Norms.L2Operator
open scoped ComplexOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {𝔰 : Shape}

/-! ### AM–GM -/

/-- **AM–GM**: `∏ x_i ≤ (∑ x_i / ϱ)^ϱ` for `x ≥ 0`. -/
theorem prod_le_mean_pow {ϱ : ℕ} (x : Fin ϱ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∏ i, x i ≤ ((∑ i, x i) / ϱ) ^ ϱ := by
  rcases Nat.eq_zero_or_pos ϱ with rfl | hϱ
  · simp [Fin.prod_univ_zero]
  have hϱ' : (0 : ℝ) < ϱ := by exact_mod_cast hϱ
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 / ϱ : ℝ)) x
    (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => hx i)
  have e : ∏ i, x i = (∏ i, x i ^ (1 / ϱ : ℝ)) ^ ϱ := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i), one_div_mul_cancel hϱ'.ne', Real.rpow_one]
  rw [e]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i) _) ?_ ϱ
  refine h.trans (le_of_eq ?_)
  rw [← Finset.mul_sum]; ring

/-- **AM–GM for determinants**: `det(1 + H) ≤ (1 + tr H/ϱ)^ϱ` for `H ≥ 0`. -/
theorem det_one_add_le_amgm {ϱ : ℕ} {H : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hH : H.PosSemidef) :
    (1 + H).det.re ≤ (1 + H.trace.re / ϱ) ^ ϱ := by
  rcases Nat.eq_zero_or_pos ϱ with rfl | hϱ
  · simp [Matrix.det_fin_zero]
  have hϱ' : (0 : ℝ) < ϱ := by exact_mod_cast hϱ
  have h1 : (1 + H).PosSemidef := Matrix.PosSemidef.one.add hH
  have htr := h1.1.trace_eq_sum_eigenvalues
  rw [h1.1.det_eq_prod_eigenvalues]
  rw [Matrix.trace_add, Matrix.trace_one] at htr
  have htr' : ∑ i, h1.1.eigenvalues i = ϱ + H.trace.re := by
    have := congrArg Complex.re htr
    simp only [Complex.add_re, Fintype.card_fin, Complex.natCast_re] at this
    rw [this]; simp [← Complex.ofReal_sum]
  simp only [← RCLike.ofReal_prod]
  refine (prod_le_mean_pow _ h1.eigenvalues_nonneg).trans (le_of_eq ?_)
  rw [htr']; congr 1; field_simp

/-! ### The matrix form -/

/-- `Re tr(DᴴD) = |D|_F²`. -/
theorem trace_conjTranspose_mul_self_re {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (D : Matrix m p ℂ) : (Dᴴ * D).trace.re = frob2 D := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, frob2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- **Theorem 2.5 (3), matrix form.** For `M = [D | c]` (`D` = first `ϱ` columns) with
`|c|² ≤ ρ⁴`, `|D|_F² ≤ ϱρ⁴` and `det M ≠ 0`, `P = DᴴD` (`typeP M`) has
`det P ≥ |det M|²/ρ⁴`, `det(1 + P) ≤ (1 + ρ⁴)^ϱ` and `det(1 + P⁻¹) ≤ (1 + ρ⁴)^ϱ ρ⁴/|det M|²`. -/
theorem typeP_bounds {ϱ : ℕ} (M : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) {ρ' : ℝ} (hρ : 0 < ρ')
    (hdet : M.det ≠ 0) (hc : ∑ i, ‖M i (last ϱ)‖ ^ 2 ≤ ρ' ^ 4)
    (hD : frob2 (M.submatrix id castSucc) ≤ ϱ * ρ' ^ 4) :
    ‖M.det‖ ^ 2 / ρ' ^ 4 ≤ ((M.submatrix id castSucc)ᴴ * M.submatrix id castSucc).det.re ∧
      (1 + (M.submatrix id castSucc)ᴴ * M.submatrix id castSucc).det.re ≤ (1 + ρ' ^ 4) ^ ϱ ∧
      (1 + ((M.submatrix id castSucc)ᴴ * M.submatrix id castSucc)⁻¹).det.re ≤
        (1 + ρ' ^ 4) ^ ϱ * ρ' ^ 4 / ‖M.det‖ ^ 2 := by
  set D := M.submatrix id castSucc
  set P := Dᴴ * D
  have hPsd : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self D
  have hρ4 : 0 < ρ' ^ 4 := by positivity
  have hd2 : 0 < ‖M.det‖ ^ 2 := by positivity
  have hP0 : 0 ≤ P.det.re := Complex.nonneg_iff.1 hPsd.det_nonneg |>.1
  -- (a) Schur complement
  have ha : ‖M.det‖ ^ 2 / ρ' ^ 4 ≤ P.det.re := by
    have h := normSq_det_le_tallBlock M
    rw [div_le_iff₀ hρ4]
    exact h.trans (mul_le_mul_of_nonneg_left hc hP0)
  -- (b) AM–GM
  have hb : (1 + P).det.re ≤ (1 + ρ' ^ 4) ^ ϱ := by
    refine (det_one_add_le_amgm hPsd).trans (pow_le_pow_left₀ ?_ ?_ ϱ)
    · have := (Matrix.PosSemidef.trace_nonneg hPsd)
      have h0 : 0 ≤ P.trace.re := (Complex.nonneg_iff.1 this).1
      positivity
    · rw [trace_conjTranspose_mul_self_re]
      rcases Nat.eq_zero_or_pos ϱ with h0 | hϱ
      · subst h0; simp; positivity
      have hϱ' : (0 : ℝ) < ϱ := by exact_mod_cast hϱ
      have : frob2 D / ϱ ≤ ρ' ^ 4 := by rw [div_le_iff₀ hϱ']; linarith
      linarith
  refine ⟨ha, hb, ?_⟩
  -- (c) `det(1 + P⁻¹) = det(1 + P)/det P`
  have hdP : 0 < P.det.re := lt_of_lt_of_le (by positivity) ha
  have hPne : P.det ≠ 0 := fun h => by simp [h] at hdP
  have hU : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hPne)
  have e : 1 + P⁻¹ = P⁻¹ * (1 + P) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU),
      add_comm]
  have hPreal : P.det = (P.det.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 hPsd.det_nonneg).2.symm)
  rw [e, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hPreal,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have h2 : (P.det.re)⁻¹ ≤ ρ' ^ 4 / ‖M.det‖ ^ 2 := by
    rw [inv_le_comm₀ hdP (by positivity), inv_div]; exact ha
  have h3 : 0 ≤ (1 + P).det.re :=
    (Complex.nonneg_iff.1 (Matrix.PosSemidef.one.add hPsd).det_nonneg).1
  calc (P.det.re)⁻¹ * (1 + P).det.re ≤ ρ' ^ 4 / ‖M.det‖ ^ 2 * (1 + ρ' ^ 4) ^ ϱ :=
        mul_le_mul h2 hb h3 (by positivity)
    _ = _ := by ring

/-! ### On the slice -/

lemma frameCols_castSucc (i : 𝔰.BesselIndex) (a : Fin 𝔰.ϱ) :
    𝔰.frameCols i (castSucc a) = 𝔰.isotropicCols i a := by
  show (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i (𝔰.besselFrame (castSucc a)) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i (Sum.inl a)
  rw [besselFrame_castSucc]

lemma frameCols_last (i : 𝔰.BesselIndex) : 𝔰.frameCols i (last 𝔰.ϱ) = 𝔰.zCol i () := by
  show (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i (𝔰.besselFrame (last 𝔰.ϱ)) = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i 𝔰.z
  rw [show (last 𝔰.ϱ) = 𝔰.top from rfl, besselFrame_top]

/-- `|Φ_E(z)|_F² = ∑_{a<ϱ} |z⁻¹e_a|²`. -/
lemma frob2_phiE (z : 𝔰.G₁) : frob2 (phiE z) = ∑ a : Fin 𝔰.ϱ, ‖frameVector z (castSucc a)‖ ^ 2 := by
  rw [frob2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [phiE, frameVector, besselFrame_castSucc, inclMatrix, Matrix.mul_apply, Matrix.one_apply]

/-- `|ζ(z)|_F² = |z⁻¹z|²`. -/
lemma frob2_zeta (z : 𝔰.G₁) : frob2 (zeta z) = ‖frameVector z 𝔰.top‖ ^ 2 := by
  rw [frob2, Finset.sum_comm, EuclideanSpace.norm_sq_eq]
  simp [zeta, frameVector, besselFrame_top, inclMatrix, Matrix.mul_apply, Matrix.one_apply]

/-- `𝔉(b) z⁻¹F = [βΦ_E | βζ]` as a tall block matrix. -/
def levM (β : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) (z : 𝔰.G₁) :
    Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ :=
  β * ((z⁻¹).val.val * 𝔰.frameCols)

lemma levM_submatrix (β : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) (z : 𝔰.G₁) :
    (levM β z).submatrix id castSucc = β * phiE z := by
  ext i a
  simp only [levM, phiE, submatrix_apply, id, Matrix.mul_apply]
  simp [frameCols_castSucc]

lemma levM_last (β : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) (z : 𝔰.G₁) (i : Fin (𝔰.ϱ + 1)) :
    levM β z i (last 𝔰.ϱ) = (β * zeta z) i () := by
  simp only [levM, zeta, Matrix.mul_apply]
  simp [frameCols_last]

/-- **Theorem 2.5 (3), export.** Every slice point of `γ_Z` has `u ∈ besselU`, `h ∈ besselH`
with `β = 𝔉(u h γ_Z z)`, `‖β‖ < ρ`, and `D = βΦ_E` satisfies `det(DᴴD) ≥ |det Z|²/ρ⁴`,
`det(1 + DᴴD) ≤ (1 + ρ⁴)^ϱ` and `det(1 + (DᴴD)⁻¹) ≤ (1 + ρ⁴)^ϱ ρ⁴/|det Z|²`; with `D𝒴 = Y″`,
`‖Y″‖ ≤ 3ρ²`, `‖D𝒮Dᴴ‖ ≤ 9ρ⁴` (`exists_levi`). -/
theorem exists_levi_det {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {z : 𝔰.G₁} {ρ' : ℝ}
    (hρ : 1 ≤ ρ') (hz : z ∈ frameBox ρ') (hlen : besselLength (gramSection Z * z) ≤ ρ') :
    ∃ u : 𝔰.G₁, u ∈ besselU ∧ ∃ k : 𝔰.G₁, k ∈ besselH ∧
      ‖fRows (u * k * (gramSection Z * z))‖ < ρ' ∧
      ‖fRows (u * k * (gramSection Z * z)) * phiE z * canonY z‖ ≤ 3 * ρ' ^ 2 ∧
      ‖fRows (u * k * (gramSection Z * z)) * phiE z * canonS z *
        (fRows (u * k * (gramSection Z * z)) * phiE z)ᴴ‖ ≤ 9 * ρ' ^ 4 ∧
      ‖Z.det‖ ^ 2 / ρ' ^ 4 ≤ ((fRows (u * k * (gramSection Z * z)) * phiE z)ᴴ *
        (fRows (u * k * (gramSection Z * z)) * phiE z)).det.re ∧
      (1 + (fRows (u * k * (gramSection Z * z)) * phiE z)ᴴ *
        (fRows (u * k * (gramSection Z * z)) * phiE z)).det.re ≤ (1 + ρ' ^ 4) ^ 𝔰.ϱ ∧
      (1 + ((fRows (u * k * (gramSection Z * z)) * phiE z)ᴴ *
        (fRows (u * k * (gramSection Z * z)) * phiE z))⁻¹).det.re ≤
        (1 + ρ' ^ 4) ^ 𝔰.ϱ * ρ' ^ 4 / ‖Z.det‖ ^ 2 := by
  obtain ⟨u, hu, k, hk, hβ, -, hY, hYn, hS⟩ := exists_levi hZ hρ hz hlen
  set β := fRows (u * k * (gramSection Z * z))
  refine ⟨u, hu, k, hk, hβ, hY ▸ hYn, hS, ?_⟩
  have hρ0 : 0 < ρ' := by linarith
  -- `levM β z = L_u⁻ᴴ Z`
  have hM : levM β z = ((frameMatrix u)ᴴ)⁻¹ * Z := by
    have e1 : β = fRows (u * k * gramSection Z) * z.val.val := by
      simp only [β]
      rw [show u * k * (gramSection Z * z) = u * k * gramSection Z * z by simp only [mul_assoc],
        fRows_mul]
    have hzz : z.val.val * (z⁻¹).val.val = 1 := val_mul_val_inv z
    rw [levM, e1, Matrix.mul_assoc, ← Matrix.mul_assoc z.val.val, hzz, Matrix.one_mul,
      fRows_mul_frameCols, ← fRows_mul_frameCols, fRows_besselU_mul_H hu hk, Matrix.mul_assoc,
      fRows_mul_frameCols, realFrameGram_gramSection hZ]
  have hdetL : (((frameMatrix u)ᴴ)⁻¹).det = 1 := by
    rw [det_nonsing_inv, det_conjTranspose, det_frameMatrix hu, star_one]; simp
  have hdet : (levM β z).det = Z.det := by rw [hM, det_mul, hdetL, one_mul]
  have hZd : Z.det ≠ 0 := det_ne_zero_of_mem_openCell hZ
  -- the column bounds
  have hβ2 : ‖β‖ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ.le 2
  have hc : ∑ i, ‖levM β z i (last 𝔰.ϱ)‖ ^ 2 ≤ ρ' ^ 4 := by
    have e : ∑ i, ‖levM β z i (last 𝔰.ϱ)‖ ^ 2 = frob2 (β * zeta z) := by
      simp [frob2, levM_last]
    rw [e]
    refine (frob2_mul_le _ _).trans ?_
    rw [frob2_zeta]
    have h1 : ‖frameVector z 𝔰.top‖ ^ 2 ≤ ρ' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz _) 2
    calc ‖β‖ ^ 2 * ‖frameVector z 𝔰.top‖ ^ 2 ≤ ρ' ^ 2 * ρ' ^ 2 :=
          mul_le_mul hβ2 h1 (by positivity) (by positivity)
      _ = ρ' ^ 4 := by ring
  have hD : frob2 ((levM β z).submatrix id castSucc) ≤ 𝔰.ϱ * ρ' ^ 4 := by
    rw [levM_submatrix]
    refine (frob2_mul_le _ _).trans ?_
    rw [frob2_phiE]
    have h1 : ∑ a : Fin 𝔰.ϱ, ‖frameVector z (castSucc a)‖ ^ 2 ≤ 𝔰.ϱ * ρ' ^ 2 := by
      calc _ ≤ ∑ _a : Fin 𝔰.ϱ, ρ' ^ 2 :=
            Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hz _) 2
        _ = _ := by simp
    calc ‖β‖ ^ 2 * _ ≤ ρ' ^ 2 * (𝔰.ϱ * ρ' ^ 2) :=
          mul_le_mul hβ2 h1 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = _ := by ring
  have h := typeP_bounds (levM β z) hρ0 (hdet ▸ hZd) hc hD
  rw [levM_submatrix, hdet] at h
  exact h

end New.Strip34.Cover
