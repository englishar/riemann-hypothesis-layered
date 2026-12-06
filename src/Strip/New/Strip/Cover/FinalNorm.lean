module

public import Strip.New.Strip.Cover.FinalTube

set_option autoImplicit false

/-! # Final integration: fields 2 and 3 of `SplitInputs`

* `rho_pow_le_T`: `ρ^{7n} ≤ T` on a slice base with `d_a ≤ √n ρ²` (so `ρ`-powers are `T`-powers);
* `frobSq_Qk_inv_le`: `‖Q_k⁻¹‖_F² ≤ Tρ^{8n}` for the ofK chart;
* **`chartK_le_X`** (field 2): `chartK ≤ Tρ^{8n+6}`;
* `norm_unipotentOf_le_of_coords`, `norm_add_one_le_of_dualGram`: the two norm bounds;
* **`norm_region_le`** (field 3): `5·chartK·‖z‖ ≤ T⁹` on the cut class region.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar

section Generic

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-- `‖u(q)‖ ≤ 1 + 2ar + (3/2)a²r²` from the chart coordinates `‖αq.1‖ ≤ r`, `‖αSαᴴ‖ ≤ r²`,
`a = ‖α⁻¹‖`. -/
theorem norm_unipotentOf_le_of_coords (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) {r : ℝ}
    (h1 : ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * q.1‖ ≤ r)
    (h2 : ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * skewOfReal q.2 *
      (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ‖ ≤ r ^ 2) :
    ‖((unipotentOf q : 𝔰.G₁) : 𝕄)‖ ≤
      1 + 2 * (‖((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)‖ * r) +
        3 / 2 * (‖((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)‖ * r) ^ 2 := by
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  set B := ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  have hBA : B * A = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hBA' : Aᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, hBA, conjTranspose_one]
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hB0 := norm_nonneg B
  have e1 : q.1 = B * (A * q.1) := by rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  have e2 : skewOfReal q.2 = B * (A * skewOfReal q.2 * Aᴴ) * Bᴴ := by
    simp only [← Matrix.mul_assoc, hBA, Matrix.one_mul]
    rw [Matrix.mul_assoc, hBA', Matrix.mul_one]
  have n1 : ‖q.1‖ ≤ ‖B‖ * r := by
    rw [e1]; exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left h1 hB0)
  have n2 : ‖skewOfReal q.2‖ ≤ (‖B‖ * r) ^ 2 := by
    rw [e2]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    have := (l2_opNorm_mul B (A * skewOfReal q.2 * Aᴴ)).trans
      (mul_le_mul_of_nonneg_left h2 hB0)
    calc ‖B * (A * skewOfReal q.2 * Aᴴ)‖ * ‖B‖ ≤ ‖B‖ * r ^ 2 * ‖B‖ :=
          mul_le_mul_of_nonneg_right this hB0
      _ = (‖B‖ * r) ^ 2 := by ring
  have n3 : ‖unipotentH q‖ ≤ 3 / 2 * (‖B‖ * r) ^ 2 := by
    unfold unipotentH
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖(2⁻¹ : ℂ) • (q.1 * q.1ᴴ)‖ ≤ 2⁻¹ * (‖B‖ * r) ^ 2 := by
      rw [norm_smul]
      have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine (l2_opNorm_mul _ _).trans ?_
      rw [l2_opNorm_conjTranspose, sq]
      exact mul_le_mul n1 n1 (norm_nonneg _) (by positivity)
    linarith
  have := norm_unipotentOf_le' q
  linarith

/-- **`‖g‖ + 1 ≤ 8n·M`** for `g ∈ frameBox M` with `det P(g) ≤ M²`. -/
theorem norm_add_one_le_of_dualGram {g : 𝔰.G₁} {M : ℝ} (hM : 1 ≤ M) (hbox : g ∈ frameBox M)
    (hdet : (dualGram g).det.re ≤ M ^ 2) :
    ‖((g : 𝔰.G₁) : 𝕄)‖ + 1 ≤ 8 * (𝔰.ϱ + 1) * M := by
  refine New.norm_add_one_le_of_mem_frameBox g hbox hM fun a ↦ ?_
  have hpsd : ((dualFrame g)ᴴ * dualFrame g).PosSemidef := posSemidef_conjTranspose_mul_self _
  have htr := one_add_trace_le_det hpsd
  have hfs : frobSq (dualFrame g)ᴴ = ((dualFrame g)ᴴ * dualFrame g).trace.re := by
    rw [frobSq_eq_trace, conjTranspose_conjTranspose]
  have hcol : ‖(WithLp.toLp 2 fun i : 𝔰.BesselIndex ↦ g⁻¹.val i (eStar a) :
      EuclideanSpace ℂ 𝔰.BesselIndex)‖ ^ 2 ≤ frobSq (dualFrame g)ᴴ := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold frobSq
    have e : ∀ i : 𝔰.BesselIndex, ‖g⁻¹.val i (eStar a)‖ ^ 2 = ‖(dualFrame g)ᴴ a i‖ ^ 2 := by
      intro i
      simp [dualFrame, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
    simp only [e]
    exact Finset.single_le_sum (f := fun a' ↦ ∑ i, ‖(dualFrame g)ᴴ a' i‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have h2 : ‖(WithLp.toLp 2 fun i : 𝔰.BesselIndex ↦ g⁻¹.val i (eStar a) :
      EuclideanSpace ℂ 𝔰.BesselIndex)‖ ^ 2 ≤ M ^ 2 := by
    unfold dualGram at hdet
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h2

end Generic

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-- **`ρ^{7n} ≤ T`** on a slice base with Gram–Schmidt lengths `d_a ≤ √n ρ²`. -/
theorem rho_pow_le_T (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2) :
    ρ D ^ (7 * n D) ≤ T D γ := by
  have hγ : realFrameGram γ ∈ D.shape.openCell := hB ▸ B.hZ
  have hγ0 : 0 < gramDiscReal (realFrameGram γ) := mem_openCell_iff.1 hγ
  have hdet := (mem_openCell.1 B.hZ).1
  have hg := gramDiscReal_eq_norm_det_sq_mul hdet
  have hν1 : oneSubNormSqInvCorner B.Z ≤ 1 := by
    unfold oneSubNormSqInvCorner; nlinarith [norm_nonneg (invCorner B.Z)]
  have hle : gramDiscReal B.Z ≤ ‖B.Z.det‖ ^ 2 := by
    rw [hg]; exact mul_le_of_le_one_right (by positivity) hν1
  have hρ1 := one_le_ρ D
  have hρ0 : (0 : ℝ) ≤ ρ D := by linarith
  have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hnρ : (n D : ℝ) ≤ ρ D := by nlinarith [n_sq_le_ρ (D := D)]
  have hprod : ‖B.Z.det‖ ≤ (√(n D : ℝ) * ρ D ^ 2) ^ n D := by
    rw [← prod_baseA_eq B.hZ]
    calc ∏ j, baseA B.Z j ≤ ∏ _j : Fin (D.shape.ϱ + 1), (√(n D : ℝ) * ρ D ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (baseA_pos B.hZ j).le) fun j _ ↦ hent j
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsq : ‖B.Z.det‖ ^ 2 ≤ ρ D ^ (5 * n D) := by
    calc ‖B.Z.det‖ ^ 2 ≤ ((√(n D : ℝ) * ρ D ^ 2) ^ n D) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hprod 2
      _ = ((n D : ℝ) * ρ D ^ 4) ^ n D := by
          rw [← pow_mul, mul_comm (n D) 2, pow_mul, mul_pow, Real.sq_sqrt hn0]; ring_nf
      _ ≤ (ρ D * ρ D ^ 4) ^ n D := pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hnρ (by positivity)) _
      _ = ρ D ^ (5 * n D) := by rw [← pow_succ', ← pow_mul]
  unfold T
  rw [le_div_iff₀ hγ0, ← hB]
  calc ρ D ^ (7 * n D) * gramDiscReal B.Z ≤ ρ D ^ (7 * n D) * ρ D ^ (5 * n D) :=
        mul_le_mul_of_nonneg_left (hle.trans hsq) (by positivity)
    _ = ρ D ^ (12 * n D) := by rw [← pow_add]; ring_nf

/-- **`‖Q_k⁻¹‖_F² ≤ Tρ^{8n}`** for the ofK chart `Q_k = P_Λ^{1/2}` on a box. -/
theorem frobSq_Qk_inv_le (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) :
    frobSq (Qk b x)⁻¹ ≤ T D γ * ρ D ^ (8 * (D.shape.ϱ + 1)) := by
  have hH : (Qk b x)ᴴ = Qk b x := (Qk_posSemidef b x).isHermitian.eq
  have e : (Qk b x)⁻¹ * ((Qk b x)⁻¹)ᴴ = (Pk b x)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hH, ← Matrix.mul_inv_rev, Qk_mul_self]
  rw [frobSq_eq_trace, e]
  have hpsd : ((Pk b x)⁻¹).PosSemidef := (Pk_posDef b x).inv.posSemidef
  have h1 := one_add_trace_le_det hpsd
  have h2 := det_one_add_Qinv_le_rho b k hx
  rw [Qinv_gram] at h2
  linarith

/-! ### Field 2: `chartK` -/

/-- `chartK` in terms of `s = √(frobSq Q⁻¹)` (the Frobenius norm of `Q⁻¹`). -/
lemma chartK_eq_sqrt (Q : Mϱ) (Rw RS : ℝ) :
    chartK Q Rw RS = 1 + 2 * (√(frobSq Q⁻¹) * Rw) +
      (√(frobSq Q⁻¹) ^ 2 * (2 * D.shape.ϱ * RS) + (√(frobSq Q⁻¹) * Rw) ^ 2 / 2) := by
  unfold chartK chartRw chartRS
  rw [frob_norm_eq]

/-- Numeric core of fields 2 and 3: `1 + 2sR + s²·2ϱ + (sR)²/2 ≤ X(2 + 2ϱ + (3/2)R²)`. -/
lemma chart_num {s R X e : ℝ} (_hs : 0 ≤ s) (hX : s ^ 2 ≤ X) (hX1 : 1 ≤ X) (he : 0 ≤ e) :
    1 + 2 * (s * R) + (s ^ 2 * e + (s * R) ^ 2 / 2) ≤ X * (2 + e + 3 / 2 * R ^ 2) := by
  have h1 : 2 * (s * R) ≤ 1 + (s * R) ^ 2 := by nlinarith [sq_nonneg (s * R - 1)]
  have h2 : (s * R) ^ 2 = s ^ 2 * R ^ 2 := by ring
  have h3 : s ^ 2 * R ^ 2 ≤ X * R ^ 2 := mul_le_mul_of_nonneg_right hX (sq_nonneg _)
  have h4 : s ^ 2 * e ≤ X * e := mul_le_mul_of_nonneg_right hX he
  nlinarith

variable (D) in
lemma RwF_sq_le (hD : D.profile = .strip34) : RwF D ^ 2 ≤ ρ D ^ 5 := by
  have h := hR5_RwF hD
  have h0 := (RwF_pos hD).le
  have ha : 0 ≤ √(D.shape.ϱ : ℝ) * Rcap D :=
    mul_nonneg (Real.sqrt_nonneg _) (Rcap_nonneg (D := D))
  exact (pow_le_pow_left₀ h0 (by linarith) 2).trans h

lemma two_varrho_le_ρ : 2 + 2 * (D.shape.ϱ : ℝ) ≤ ρ D := by
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hϱ : (D.shape.ϱ : ℝ) ≤ n D := by rw [n_eq]; push_cast; linarith
  nlinarith [n_sq_le_ρ (D := D)]

variable {hD : D.profile = .strip34} {B : SliceBase D γ} {hB : B.Z = realFrameGram γ}
  {k : CellClassIdxP (cK hD B hB)}

/-- `‖Q_k⁻¹‖_F² ≤ Tρ^{8n}` for the class chart. -/
lemma frobSq_qK_inv_le (hD : D.profile = .strip34) (B : SliceBase D γ)
    (hB : B.Z = realFrameGram γ) (k : CellClassIdxP (cK hD B hB)) :
    frobSq (qK hD B hB k)⁻¹ ≤ T D (gramSection (gsMat B.Z)) * ρ D ^ (8 * n D) :=
  frobSq_Qk_inv_le (B.canonZ0 hB) k.1.1
    (pieceSet_subset_box (B.canonZ0 hB) k.1.1 _ (centreP_mem (B.canonZ0 hB) k.1.1 k.1.2))

/-- `chartK ≤ Tρ^{8n+6}` at `R_w = RwF`, `R_S = 1`. -/
theorem chartK_le_X (hD : D.profile = .strip34) (B : SliceBase D γ)
    (hB : B.Z = realFrameGram γ) (k : CellClassIdxP (cK hD B hB)) :
    chartK (qK hD B hB k) (RwF D) 1 ≤
      T D (gramSection (gsMat B.Z)) * ρ D ^ (8 * n D) * ρ D ^ 6 := by
  have hQ := frobSq_qK_inv_le hD B hB k
  have hT := (B.canonZ0 hB).one_le_T
  have hρ := thousand_le_rho (D := D)
  have hX1 : 1 ≤ T D (gramSection (gsMat B.Z)) * ρ D ^ (8 * n D) :=
    one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (by linarith))
  rw [chartK_eq_sqrt]
  have hs := Real.sqrt_nonneg (frobSq (qK hD B hB k)⁻¹)
  have hs2 : √(frobSq (qK hD B hB k)⁻¹) ^ 2 ≤ T D (gramSection (gsMat B.Z)) * ρ D ^ (8 * n D) := by
    rw [Real.sq_sqrt (frobSq_nonneg _)]; exact hQ
  refine (chart_num hs hs2 hX1 (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hw := RwF_sq_le D hD
  have h2 := two_varrho_le_ρ (D := D)
  have h5 : ρ D ≤ ρ D ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have h6 : ρ D ^ 6 = ρ D * ρ D ^ 5 := by ring
  rw [h6]
  nlinarith

/-- `ρ^{7n} ≤ T` at the canonical base. -/
lemma rho_pow_le_T_canon (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2) :
    ρ D ^ (7 * n D) ≤ T D (gramSection (gsMat B.Z)) :=
  rho_pow_le_T (B.canonZ0 hB) (canonZ0_hB B hB) (hent_canonZ0 B hB hent)

/-- **Field 2** (`hK`): `chartK ≤ T⁹ρ^{4n}` at `R_w = RwF`, `R_S = 1`. -/
theorem hK_RwF (hD : D.profile = .strip34) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (k : CellClassIdxP (cK hD B hB)) :
    chartK (qK hD B hB k) (RwF D) 1 ≤
      T D (gramSection (gsMat B.Z)) ^ 9 * ρ D ^ (4 * n D) := by
  refine (chartK_le_X hD B hB k).trans ?_
  have hT := (B.canonZ0 hB).one_le_T
  have h7 := rho_pow_le_T_canon B hB hent
  have hρ := one_le_ρ D
  have hn := two_le_n (D := D) (one_le_varrho D hD)
  set t := T D (gramSection (gsMat B.Z))
  have e : t * ρ D ^ (8 * n D) * ρ D ^ 6 = t * ρ D ^ (4 * n D + 6) * ρ D ^ (4 * n D) := by
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h1 : ρ D ^ (4 * n D + 6) ≤ t := (pow_le_pow_right₀ hρ (by omega)).trans h7
  calc t * ρ D ^ (4 * n D + 6) ≤ t * t := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = t ^ 2 := (sq t).symm
    _ ≤ t ^ 9 := pow_le_pow_right₀ hT (by norm_num)

/-! ### Field 3: the norm of the cut class region -/

/-- Numeric core of `RA_le`. -/
lemma num_RA {t r c u g : ℝ} {N : ℕ} (hN : 2 ≤ N) (hr : 5 ≤ r) (ht : r ^ (7 * N) ≤ t)
    (hc0 : 0 ≤ c) (hu0 : 0 ≤ u) (hg0 : 0 ≤ g)
    (hc : c ≤ t * r ^ (8 * N) * r ^ 6) (hu : u ≤ t * r ^ (8 * N) * r ^ 6)
    (hg : g ≤ t ^ 2 * r ^ (10 * N + 5)) : 5 * (c * (u * g)) ≤ t ^ 9 := by
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have ht0 : 0 ≤ t := (pow_nonneg hr0 _).trans ht
  have h1 : c * (u * g) ≤ (t * r ^ (8 * N) * r ^ 6) * ((t * r ^ (8 * N) * r ^ 6) *
      (t ^ 2 * r ^ (10 * N + 5))) :=
    mul_le_mul hc (mul_le_mul hu hg hg0 (by positivity)) (by positivity) (by positivity)
  have e : (t * r ^ (8 * N) * r ^ 6) * ((t * r ^ (8 * N) * r ^ 6) * (t ^ 2 * r ^ (10 * N + 5))) =
      t ^ 4 * r ^ (26 * N + 17) := by
    have : r ^ (26 * N + 17) = r ^ (8 * N) * r ^ 6 * (r ^ (8 * N) * r ^ 6 * r ^ (10 * N + 5)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [this]; ring
  rw [e] at h1
  calc 5 * (c * (u * g)) ≤ r * (t ^ 4 * r ^ (26 * N + 17)) :=
        mul_le_mul hr h1 (by positivity) hr0
    _ = t ^ 4 * r ^ (26 * N + 18) := by rw [pow_succ r (26 * N + 17)]; ring
    _ ≤ t ^ 4 * r ^ (7 * N * 5) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (by positivity)
    _ = t ^ 4 * (r ^ (7 * N)) ^ 5 := by rw [pow_mul]
    _ ≤ t ^ 4 * t ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 5)
        (by positivity)
    _ = t ^ 9 := by ring

lemma pow13_le_ρ : (2 : ℝ) ^ 13 ≤ ρ D := by
  have hb := thousand_le_b D
  have h1 : D.filling.b ^ 37 ≤ ρ D := b_pow_le_ρ D
  have h2 : D.filling.b ^ 2 ≤ D.filling.b ^ 37 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith

/-- `(2ρ)^{9n+4} ≤ ρ^{10n+4}`. -/
lemma two_rho_pow_le : (2 * ρ D) ^ (9 * n D + 4) ≤ ρ D ^ (10 * n D + 4) := by
  have hρ := one_le_ρ D
  have h13 := pow13_le_ρ (D := D)
  have hn := one_le_n D
  have h2 : (2 : ℝ) ^ (9 * n D + 4) ≤ ρ D ^ n D := by
    calc (2 : ℝ) ^ (9 * n D + 4) ≤ 2 ^ (13 * n D) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (2 ^ 13) ^ n D := by rw [pow_mul]
      _ ≤ ρ D ^ n D := pow_le_pow_left₀ (by norm_num) h13 _
  calc (2 * ρ D) ^ (9 * n D + 4) = 2 ^ (9 * n D + 4) * ρ D ^ (9 * n D + 4) := mul_pow _ _ _
    _ ≤ ρ D ^ n D * ρ D ^ (9 * n D + 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ρ D ^ (10 * n D + 4) := by rw [← pow_add]; congr 1; omega

local notation "𝕄D" => Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ

/-- **A slice point of `γ_{Z₀}` at level `ρ + 1` in `frameBox ρ` has `‖g‖ ≤ T²ρ^{10n+5}`.** -/
theorem norm_slice_le (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {g : D.shape.G₁}
    (hbox : g ∈ frameBox (ρ D))
    (hlen : besselLength (gramSection (gsMat B.Z) * g) ≤ ρ D + 1) :
    ‖((g : D.shape.G₁) : 𝕄D)‖ ≤ T D (gramSection (gsMat B.Z)) ^ 2 * ρ D ^ (10 * n D + 5) := by
  have hT := (B.canonZ0 hB).one_le_T
  have hρ := thousand_le_rho (D := D)
  have hnρ := n_sq_le_ρ (D := D)
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hnn : (n D : ℝ) = (D.shape.ϱ : ℝ) + 1 := by rw [n_eq]; push_cast; rfl
  set t := T D (gramSection (gsMat B.Z)) with ht
  set M : ℝ := t ^ 2 * (2 * ρ D) ^ (9 * n D + 4) with hM
  have h2ρ : (1 : ℝ) ≤ 2 * ρ D := by linarith
  have hpow1 : 2 * ρ D ≤ (2 * ρ D) ^ (9 * n D + 4) := le_self_pow₀ h2ρ (by omega)
  have ht2 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ hT
  have hρM : ρ D + 1 ≤ M := by
    have : (2 * ρ D) ^ (9 * n D + 4) ≤ M := le_mul_of_one_le_left (by positivity) ht2
    linarith
  have hM1 : 1 ≤ M := by linarith
  have hboxM : g ∈ frameBox M := fun a ↦ (hbox a).trans (by linarith)
  have hbox1 : g ∈ frameBox (ρ D + 1) := fun a ↦ (hbox a).trans (by linarith)
  have hdet := det_dualGram_le_slice (B.canonZ0 hB).hZ (ρ := ρ D + 1) (T := t)
    (by rw [← hnn]; nlinarith) hT (B.canonZ0 hB).detZ hbox1 hlen
  have hdetM : (dualGram g).det.re ≤ M ^ 2 := by
    refine hdet.trans ?_
    have e : M ^ 2 = t ^ 4 * (2 * ρ D) ^ (18 * (D.shape.ϱ + 1) + 8) := by
      rw [hM, mul_pow, ← pow_mul, ← pow_mul]; congr 2; rw [n_eq]; ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ hT (by norm_num)
    have h4 : (ρ D + 1) ^ (18 * (D.shape.ϱ + 1) + 7) ≤ (2 * ρ D) ^ (18 * (D.shape.ϱ + 1) + 8) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
        (pow_le_pow_right₀ h2ρ (by omega))
    exact mul_le_mul h3 h4 (by positivity) (by positivity)
  have h := norm_add_one_le_of_dualGram hM1 hboxM hdetM
  have h8 : 8 * ((D.shape.ϱ : ℝ) + 1) ≤ ρ D := by rw [← hnn]; nlinarith
  have hM0 : 0 ≤ M := by linarith
  calc ‖((g : D.shape.G₁) : 𝕄D)‖ ≤ 8 * ((D.shape.ϱ : ℝ) + 1) * M := by linarith
    _ ≤ ρ D * M := mul_le_mul_of_nonneg_right h8 hM0
    _ ≤ ρ D * (t ^ 2 * ρ D ^ (10 * n D + 4)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left two_rho_pow_le (by positivity)
    _ = t ^ 2 * ρ D ^ (10 * n D + 5) := by rw [pow_succ (ρ D) (10 * n D + 4)]; ring

/-- **Field 3** (`hΩ`, `RA_le`): `5·chartK·‖z‖ ≤ T⁹` on the cut class region. -/
theorem norm_region_le (hD : D.profile = .strip34) (B : SliceBase D γ)
    (hB : B.Z = realFrameGram γ)
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (k : CellClassIdxP (cK hD B hB)) {z : D.shape.G₁} (hz : z ∈ (wCut hD B hB).region k) :
    5 * (chartK (qK hD B hB k) (RwF D) 1 * ‖((z : D.shape.G₁) : 𝕄D)‖) ≤
      T D (gramSection (gsMat B.Z)) ^ 9 := by
  rw [wCut_region] at hz
  set α := (cK hD B hB).Qgl k.1 with hα
  set σ := skewOf (ofInt (k.2 : CellIdx D → ℤ)) with hσ
  have hcap := (cellRegionSP_capture (cK hD B hB) (fun _ ↦ rfl) k hz.1).2
  rw [Set.mem_ofPred_eq, leviElement_one, inv_one, one_mul, SliceBase.canonZ0_k₀, one_mul] at hcap
  have hz1 : z ∈ shiftedBall α (Rcap D + 1) σ := shiftedBall_mono _ _ (by linarith) hcap
  obtain ⟨hbox, f, hf, hlen, hO⟩ := hz.2
  rw [one_mul] at hO
  have hfz : f * z ∈ shiftedBall α (Rcap D + 1) σ := ⟨hO.1.le, hO.2.le⟩
  obtain ⟨h, q, hfq⟩ := exists_embedH_mul_unipotentOf_inv hf
  have hinv : (unipotentOf q)⁻¹ = unipotentOf (-q) :=
    inv_eq_of_mul_eq_one_right (unipotentOf_mul_neg q)
  have hf' : f = embedH h * unipotentOf (-q) := by rw [hfq, hinv]
  obtain ⟨c1, c2⟩ := fixer_coords_le_of_shiftedBall α σ (-q) h hz1
    (by rw [← mul_assoc, ← hf']; exact hfz)
  -- the two factors
  have hQ := frobSq_qK_inv_le hD B hB k
  have hT := (B.canonZ0 hB).one_le_T
  have hρ := thousand_le_rho (D := D)
  set t := T D (gramSection (gsMat B.Z)) with ht
  have hX1 : 1 ≤ t * ρ D ^ (8 * n D) :=
    one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (by linarith))
  have hαinv : ((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ) = (qK hD B hB k)⁻¹ := by
    rw [Matrix.coe_units_inv]; rfl
  have ha : ‖((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)‖ ≤ √(frobSq (qK hD B hB k)⁻¹) := by
    rw [hαinv]; exact opNorm_le_sqrt_frobSq _
  have ha0 := norm_nonneg ((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)
  have ha2 : ‖((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)‖ ^ 2 ≤ t * ρ D ^ (8 * n D) := by
    calc _ ≤ √(frobSq (qK hD B hB k)⁻¹) ^ 2 := pow_le_pow_left₀ ha0 ha 2
      _ = frobSq (qK hD B hB k)⁻¹ := Real.sq_sqrt (frobSq_nonneg _)
      _ ≤ _ := hQ
  have hu := norm_unipotentOf_le_of_coords α (-q) c1 c2
  have hcap0 := Rcap_nonneg (D := D)
  have hc5 := Rcap_sq_le_five (D := D)
  have hr2 : (2 * (Rcap D + 1)) ^ 2 ≤ 9 * ρ D ^ 5 := by
    have h5 : (1000 : ℝ) ≤ ρ D ^ 5 := hρ.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith [sq_nonneg (Rcap D - 1)]
  have hu' : ‖((unipotentOf (-q) : D.shape.G₁) : 𝕄D)‖ ≤ t * ρ D ^ (8 * n D) * ρ D ^ 6 := by
    refine hu.trans ?_
    have e : 1 + 2 * (‖((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)‖ * (2 * (Rcap D + 1))) +
        3 / 2 * (‖((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)‖ * (2 * (Rcap D + 1))) ^ 2 =
        1 + 2 * (‖((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)‖ * (2 * (Rcap D + 1))) +
        (‖((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)‖ ^ 2 * (2 * (Rcap D + 1)) ^ 2 +
          (‖((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Mϱ)‖ * (2 * (Rcap D + 1))) ^ 2 / 2) := by ring
    rw [e]
    refine (chart_num ha0 ha2 hX1 (sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h6 : ρ D ^ 6 = ρ D * ρ D ^ 5 := by ring
    have h5 : (1 : ℝ) ≤ ρ D ^ 5 := one_le_pow₀ (by linarith)
    rw [h6]
    nlinarith
  have hg := norm_slice_le B hB (g := f * z)
    (fun a ↦ by rw [frameVector_mul_of_mem_besselFixer hf]; exact hbox a) hlen.le
  -- `z = u(−q)⁻¹ · (embedH h)⁻¹ · (f z)`
  have hzd : z = (unipotentOf (-q))⁻¹ * ((embedH h)⁻¹ * (f * z)) := by rw [hf']; group
  have hznorm : ‖((z : D.shape.G₁) : 𝕄D)‖ ≤
      ‖((unipotentOf (-q) : D.shape.G₁) : 𝕄D)‖ * ‖(((f * z : D.shape.G₁)) : 𝕄D)‖ := by
    have hi : IsHermitianInvolution (D.shape.middleGram (1 : ℂ)).splitGram :=
      New.RealPlace.isHermitianInvolution_J₁ (𝔰 := D.shape)
    have n1 : ‖(((unipotentOf (-q))⁻¹ : D.shape.G₁) : 𝕄D)‖ =
        ‖((unipotentOf (-q) : D.shape.G₁) : 𝕄D)‖ := by
      show ‖((unipotentOf (-q))⁻¹ : D.shape.G₁).val.val‖ = _
      rw [U.norm_inv]
    have n2 : ‖(((embedH h)⁻¹ : D.shape.G₁) : 𝕄D)‖ ≤ 1 := by
      have ei : (embedH h)⁻¹ = (embedH h⁻¹ : D.shape.G₁) :=
        (map_inv (toBesselH D.shape (1 : ℂ)) h).symm
      rw [ei]; exact norm_embedH_le_one _
    conv_lhs => rw [hzd]
    simp only [Subgroup.coe_mul, Units.val_mul]
    refine (l2_opNorm_mul _ _).trans ?_
    rw [n1]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (l2_opNorm_mul _ _).trans ?_
    calc _ ≤ 1 * ‖(((f : D.shape.G₁) : 𝕄D)) * ((z : D.shape.G₁) : 𝕄D)‖ :=
          mul_le_mul_of_nonneg_right n2 (norm_nonneg _)
      _ = _ := one_mul _
  have hc := chartK_le_X hD B hB k
  have hc0 := chartK_nonneg (qK hD B hB k) (RwF_pos hD).le zero_le_one
  have h7 := rho_pow_le_T_canon B hB hent
  have hn := two_le_n (D := D) (one_le_varrho D hD)
  have hfin := num_RA hn (by linarith) h7 hc0 (norm_nonneg _) (norm_nonneg _) hc hu' hg
  calc 5 * (chartK (qK hD B hB k) (RwF D) 1 * ‖((z : D.shape.G₁) : 𝕄D)‖)
      ≤ 5 * (chartK (qK hD B hB k) (RwF D) 1 *
          (‖((unipotentOf (-q) : D.shape.G₁) : 𝕄D)‖ * ‖(((f * z : D.shape.G₁)) : 𝕄D)‖)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hznorm hc0) (by norm_num)
    _ ≤ t ^ 9 := hfin

end New.Strip34.Cover
