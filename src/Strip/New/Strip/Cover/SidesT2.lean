module

public import Strip.New.Strip.Cover.CellFields3
public import Strip.New.Strip.Cover.LiftCell2

set_option autoImplicit false

/-! # The last-row sides shrunk for `xη_small`

`cellSidesT` has last-row sides `(16 n P'⁷)⁻¹`, so `η_⊤ = H²P⁴³‖Z‖·2ε_⊥·(8/7)² ≫ 1` and
`LetterData.xη_small` fails. Here the last row is shrunk by an extra weight `W ≥ 1`:

* `cellSidesT2 𝔰 P' W`: `(16 n P'⁷ W)⁻¹` on the last row, `(256 n³ (k+n))⁻¹` elsewhere;
  `h_all`, `h_tight`, `h_last`, `cell` follow by monotonicity from `cellSidesT`
  (`RotCellPre.ofBaseT2`).
* `topW D γ = T⁸⁰ ρ^{184n} b¹⁴`, and `prod_cellSidesT2_le`: `∏ 2/ε ≤ letterBound` still holds
  (the extra `W^{2n}` costs `T^{160n} b^{O(n³)}`).
* `xη_small_cellSidesT2`: with `ε = cellSidesT2 P' (topW D γ)`, `K ≤ T⁹ρ^{4n}`, `P ≤ 4Tρ^{4n}`,
  `‖Z‖ ≤ 2Tρ^{4n}`, `0 ≤ R_A ≤ T⁹`: `N (η_⊤ R_A²)² ≤ 1`.
-/

@[expose] public section

noncomputable section

open Matrix Fintype Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

section SidesT2

variable {𝔰 : Shape}

/-- **The doubly tight sides**: `(16 n P'⁷ W)⁻¹` on the last row, `(256 n³ (k+n))⁻¹` elsewhere. -/
def cellSidesT2 (𝔰 : Shape) (P' W : ℝ) (d : 𝔰.FrameCoord) : ℝ :=
  if lastRow 𝔰 d then (16 * (𝔰.n : ℝ) * P' ^ 7 * W)⁻¹
  else (256 * (𝔰.n : ℝ) ^ 3 * ((𝔰.k : ℝ) + 𝔰.n))⁻¹

lemma cellSidesT2_pos {P' W : ℝ} (hP : 0 < P') (hW : 0 < W) (d : 𝔰.FrameCoord) :
    0 < cellSidesT2 𝔰 P' W d := by
  have := n_pos' (𝔰 := 𝔰)
  have := kn_ge_one (𝔰 := 𝔰)
  unfold cellSidesT2; split_ifs <;> positivity

lemma cellSidesT2_le {P' W : ℝ} (hP : 0 < P') (hW : 1 ≤ W) (d : 𝔰.FrameCoord) :
    cellSidesT2 𝔰 P' W d ≤ cellSidesT 𝔰 P' d := by
  have := n_pos' (𝔰 := 𝔰)
  unfold cellSidesT2 cellSidesT; split_ifs
  · refine inv_anti₀ (by positivity) ?_
    have : 0 < 16 * (𝔰.n : ℝ) * P' ^ 7 := by positivity
    nlinarith
  · exact le_rfl

lemma cellSidesT2_le_one {P' W : ℝ} (hP : 1 ≤ P') (hW : 1 ≤ W) (d : 𝔰.FrameCoord) :
    cellSidesT2 𝔰 P' W d ≤ 1 :=
  (cellSidesT2_le (by linarith) hW d).trans (cellSidesT_le_one hP d)

lemma sum_cellSidesT2_le {P' W : ℝ} (hP : 0 < P') (hW : 1 ≤ W) :
    ∑ d, cellSidesT2 𝔰 P' W d ≤ ∑ d, cellSidesT 𝔰 P' d :=
  Finset.sum_le_sum fun d _ ↦ cellSidesT2_le hP hW d

lemma h_all_cellSidesT2 {P' W : ℝ} (hP : 4 ≤ P') (hn : (𝔰.n : ℝ) ≤ P') (hW : 1 ≤ W) :
    16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, cellSidesT2 𝔰 P' W d ≤ 1 := by
  refine le_trans ?_ (h_all_cellSidesT hP hn)
  have : (0 : ℝ) ≤ 16 * ((𝔰.ϱ : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left (sum_cellSidesT2_le (by linarith) hW) this

lemma h_tight_cellSidesT2 {P' W : ℝ} (hP : 4 ≤ P') (hn : (𝔰.n : ℝ) ≤ P')
    (hk : (𝔰.k : ℝ) + 𝔰.n ≤ P') (hW : 1 ≤ W) :
    22 * (𝔰.n : ℝ) * ((𝔰.k : ℝ) + 𝔰.ϱ) * ∑ d, cellSidesT2 𝔰 P' W d ≤ 1 := by
  refine le_trans ?_ (h_tight_cellSidesT hP hn hk)
  have : (0 : ℝ) ≤ 22 * (𝔰.n : ℝ) * ((𝔰.k : ℝ) + 𝔰.ϱ) := by positivity
  exact mul_le_mul_of_nonneg_left (sum_cellSidesT2_le (by linarith) hW) this

lemma sideTop_cellSidesT2 (P' W : ℝ) : sideTop (cellSidesT2 𝔰 P' W) = (8 * P' ^ 7 * W)⁻¹ := by
  have hn := (n_pos' (𝔰 := 𝔰)).ne'
  unfold sideTop cellSidesT2
  simp only [lastRow, Shape.top, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have e : ((𝔰.ϱ + 1 : ℕ) : ℝ) = 𝔰.n := by simp [Shape.n]
  rw [e]
  field_simp
  ring

lemma sideTop_cellSidesT2_le {P' W : ℝ} (hP : 0 < P') (hW : 1 ≤ W) :
    sideTop (cellSidesT2 𝔰 P' W) ≤ sideTop (cellSides 𝔰 P') := by
  rw [sideTop_cellSidesT2, sideTop_cellSides]
  refine inv_anti₀ (by positivity) ?_
  have : 0 < 8 * P' ^ 7 := by positivity
  nlinarith

lemma sideTop_nonneg' {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d) : 0 ≤ sideTop ε :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (hε _).le (hε _).le

end SidesT2

/-- **The doubly tight standard rotated cell from its base** (`ofBaseT` with `cellSidesT2 P' W`). -/
def RotCellPre.ofBaseT2 {𝔰 : Shape} (a : Fin (𝔰.ϱ + 1) → ℝ) (a_pos : ∀ j, 0 < a j)
    (κm : 𝔰.FrameMatrix) (κm_unitary : κm * κmᴴ = 1) (U₀ : GL (Fin 𝔰.ϱ) ℂ)
    (U₀_unitary : ((U₀ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U₀ = 1)
    (Z₀ : 𝔰.FrameMatrix) (Z_eq : diagonal (fun j ↦ (a j : ℂ)) * κm = Z₀ * leviFrame U₀)
    (𝔅 : Set 𝔰.FixerFactors) (measurableSet_𝔅 : MeasurableSet 𝔅)
    (𝔅_ne_zero : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ 0)
    (𝔅_ne_top : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ ⊤)
    (K : ℝ) (𝔅_norm : ∀ ω ∈ 𝔅,
      ‖((ω.2 : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ K)
    (P' W : ℝ) (hZ : IsBoundedInCell (diagonal (fun j ↦ (a j : ℂ)) * κm) P') (hP : 4 ≤ P')
    (hn : (𝔰.n : ℝ) ≤ P') (hk : (𝔰.k : ℝ) + 𝔰.n ≤ P') (hW : 1 ≤ W)
    (ξ : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ)
    (ξ_ge : ∀ d, ∀ y ∈ boxNbhd (cellSidesT2 𝔰 P' W), ∀ d' c',
      ‖parabLetter (stdα y) (stdβ y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
        (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ ≤ ξ d d' c') :
    RotCellPre 𝔰 :=
  have hP0 : 0 < P' := by linarith
  have hW0 : 0 < W := by linarith
  have hpos := cellSidesT2_pos (𝔰 := 𝔰) hP0 hW0
  have hall := h_all_cellSidesT2 (𝔰 := 𝔰) hP hn hW
  have hside := sideTop_cellSidesT2_le (𝔰 := 𝔰) hP0 hW
  have hs0 := sideTop_nonneg' (𝔰 := 𝔰) hpos
  RotCellPre.stdT a a_pos κm κm_unitary hZ.mem_openCell U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅
    𝔅_ne_zero 𝔅_ne_top K (𝔅_norm_of_unip 𝔅_norm) (cellSidesT2 𝔰 P' W) hpos
    (cellSidesT2_le_one (by linarith) hW) hall (h_tight_cellSidesT2 hP hn hk hW)
    (h_last_of_cell hZ hP0 hpos
      ((mul_le_mul_of_nonneg_right hside (by positivity)).trans (hlast_cellSides hP)))
    (measurable_rotLift_std _ U₀) (2 * P') (by linarith)
    (cell_of_base hZ hP hpos hall
      (lt_of_le_of_lt (by gcongr) (small_cellSides hP hZ.norm_le)))
    ξ ξ_ge

/-! ### Numbers -/

section NumbersT2

variable {P : Parameters} (D : Data P)

/-- **The last-row weight** `W = T⁸⁰ ρ^{184n} b¹⁴`. -/
def topW (γ : D.shape.G₁) : ℝ := T D γ ^ 80 * ρ D ^ (184 * n D) * D.filling.b ^ 14

lemma one_le_topW {γ : D.shape.G₁} (hT : 1 ≤ T D γ) : 1 ≤ topW D γ := by
  unfold topW
  have h1 := one_le_pow₀ (n := 80) hT
  have h2 := one_le_pow₀ (n := 184 * n D) (one_le_ρ D)
  have h3 := one_le_pow₀ (n := 14) (one_le_b D)
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ _ := by gcongr

/-- Generic form of `prod_cellSidesT2_le`. -/
lemma num_prodT2 {t r B P' Y W : ℝ} {N c₂ : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hN : 1 ≤ N) (hrB : r = B ^ (37 * N))
    (h4096 : 4096 * (N : ℝ) ≤ B ^ 2) (hY1 : 1 ≤ Y) (hYB : Y ≤ B ^ 2) (hP : 4 ≤ P')
    (hP' : P' ≤ 2 * t * r ^ (4 * N)) (hc₂ : c₂ ≤ 2 * N ^ 2) (hW1 : 1 ≤ W)
    (hW : W ≤ t ^ 80 * r ^ (184 * N) * B ^ 14) :
    (32 * (N : ℝ) * P' ^ 7 * W) ^ (2 * N) * Y ^ c₂ ≤
      t ^ (1000 * N) * r ^ (100 * N ^ 2) * B ^ (1000000 * N ^ 3) := by
  set X : ℝ := B ^ 2 * t ^ 7 * r ^ (28 * N)
  have hA : 32 * (N : ℝ) * P' ^ 7 ≤ X := by
    have h1 : P' ^ 7 ≤ (2 * t * r ^ (4 * N)) ^ 7 := pow_le_pow_left₀ (by linarith) hP' 7
    have e : (2 * t * r ^ (4 * N)) ^ 7 = 128 * (t ^ 7 * r ^ (28 * N)) := by ring
    have h3 : 0 ≤ t ^ 7 * r ^ (28 * N) := by positivity
    calc 32 * (N : ℝ) * P' ^ 7 ≤ 32 * N * (128 * (t ^ 7 * r ^ (28 * N))) := by
          rw [← e]; gcongr
      _ = (4096 * N) * (t ^ 7 * r ^ (28 * N)) := by ring
      _ ≤ B ^ 2 * (t ^ 7 * r ^ (28 * N)) := by gcongr
      _ = X := by ring
  have hBc : Y ^ c₂ ≤ (B ^ 2) ^ (2 * N ^ 2) :=
    (pow_le_pow_right₀ hY1 hc₂).trans (pow_le_pow_left₀ (by linarith) hYB _)
  have hAW : 32 * (N : ℝ) * P' ^ 7 * W ≤ X * (t ^ 80 * r ^ (184 * N) * B ^ 14) :=
    mul_le_mul hA hW (by linarith) (by positivity)
  have hA' : (32 * (N : ℝ) * P' ^ 7 * W) ^ (2 * N) ≤
      (X * (t ^ 80 * r ^ (184 * N) * B ^ 14)) ^ (2 * N) :=
    pow_le_pow_left₀ (by have : (0 : ℝ) ≤ P' := by linarith
                         have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
                         positivity) hAW _
  have hn1 : 1 ≤ N := hN
  have hN2 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hN3 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
  have hN13 : N ≤ N ^ 3 := hN2.trans hN3
  calc (32 * (N : ℝ) * P' ^ 7 * W) ^ (2 * N) * Y ^ c₂
      ≤ (X * (t ^ 80 * r ^ (184 * N) * B ^ 14)) ^ (2 * N) * (B ^ 2) ^ (2 * N ^ 2) :=
        mul_le_mul hA' hBc (by positivity) (by positivity)
    _ = t ^ (174 * N) * r ^ (56 * N ^ 2) * (r ^ (368 * N ^ 2) * B ^ (32 * N + 4 * N ^ 2)) := by
        simp only [X]; ring
    _ = t ^ (174 * N) * r ^ (56 * N ^ 2) * B ^ (13616 * N ^ 3 + 32 * N + 4 * N ^ 2) := by
        rw [hrB]; ring
    _ ≤ _ := by
        have h1 : t ^ (174 * N) ≤ t ^ (1000 * N) := pow_le_pow_right₀ ht (by omega)
        have h2 : r ^ (56 * N ^ 2) ≤ r ^ (100 * N ^ 2) := pow_le_pow_right₀ hr (by omega)
        have h3 : B ^ (13616 * N ^ 3 + 32 * N + 4 * N ^ 2) ≤ B ^ (1000000 * N ^ 3) :=
          pow_le_pow_right₀ hB (by omega)
        gcongr

/-- **(LB) input `∏ 2/ε ≤ letterBound`** for the doubly tight sides at `W = topW`. -/
theorem prod_cellSidesT2_le {γ : D.shape.G₁} (hT : 1 ≤ T D γ) {P' : ℝ} (hP : 4 ≤ P')
    (hP' : P' ≤ 2 * T D γ * ρ D ^ (4 * n D)) :
    ∏ d, 2 / cellSidesT2 D.shape P' (topW D γ) d ≤ letterBound D γ := by
  have hfac : ∀ d, 2 / cellSidesT2 D.shape P' (topW D γ) d =
      if lastRow D.shape d then 32 * (n D : ℝ) * P' ^ 7 * topW D γ
      else 512 * (n D : ℝ) ^ 3 * ((D.shape.k : ℝ) + n D) := by
    intro d; unfold cellSidesT2; split_ifs <;> (rw [div_inv_eq_mul]; ring)
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc1 : (Finset.univ.filter (lastRow D.shape)).card = 2 * n D := by
    rw [← Fintype.card_subtype]; exact card_lastRow
  have hc2 : (Finset.univ.filter (fun d ↦ ¬ lastRow D.shape d)).card ≤ 2 * n D ^ 2 := by
    rw [← Fintype.card_subtype, ← card_frameCoord D]
    exact Fintype.card_subtype_le _
  rw [hc1]
  have hn : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hk : (0 : ℝ) ≤ D.shape.k := Nat.cast_nonneg _
  have hY1 : 1 ≤ 512 * (n D : ℝ) ^ 3 * ((D.shape.k : ℝ) + n D) := by
    have : (1 : ℝ) ≤ (n D : ℝ) ^ 3 := one_le_pow₀ hn
    nlinarith
  refine le_trans ?_ (letterBound₀_le D hT)
  exact num_prodT2 hT (one_le_ρ D) (one_le_b D) (one_le_n D) (rho_eq D) (four096n_le_b_sq D) hY1
    (tightSide_le_b_sq D) hP hP' hc2 (one_le_topW D hT) le_rfl

set_option linter.constructorNameAsVariable false in
/-- **`xη_small` for the doubly tight sides.** -/
theorem xη_small_cellSidesT2 {γ : D.shape.G₁} (hT : 1 ≤ T D γ) (C : RotCellPre D.shape) {P' : ℝ}
    (hε : C.ε = cellSidesT2 D.shape P' (topW D γ)) (hP4 : 4 ≤ P')
    (hK0 : 0 ≤ C.K) (hK : C.K ≤ T D γ ^ 9 * ρ D ^ (4 * n D))
    (hPC : C.P ≤ 4 * (T D γ * ρ D ^ (4 * n D))) (hZ : ‖C.Z‖ ≤ 2 * (T D γ * ρ D ^ (4 * n D)))
    {RA : ℝ} (hRA0 : 0 ≤ RA) (hRA : RA ≤ T D γ ^ 9) :
    (card D.shape.ConvolutionDerivIndex : ℝ) * (C.topRowEta * RA ^ 2) ^ 2 ≤ 1 := by
  refine C.xη_small_of_εTop ?_
  have hεT : C.εTop = (8 * P' ^ 7 * topW D γ)⁻¹ := by
    have : C.εTop = sideTop C.ε := rfl
    rw [this, hε, sideTop_cellSidesT2]
  rw [hεT]
  set t := T D γ
  set r := ρ D
  set b := D.filling.b
  have hb := thousand_le_b D
  have hr := one_le_ρ D
  have hP0 : 0 ≤ C.P := by linarith [C.P_ge]
  have hN : (card D.shape.ConvolutionDerivIndex : ℝ) ≤ b ^ 4 := by
    rw [card_convolutionDerivIndex]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (r_le_b D) 4
  -- bound the numerator `X = (128/49) H² P⁴³ ‖Z‖ R_A²`
  set X : ℝ := (128 / 49) * C.liftH ^ 2 * C.P ^ 43 * ‖C.Z‖ * RA ^ 2
  have hX0 : 0 ≤ X := by unfold X RotCellPre.liftH; positivity
  have hH : C.liftH ^ 2 ≤ 2025 * (t ^ 18 * r ^ (8 * n D)) := by
    unfold RotCellPre.liftH
    calc (45 * C.K) ^ 2 = 2025 * C.K ^ 2 := by ring
      _ ≤ 2025 * (t ^ 9 * r ^ (4 * n D)) ^ 2 := by gcongr
      _ = _ := by ring
  have hPP : C.P ^ 43 ≤ 4 ^ 43 * (t ^ 43 * r ^ (172 * n D)) := by
    have := pow_le_pow_left₀ hP0 hPC 43
    calc C.P ^ 43 ≤ (4 * (t * r ^ (4 * n D))) ^ 43 := this
      _ = _ := by ring
  have hR2 : RA ^ 2 ≤ t ^ 18 := by
    have := pow_le_pow_left₀ hRA0 hRA 2; rw [← pow_mul] at this; exact this
  have hX : X ≤ b ^ 12 * (t ^ 80 * r ^ (184 * n D)) := by
    have h2 : (128 / 49 : ℝ) * 2025 * 4 ^ 43 * 2 ≤ b ^ 12 := by
      have : (1000 : ℝ) ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ (by norm_num) hb 12
      norm_num at this ⊢; linarith
    calc X ≤ (128 / 49) * (2025 * (t ^ 18 * r ^ (8 * n D))) * (4 ^ 43 * (t ^ 43 * r ^ (172 * n D)))
          * (2 * (t * r ^ (4 * n D))) * t ^ 18 := by
          unfold X; gcongr
      _ = ((128 / 49 : ℝ) * 2025 * 4 ^ 43 * 2) * (t ^ 80 * r ^ (184 * n D)) := by ring
      _ ≤ _ := by gcongr
  have hW : 1 ≤ 8 * P' ^ 7 := by
    have : (1 : ℝ) ≤ P' ^ 7 := one_le_pow₀ (by linarith)
    linarith
  have hb2 : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ (by linarith)
  have hq : X * (8 * P' ^ 7 * topW D γ)⁻¹ ≤ (b ^ 2)⁻¹ := by
    have hTW : 0 < t ^ 80 * r ^ (184 * n D) := by
      have := one_le_pow₀ (n := 80) hT; have := one_le_pow₀ (n := 184 * n D) hr; positivity
    have hb0 : 0 < b := by linarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by have := one_le_topW D hT; positivity)]
    calc X ≤ b ^ 12 * (t ^ 80 * r ^ (184 * n D)) := hX
      _ = (b ^ 2)⁻¹ * (b ^ 14 * (t ^ 80 * r ^ (184 * n D))) := by
          have hb2 : b ^ 2 ≠ 0 := by positivity
          rw [show b ^ 14 = b ^ 2 * b ^ 12 by ring, mul_assoc, inv_mul_cancel_left₀ hb2]
      _ = (b ^ 2)⁻¹ * (1 * topW D γ) := by simp only [topW, one_mul, t, r, b]; ring
      _ ≤ (b ^ 2)⁻¹ * (8 * P' ^ 7 * topW D γ) := by
          have := one_le_topW D hT
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (by linarith))
            (inv_nonneg.2 (by positivity))
  have e : (128 / 49) * C.liftH ^ 2 * C.P ^ 43 * ‖C.Z‖ * (8 * P' ^ 7 * topW D γ)⁻¹ * RA ^ 2 =
      X * (8 * P' ^ 7 * topW D γ)⁻¹ := by unfold X; ring
  rw [e]
  have hq0 : 0 ≤ X * (8 * P' ^ 7 * topW D γ)⁻¹ := by
    have := one_le_topW D hT; positivity
  calc (card D.shape.ConvolutionDerivIndex : ℝ) * (X * (8 * P' ^ 7 * topW D γ)⁻¹) ^ 2
      ≤ b ^ 4 * ((b ^ 2)⁻¹) ^ 2 := by gcongr
    _ = 1 := by have : b ≠ 0 := by linarith
                field_simp

end NumbersT2

end New.Strip34.Cover
