module

public import Strip.New.Strip.Cover.LiftCell2

set_option autoImplicit false

/-! # The cover: the remaining fields of a rotated cell

The inputs left open by `RotCellPre.std`:

* **`K`** (`norm_fixerShift`): `‖k_ω‖ = ‖v_ω‖` for `ω = (h, v)`, so `𝔅_norm` holds for any `K`
  bounding the unipotent factors on `𝔅` (`𝔅_norm_of_unip`);
* **`cell`** (`perpChart_sub_eq`, `norm_perpChart_sub_le`, `cell_of_base`): the chart
  `Y⊥(y) = Z (1 + E) (1 + T)⁻¹` differs from `Z` only through the **last row** of `E`, so
  `‖Y⊥(y) − Z‖ ≤ ‖Z‖ · 2ε_⊥ · 8/7` on `∏(−ε, 2ε)`; from `IsBoundedInCell Z P'` and a small `ε_⊥`
  the ball lemma `IsBoundedInCell.of_mem_ball` gives `IsBoundedInCell (Y⊥ y) (2P')`, and
  `gramDiscReal_div_two_le` gives `𝗀(Y⊥ y) ≥ 𝗀(Z)/2` (`gramDisc_perpChart_ge`);
* **`h_last`** (`h_last_of_cell`) from `IsBoundedInCell Z P'`;
* **`Lf_meas`** (`measurable_rotLift_std`) for the standard chart `stdα, stdβ`;
* **the standard sides** `cellSides P'`: `(64 n³)⁻¹` off the last row, `(16 n P'⁷)⁻¹` on it, with
  `h_all`, `h_last`, `cell` proved (`RotCellPre.ofBase`);
* **the (LB) numeric inputs** of `RotClassLift`: `prod_cellSides_le` (`∏ 2/ε ≤ letterBound` for
  `P' ≤ 2Tρ^{4n}`), `det_pow_le_letterBound` (`det(1+Q)^k ≤ letterBound` from the `classType_le`
  form `det(1+Q) ≤ (ϱ+R₁²)^ϱ R₁² T`, `R₁² ≤ 12nρ⁴`; `k ≤ 2n` from the fibres) and
  `lastRowEnv_le_perpBound` (`𝔵_⊥ ≤ perpBound` for `P ≤ 4Tρ^{4n}`, `‖Z‖ ≤ 2Tρ^{4n}`,
  `K ≤ T⁹ρ^{4n}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Fintype Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

/-! ### `K`: the fixer factors -/

section Kbound

variable {𝔰 : Shape}

/-- `‖k_ω‖ = ‖v_ω‖` for `ω = (h, v)`: the `U(κ)` factor is unitary. -/
theorem norm_fixerShift (ω : 𝔰.FixerFactors) :
    ‖((𝔰.fixerShift ω : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ =
      ‖((ω.2 : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ := by
  have h : 𝔰.fixerShift ω = embedH ω.1⁻¹ * (ω.2 : 𝔰.G₁)⁻¹ := by
    simp only [Shape.fixerShift, _root_.mul_inv_rev, map_inv]
  show ‖(𝔰.fixerShift ω).val.val‖ = ‖(ω.2 : 𝔰.G₁).val.val‖
  rw [h, norm_embedH_mul, U.norm_inv]

/-- **`K`**: a bound on the unipotent factors over `𝔅` is the field `𝔅_norm`. -/
theorem 𝔅_norm_of_unip {𝔅 : Set 𝔰.FixerFactors} {K : ℝ}
    (hK : ∀ ω ∈ 𝔅, ‖((ω.2 : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ K) :
    ∀ ω ∈ 𝔅, ‖((𝔰.fixerShift ω : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ K :=
  fun ω hω ↦ (norm_fixerShift ω).trans_le (hK ω hω)

end Kbound

/-! ### `cell`: the chart moves `Z` only through the last row -/

section Cell

variable {𝔰 : Shape}

lemma norm_sub_topPart_le (E : 𝔰.FrameMatrix) :
    ‖E - topPart E‖ ≤ ∑ b, ‖E (Fin.last 𝔰.ϱ) b‖ := by
  refine (l2_opNorm_le_sum_norm _).trans_eq ?_
  rw [Fintype.sum_eq_single (Fin.last 𝔰.ϱ)]
  · simp [topPart]
  · intro a ha
    simp [topPart, ha]

/-- `Y⊥(y) − Z = Z (E − topPart E) (1 + topPart E)⁻¹`. -/
lemma perpChart_sub_eq (Z : 𝔰.FrameMatrix) (y : 𝔰.FrameCoord → ℝ)
    (hu : IsUnit (1 + topPart (frameCoordEquiv 𝔰 y)).det) :
    perpChart Z y - Z = Z * (frameCoordEquiv 𝔰 y - topPart (frameCoordEquiv 𝔰 y)) *
      (1 + topPart (frameCoordEquiv 𝔰 y))⁻¹ := by
  set E := frameCoordEquiv 𝔰 y
  set M := 1 + topPart E
  have hM : M * M⁻¹ = 1 := mul_nonsing_inv _ hu
  have hE : 1 + E = M + (E - topPart E) := by simp only [M]; abel
  unfold perpChart
  rw [hE, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Z M, hM,
    Matrix.mul_one]
  abel

/-- The last-row sides `ε_⊥ = Σ_c (ε(0, ⊤, c) + ε(1, ⊤, c))`. -/
def sideTop (ε : 𝔰.FrameCoord → ℝ) : ℝ := ∑ c, (ε (0, 𝔰.top, c) + ε (1, 𝔰.top, c))

lemma sum_last_le_sideTop {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d) {y : 𝔰.FrameCoord → ℝ}
    (hy : y ∈ boxNbhd ε) :
    ∑ b, ‖frameCoordEquiv 𝔰 y (Fin.last 𝔰.ϱ) b‖ ≤ 2 * sideTop ε := by
  unfold sideTop
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [frameCoordEquiv_apply]
  have h0 := abs_le_of_mem_boxNbhd hε hy (0, Fin.last 𝔰.ϱ, b)
  have h1 := abs_le_of_mem_boxNbhd hε hy (1, Fin.last 𝔰.ϱ, b)
  grw [norm_add_le, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, h0, h1]
  simp only [Shape.top]; linarith

lemma norm_inv_topPart_le_of_boxNbhd {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1) {y : 𝔰.FrameCoord → ℝ} (hy : y ∈ boxNbhd ε) :
    ‖(1 + topPart (frameCoordEquiv 𝔰 y))⁻¹‖ ≤ 8 / 7 := by
  have hT : ‖topPart (frameCoordEquiv 𝔰 y)‖ ≤ 1 / 8 :=
    (norm_topPart_le_sum _).trans (entrySum_le_of_boxNbhd hε h_all hy)
  have := norm_inv_one_add_le hT (by norm_num)
  norm_num at this ⊢; exact this

/-- **`‖Y⊥(y) − Z‖ ≤ ‖Z‖ · 2ε_⊥ · 8/7`** on the standard neighbourhood. -/
theorem norm_perpChart_sub_le (Z : 𝔰.FrameMatrix) {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1) {y : 𝔰.FrameCoord → ℝ} (hy : y ∈ boxNbhd ε) :
    ‖perpChart Z y - Z‖ ≤ ‖Z‖ * (2 * sideTop ε) * (8 / 7) := by
  have hu := isUnit_det_one_add ((norm_topPart_le_sum _).trans_lt
    (by have := entrySum_le_of_boxNbhd hε h_all hy; unfold entrySum at this; linarith))
  rw [perpChart_sub_eq Z y hu]
  have : 0 ≤ sideTop ε := Finset.sum_nonneg fun _ _ ↦ add_nonneg (hε _).le (hε _).le
  grw [l2_opNorm_mul, l2_opNorm_mul, norm_sub_topPart_le, sum_last_le_sideTop hε hy,
    norm_inv_topPart_le_of_boxNbhd hε h_all hy]

/-- **`cell`**: from `IsBoundedInCell Z P'` (`P' ≥ 4`) and `‖Z‖ · 2ε_⊥ · 8/7 < P'⁻⁶`, every chart
point of the standard neighbourhood is bounded in the cell with `2P'`. -/
theorem cell_of_base {Z : 𝔰.FrameMatrix} {P' : ℝ} (hZ : IsBoundedInCell Z P') (hP : 4 ≤ P')
    {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d) (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1)
    (hsmall : ‖Z‖ * (2 * sideTop ε) * (8 / 7) < (P' ^ 6)⁻¹) :
    ∀ y ∈ boxNbhd ε, IsBoundedInCell (perpChart Z y) (2 * P') := fun y hy ↦
  hZ.of_mem_ball hP (mem_ball_iff_norm.2 ((norm_perpChart_sub_le Z hε h_all hy).trans_lt hsmall))

/-- **`h_last`** from `IsBoundedInCell Z P'`: `ε_⊥ · (16/15) P' ≤ 1/(12 P'²)` suffices. -/
theorem h_last_of_cell {Z : 𝔰.FrameMatrix} {P' : ℝ} (hZ : IsBoundedInCell Z P') (hP : 0 < P')
    {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (hsmall : sideTop ε * (16 / 15 * P') ≤ 1 / (12 * P' ^ 2)) :
    (∑ c, (ε (0, 𝔰.top, c) + ε (1, 𝔰.top, c))) * (16 / 15 * ‖Z⁻¹‖) ≤
      oneSubNormSqInvCorner Z / 12 := by
  have hpos : 0 < oneSubNormSqInvCorner Z := oneSubNormSqInvCorner_pos hZ.mem_openCell
  have hν : 1 / P' ^ 2 ≤ oneSubNormSqInvCorner Z := by
    have h := hZ.inv_sqrt_oneSubNormSqInvCorner_le
    have hs : 0 < √(oneSubNormSqInvCorner Z) := Real.sqrt_pos.2 hpos
    have h1 : 1 / P' ≤ √(oneSubNormSqInvCorner Z) := by
      rw [div_le_iff₀ hP]; rw [inv_le_iff_one_le_mul₀ hs] at h; linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rwa [Real.sq_sqrt hpos.le, div_pow, one_pow] at h2
  have hs0 : 0 ≤ sideTop ε :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (hε _).le (hε _).le
  have := hZ.norm_inv_le
  calc (∑ c, (ε (0, 𝔰.top, c) + ε (1, 𝔰.top, c))) * (16 / 15 * ‖Z⁻¹‖)
      ≤ sideTop ε * (16 / 15 * P') := by unfold sideTop; gcongr
    _ ≤ 1 / (12 * P' ^ 2) := hsmall
    _ = (1 / P' ^ 2) / 12 := by ring
    _ ≤ oneSubNormSqInvCorner Z / 12 := by gcongr

end Cell

/-! ### The standard sides -/

section Sides

variable {𝔰 : Shape}

/-- **The standard sides**: `(64 n³)⁻¹` off the last row, `(16 n P'⁷)⁻¹` on the last row. -/
def cellSides (𝔰 : Shape) (P' : ℝ) (d : 𝔰.FrameCoord) : ℝ :=
  if lastRow 𝔰 d then (16 * (𝔰.n : ℝ) * P' ^ 7)⁻¹ else (64 * (𝔰.n : ℝ) ^ 3)⁻¹

lemma n_pos' : (0 : ℝ) < 𝔰.n := by exact_mod_cast 𝔰.ϱ.succ_pos

lemma cellSides_le_one {P' : ℝ} (hP : 1 ≤ P') (d : 𝔰.FrameCoord) : cellSides 𝔰 P' d ≤ 1 := by
  have hn : (1 : ℝ) ≤ 𝔰.n := by exact_mod_cast 𝔰.ϱ.succ_pos
  unfold cellSides
  split_ifs
  · refine inv_le_one_of_one_le₀ ?_
    have : (1 : ℝ) ≤ P' ^ 7 := one_le_pow₀ hP
    nlinarith
  · refine inv_le_one_of_one_le₀ ?_
    have : (1 : ℝ) ≤ (𝔰.n : ℝ) ^ 3 := one_le_pow₀ hn
    nlinarith

lemma sideTop_cellSides (P' : ℝ) : sideTop (cellSides 𝔰 P') = (8 * P' ^ 7)⁻¹ := by
  have hn := (n_pos' (𝔰 := 𝔰)).ne'
  unfold sideTop cellSides
  simp only [lastRow, Shape.top, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rcases eq_or_ne P' 0 with h | h
  · subst h; simp
  · show ((𝔰.ϱ : ℝ) + 1) * _ = _
    have : ((𝔰.ϱ : ℝ) + 1) = 𝔰.n := by simp [Shape.n]
    rw [this]; field_simp; ring

lemma card_frameCoord' : (card 𝔰.FrameCoord : ℝ) = 2 * (𝔰.n : ℝ) ^ 2 := by
  simp only [Shape.FrameCoord, Fintype.card_prod, Fintype.card_fin]
  push_cast; simp [Shape.n]; ring

/-- `h_all` for the standard sides (`4 ≤ P'`, `n ≤ P'`). -/
lemma h_all_cellSides {P' : ℝ} (hP : 4 ≤ P') (hn : (𝔰.n : ℝ) ≤ P') :
    16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, cellSides 𝔰 P' d ≤ 1 := by
  have hn0 := n_pos' (𝔰 := 𝔰)
  have hn1 : (1 : ℝ) ≤ 𝔰.n := by exact_mod_cast 𝔰.ϱ.succ_pos
  have hϱ : ((𝔰.ϱ : ℝ) + 1) = 𝔰.n := by simp [Shape.n]
  rw [hϱ]
  set n : ℝ := (𝔰.n : ℝ)
  have hle : ∀ d, cellSides 𝔰 P' d ≤ (16 * n * P' ^ 7)⁻¹ + (64 * n ^ 3)⁻¹ := fun d ↦ by
    unfold cellSides; split_ifs
    · have : 0 < (64 * n ^ 3)⁻¹ := by positivity
      linarith
    · have : 0 < (16 * n * P' ^ 7)⁻¹ := by positivity
      linarith
  have hsum : ∑ d, cellSides 𝔰 P' d ≤ 2 * n ^ 2 * ((16 * n * P' ^ 7)⁻¹ + (64 * n ^ 3)⁻¹) := by
    calc ∑ d, cellSides 𝔰 P' d ≤ ∑ _d : 𝔰.FrameCoord, ((16 * n * P' ^ 7)⁻¹ + (64 * n ^ 3)⁻¹) :=
          Finset.sum_le_sum fun d _ ↦ hle d
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_frameCoord']
  have hP7 : 4 * n ^ 2 ≤ P' ^ 7 := by
    have h1 : n ^ 2 ≤ P' ^ 2 := pow_le_pow_left₀ hn0.le hn 2
    have h2 : 4 * P' ^ 2 ≤ P' ^ 7 := by
      have : (4 : ℝ) ≤ P' ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num) hP 5]
      nlinarith [sq_nonneg P']
    linarith
  have hP0 : 0 < P' := by linarith
  calc 16 * n * ∑ d, cellSides 𝔰 P' d
      ≤ 16 * n * (2 * n ^ 2 * ((16 * n * P' ^ 7)⁻¹ + (64 * n ^ 3)⁻¹)) := by gcongr
    _ = 2 * n ^ 2 / P' ^ 7 + 1 / 2 := by field_simp <;> ring
    _ ≤ 1 := by
        have : 2 * n ^ 2 / P' ^ 7 ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        linarith

/-- `cell`'s smallness for the standard sides: `‖Z‖ ≤ P'` gives `‖Z‖ · 2ε_⊥ · 8/7 < P'⁻⁶`. -/
lemma small_cellSides {Z : 𝔰.FrameMatrix} {P' : ℝ} (hP : 4 ≤ P') (hZ : ‖Z‖ ≤ P') :
    ‖Z‖ * (2 * sideTop (cellSides 𝔰 P')) * (8 / 7) < (P' ^ 6)⁻¹ := by
  rw [sideTop_cellSides]
  have hP0 : 0 < P' := by linarith
  calc ‖Z‖ * (2 * (8 * P' ^ 7)⁻¹) * (8 / 7) ≤ P' * (2 * (8 * P' ^ 7)⁻¹) * (8 / 7) := by gcongr
    _ = (2 / 7) * (P' ^ 6)⁻¹ := by field_simp <;> ring
    _ < (P' ^ 6)⁻¹ := by
        have : 0 < (P' ^ 6)⁻¹ := by positivity
        linarith

/-- `h_last`'s smallness for the standard sides. -/
lemma hlast_cellSides {P' : ℝ} (hP : 4 ≤ P') :
    sideTop (cellSides 𝔰 P') * (16 / 15 * P') ≤ 1 / (12 * P' ^ 2) := by
  rw [sideTop_cellSides]
  have hP0 : 0 < P' := by linarith
  have h4 : (24 : ℝ) ≤ 15 * P' ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hP 4]
  rw [show (8 * P' ^ 7)⁻¹ * (16 / 15 * P') = 2 / (15 * P' ^ 6) by field_simp <;> norm_num,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hP0 2, pow_pos hP0 6, show P' ^ 6 = P' ^ 4 * P' ^ 2 by ring]

end Sides

/-! ### `Lf_meas` for the standard chart -/

section Meas

variable {𝔰 : Shape}

lemma measurable_G₁_of_val {X : Type*} [MeasurableSpace X] {f : X → 𝔰.G₁}
    (h : Measurable fun x ↦ ((f x : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)) :
    Measurable f :=
  measurable_comap_iff.2 (measurable_comap_iff.2 h)

lemma measurable_matrix_inv {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable fun A : Matrix m m ℂ ↦ A⁻¹ := by
  have : (fun A : Matrix m m ℂ ↦ A⁻¹) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul
    (continuous_id.matrix_adjugate).measurable

lemma measurable_matMul {X : Type*} [MeasurableSpace X] {l m o : Type*} [Fintype l] [Fintype m]
    [Fintype o] [DecidableEq l] [DecidableEq m] [DecidableEq o] {f : X → Matrix l m ℂ} {g : X → Matrix m o ℂ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ f x * g x :=
  by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

open Classical in
lemma stdα_val (y : 𝔰.FrameCoord → ℝ) :
    ((stdα y : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) =
      if IsUnit (blockCLM (1 + frameCoordEquiv 𝔰 y)) then blockCLM (1 + frameCoordEquiv 𝔰 y)
      else 1 := by
  unfold stdα; split_ifs <;> rfl

open Classical in
lemma measurable_stdα_val :
    Measurable fun y : 𝔰.FrameCoord → ℝ ↦
      ((stdα y : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) := by
  simp_rw [stdα_val]
  have hc : Continuous fun y : 𝔰.FrameCoord → ℝ ↦ blockCLM (1 + frameCoordEquiv 𝔰 y) :=
    (blockCLM (𝔰 := 𝔰)).continuous.comp (continuous_const.add (frameCoordEquiv 𝔰).continuous)
  refine Measurable.ite ?_ hc.measurable measurable_const
  have : {y : 𝔰.FrameCoord → ℝ | IsUnit (blockCLM (1 + frameCoordEquiv 𝔰 y))} =
      (fun y ↦ (blockCLM (1 + frameCoordEquiv 𝔰 y)).det) ⁻¹' {0}ᶜ := by
    ext y; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [this]
  exact hc.matrix_det.measurable (measurableSet_singleton 0).compl

lemma measurable_stdα_inv_val :
    Measurable fun y : 𝔰.FrameCoord → ℝ ↦
      (((stdα y)⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) := by
  have h : (fun y : 𝔰.FrameCoord → ℝ ↦
      (((stdα y)⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)) =
      fun y ↦ ((stdα y : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)⁻¹ :=
    funext fun y ↦ Matrix.coe_units_inv _
  rw [h]
  exact measurable_matrix_inv.comp measurable_stdα_val

lemma continuous_stdβ : Continuous (stdβ : (𝔰.FrameCoord → ℝ) → Fin 𝔰.ϱ → ℂ) :=
  (columnCLM (𝔰 := 𝔰)).continuous.comp (frameCoordEquiv 𝔰).continuous

lemma continuous_colEntries : Continuous (colEntries : (Fin 𝔰.ϱ → ℂ) → UpperEntries 𝔰.n) := by
  refine continuous_pi fun p ↦ ?_
  unfold colEntries
  split_ifs
  · refine Fin.lastCases ?_ (fun i ↦ ?_) p.1.1
    · simpa using continuous_const
    · simpa using continuous_apply i
  · exact continuous_const

set_option maxHeartbeats 2000000 in
lemma measurable_leviElement_stdα :
    Measurable fun y : 𝔰.FrameCoord → ℝ ↦ leviElement (𝔰 := 𝔰) (stdα y) := by
  refine measurable_G₁_of_val ?_
  show Measurable fun y : 𝔰.FrameCoord → ℝ ↦ leviMatrix (𝔰 := 𝔰) (stdα y)
  unfold leviMatrix
  have hc : Continuous fun p : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ ↦
      1 + 𝔰.isotropicCols * (p.1 - 1) * 𝔰.isotropicColsᴴ +
        𝔰.dualCols * (p.2ᴴ - 1) * 𝔰.dualColsᴴ := by fun_prop
  have h2 := hc.measurable.comp (measurable_stdα_val.prodMk measurable_stdα_inv_val)
  exact h2

lemma measurable_liftColumn_stdβ :
    Measurable fun y : 𝔰.FrameCoord → ℝ ↦ liftColumn (𝔰 := 𝔰) (stdβ y) := by
  refine measurable_G₁_of_val ?_
  simp only [val_liftColumn]
  have hc : Continuous (colN (𝔰 := 𝔰)) := by
    unfold colN colP colQ colVec; fun_prop
  exact (hc.comp continuous_stdβ).measurable

lemma measurable_parabFrame_std :
    Measurable fun y : 𝔰.FrameCoord → ℝ ↦ parabFrame (𝔰 := 𝔰) (stdα y) (stdβ y) := by
  unfold parabFrame leviFrame
  refine measurable_matMul ?_ ?_
  · exact (continuous_unitriangularMatrix.comp
      (continuous_colEntries.comp continuous_stdβ)).measurable
  · have hc : Continuous fun A : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ ↦
        (1 : 𝔰.FrameMatrix) + inclMatrix ℂ (Fin.castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)) * (A - 1) *
          (inclMatrix ℂ (Fin.castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)))ᴴ := by fun_prop
    exact hc.measurable.comp measurable_stdα_val

/-- **`Lf_meas`** for the standard chart. -/
theorem measurable_rotLift_std (Z : 𝔰.FrameMatrix) (U : GL (Fin 𝔰.ϱ) ℂ) :
    Measurable ↿(rotLift Z 1 1 U stdα stdβ) := by
  have hM : Measurable fun y : 𝔰.FrameCoord → ℝ ↦
      Z * (1 + frameCoordEquiv 𝔰 y) * (parabFrame (stdα y) (stdβ y))⁻¹ :=
    measurable_matMul (measurable_matMul measurable_const
      (continuous_const.add (frameCoordEquiv 𝔰).continuous).measurable)
      (measurable_matrix_inv.comp measurable_parabFrame_std)
  have hγ := (measurable_gramSection (𝔰 := 𝔰)).comp hM
  have hk : Measurable fun ω : 𝔰.FixerFactors ↦ conjShift U ω :=
    (measurable_const.mul 𝔰.measurable_fixerShift).mul measurable_const
  show Measurable fun p : (𝔰.FrameCoord → ℝ) × 𝔰.FixerFactors ↦
    rotLift Z 1 1 U stdα stdβ p.1 p.2
  simp only [rotLift, one_mul]
  exact (((hγ.comp measurable_fst).mul (measurable_liftColumn_stdβ.comp measurable_fst)).mul
    (hk.comp measurable_snd)).mul (measurable_leviElement_stdα.comp measurable_fst)

end Meas

end New.Strip34.Cover
