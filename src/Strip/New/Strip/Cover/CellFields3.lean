module

public import Strip.New.Strip.Cover.TubeK

set_option autoImplicit false

/-! # The cover: the tight Jacobian swap

The constant `stdJ = (ϱ!(9/8)^ϱ)^N` of `RotCellPre.std` is crude. Here:

* `norm_stdα_sub_one_le`: `‖stdα y − 1‖ ≤ entrySum y` (via `norm_blockCLM_le`);
* `stdJT := e^{0.1}` and `stdJT_ge`: under the tightened `h_tight : 22n(k+ϱ)·Σε ≤ 1`
  (so `entrySum ≤ 1/(22n(k+ϱ))` on the box) `|det α|^{2k+2ϱ} ≤ e^{0.1}`
  (`norm_det_pow_le_exp`, `stdJ_tight_le`);
* `RotCellPre.stdT`: `RotCellPre.std` with `J := stdJT`;
* `cellSidesT`: the off-last-row sides shrunk by `4(k+n)`, `(256 n³ (k+n))⁻¹`; the last row is
  unchanged. `h_all`, `h_tight`, `h_last`, `cell` are proved (`RotCellPre.ofBaseT`, needs
  `k + n ≤ P'`);
* `prod_cellSidesT_le`: `∏ 2/ε ≤ letterBound` still holds — the extra side factor
  `(4(k+n))^{#off-last-row}` is absorbed in the same `b^{4n²}` slot as `(128n³)^{2n²}`, because
  `512 n³ (k+n) = 256 n² N̂ ≤ b ≤ b²` (`kappa_le_b`). **No re-freeze of `letterBound`.**
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Fintype Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

section Tight

variable {𝔰 : Shape}

/-- `‖stdα y − 1‖ ≤ entrySum y`. -/
lemma norm_stdα_sub_one_le {y : 𝔰.FrameCoord → ℝ} (hy : entrySum y ≤ 1 / 8) :
    ‖(stdα y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) - 1‖ ≤ entrySum y := by
  rw [stdα_eq hy, map_add, blockCLM_one, add_sub_cancel_left]
  exact norm_blockCLM_le y

lemma entrySum_le_sum_of_Icc {ε x : 𝔰.FrameCoord → ℝ} (hx : x ∈ Set.Icc 0 ε) :
    entrySum x ≤ ∑ d, ε d :=
  (entrySum_le x).trans (Finset.sum_le_sum fun d _ ↦ by
    rw [abs_of_nonneg (hx.1 d)]; exact hx.2 d)

/-- **The tight Jacobian bound** `J = e^{0.1}`. -/
def stdJT (_𝔰 : Shape) : ℝ≥0∞ := ENNReal.ofReal (Real.exp 0.1)

theorem stdJT_ge {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1)
    (h_tight : 22 * (𝔰.n : ℝ) * ((𝔰.k : ℝ) + 𝔰.ϱ) * ∑ d, ε d ≤ 1) :
    ∀ x ∈ Set.Icc 0 ε,
      ENNReal.ofReal (‖((stdα x : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) ≤
        stdJT 𝔰 := fun x hx ↦ by
  refine ENNReal.ofReal_le_ofReal ?_
  have hS := entrySum_le_sum_of_Icc hx
  have hy : entrySum x ≤ 1 / 8 := entrySum_le_of_boxNbhd hε h_all (box_subset_boxNbhd hε hx)
  have hA := (norm_stdα_sub_one_le hy).trans hS
  refine (norm_det_pow_le_exp _ hA _).trans (Real.exp_le_exp.2 ?_)
  rcases Nat.eq_zero_or_pos (𝔰.k + 𝔰.ϱ) with h0 | hpos
  · have hϱ : 𝔰.ϱ = 0 := by omega
    simp [hϱ]; norm_num
  · have hn : 0 < 𝔰.n := 𝔰.ϱ.succ_pos
    refine stdJ_tight_le (ϱ := 𝔰.ϱ) (n := 𝔰.n) (k := 𝔰.k) (Nat.le_succ _) hn ?_ hpos
    have hn' : (0 : ℝ) < 𝔰.n := by exact_mod_cast hn
    have hk' : (0 : ℝ) < (𝔰.k : ℝ) + 𝔰.ϱ := by exact_mod_cast hpos
    rw [le_div_iff₀ (by positivity)]; linarith

end Tight

/-- **The standard rotated cell with the tight Jacobian**: `RotCellPre.std` with `J := e^{0.1}`,
under the extra `h_tight : 22n(k+ϱ)·Σε ≤ 1`. -/
def RotCellPre.stdT {𝔰 : Shape} (a : Fin (𝔰.ϱ + 1) → ℝ) (a_pos : ∀ j, 0 < a j)
    (κm : 𝔰.FrameMatrix) (κm_unitary : κm * κmᴴ = 1)
    (Z_mem : diagonal (fun j ↦ (a j : ℂ)) * κm ∈ 𝔰.openCell) (U₀ : GL (Fin 𝔰.ϱ) ℂ)
    (U₀_unitary : ((U₀ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U₀ = 1)
    (Z₀ : 𝔰.FrameMatrix) (Z_eq : diagonal (fun j ↦ (a j : ℂ)) * κm = Z₀ * leviFrame U₀)
    (𝔅 : Set 𝔰.FixerFactors) (measurableSet_𝔅 : MeasurableSet 𝔅)
    (𝔅_ne_zero : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ 0)
    (𝔅_ne_top : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ ⊤)
    (K : ℝ) (𝔅_norm : ∀ ω ∈ 𝔅,
      ‖((𝔰.fixerShift ω : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ K)
    (ε : 𝔰.FrameCoord → ℝ) (ε_pos : ∀ d, 0 < ε d) (ε_le : ∀ d, ε d ≤ 1)
    (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1)
    (h_tight : 22 * (𝔰.n : ℝ) * ((𝔰.k : ℝ) + 𝔰.ϱ) * ∑ d, ε d ≤ 1)
    (h_last : (∑ c, (ε (0, 𝔰.top, c) + ε (1, 𝔰.top, c))) *
      (16 / 15 * ‖(diagonal (fun j ↦ (a j : ℂ)) * κm)⁻¹‖) ≤
      oneSubNormSqInvCorner (diagonal (fun j ↦ (a j : ℂ)) * κm) / 12)
    (Lf_meas : Measurable ↿(rotLift (diagonal (fun j ↦ (a j : ℂ)) * κm) 1 1 U₀ stdα stdβ))
    (P : ℝ) (P_ge : 8 ≤ P)
    (cell : ∀ y ∈ boxNbhd ε, IsBoundedInCell (perpChart (diagonal (fun j ↦ (a j : ℂ)) * κm) y) P)
    (ξ : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ)
    (ξ_ge : ∀ d, ∀ y ∈ boxNbhd ε, ∀ d' c',
      ‖parabLetter (stdα y) (stdβ y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
        (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ ≤ ξ d d' c') :
    RotCellPre 𝔰 :=
  { RotCellPre.std a a_pos κm κm_unitary Z_mem U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm ε ε_pos ε_le h_all h_last Lf_meas P P_ge cell ξ ξ_ge with
    J := stdJT 𝔰
    J_ne_top := ENNReal.ofReal_ne_top
    J_ge := stdJT_ge ε_pos h_all h_tight }

@[simp] lemma RotCellPre.stdT_J {𝔰 : Shape} (a : Fin (𝔰.ϱ + 1) → ℝ) (a_pos) (κm) (κm_unitary) (Z_mem)
    (U₀) (U₀_unitary) (Z₀) (Z_eq) (𝔅) (measurableSet_𝔅) (𝔅_ne_zero) (𝔅_ne_top) (K) (𝔅_norm) (ε)
    (ε_pos) (ε_le) (h_all) (h_tight) (h_last) (Lf_meas) (P) (P_ge) (cell) (ξ) (ξ_ge) :
    (RotCellPre.stdT (𝔰 := 𝔰) a a_pos κm κm_unitary Z_mem U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅
      𝔅_ne_zero 𝔅_ne_top K 𝔅_norm ε ε_pos ε_le h_all h_tight h_last Lf_meas P P_ge cell ξ
      ξ_ge).J = ENNReal.ofReal (Real.exp 0.1) := rfl

/-! ### The tight sides -/

section SidesT

variable {𝔰 : Shape}

/-- **The tight sides**: `(256 n³ (k+n))⁻¹` off the last row, `(16 n P'⁷)⁻¹` on it. -/
def cellSidesT (𝔰 : Shape) (P' : ℝ) (d : 𝔰.FrameCoord) : ℝ :=
  if lastRow 𝔰 d then (16 * (𝔰.n : ℝ) * P' ^ 7)⁻¹
  else (256 * (𝔰.n : ℝ) ^ 3 * ((𝔰.k : ℝ) + 𝔰.n))⁻¹

lemma kn_ge_one : (1 : ℝ) ≤ (𝔰.k : ℝ) + 𝔰.n := by
  have : (1 : ℝ) ≤ 𝔰.n := by exact_mod_cast 𝔰.ϱ.succ_pos
  have : (0 : ℝ) ≤ 𝔰.k := Nat.cast_nonneg _
  linarith

lemma cellSidesT_le {P' : ℝ} (_hP : 0 < P') (d : 𝔰.FrameCoord) :
    cellSidesT 𝔰 P' d ≤ cellSides 𝔰 P' d := by
  have hn := n_pos' (𝔰 := 𝔰)
  have hK := kn_ge_one (𝔰 := 𝔰)
  unfold cellSidesT cellSides; split_ifs
  · exact le_rfl
  · refine inv_anti₀ (by positivity) ?_
    have : 0 < (𝔰.n : ℝ) ^ 3 := by positivity
    nlinarith

lemma cellSidesT_pos {P' : ℝ} (hP : 0 < P') (d : 𝔰.FrameCoord) : 0 < cellSidesT 𝔰 P' d := by
  have := n_pos' (𝔰 := 𝔰)
  have := kn_ge_one (𝔰 := 𝔰)
  unfold cellSidesT; split_ifs <;> positivity

lemma h_all_cellSidesT {P' : ℝ} (hP : 4 ≤ P') (hn : (𝔰.n : ℝ) ≤ P') :
    16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, cellSidesT 𝔰 P' d ≤ 1 := by
  refine le_trans ?_ (h_all_cellSides hP hn)
  have : (0 : ℝ) ≤ 16 * ((𝔰.ϱ : ℝ) + 1) := by positivity
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun d _ ↦ cellSidesT_le (by linarith) d) this

/-- **`h_tight` for the tight sides** (`4 ≤ P'`, `n ≤ P'`, `k + n ≤ P'`). -/
lemma h_tight_cellSidesT {P' : ℝ} (hP : 4 ≤ P') (hn : (𝔰.n : ℝ) ≤ P')
    (hk : (𝔰.k : ℝ) + 𝔰.n ≤ P') :
    22 * (𝔰.n : ℝ) * ((𝔰.k : ℝ) + 𝔰.ϱ) * ∑ d, cellSidesT 𝔰 P' d ≤ 1 := by
  have hn0 := n_pos' (𝔰 := 𝔰)
  have hK1 := kn_ge_one (𝔰 := 𝔰)
  have hϱ : ((𝔰.ϱ : ℝ) + 1) = 𝔰.n := by simp [Shape.n]
  have hkϱ : (𝔰.k : ℝ) + 𝔰.ϱ ≤ (𝔰.k : ℝ) + 𝔰.n := by linarith
  have hkϱ0 : (0 : ℝ) ≤ (𝔰.k : ℝ) + 𝔰.ϱ := by positivity
  set n : ℝ := (𝔰.n : ℝ)
  set K : ℝ := (𝔰.k : ℝ) + 𝔰.n
  have hP0 : 0 < P' := by linarith
  have hle : ∀ d, cellSidesT 𝔰 P' d ≤ (16 * n * P' ^ 7)⁻¹ + (256 * n ^ 3 * K)⁻¹ := fun d ↦ by
    unfold cellSidesT; split_ifs
    · have : 0 < (256 * n ^ 3 * K)⁻¹ := by positivity
      linarith
    · have : 0 < (16 * n * P' ^ 7)⁻¹ := by positivity
      linarith
  have hsum : ∑ d, cellSidesT 𝔰 P' d ≤ 2 * n ^ 2 * ((16 * n * P' ^ 7)⁻¹ + (256 * n ^ 3 * K)⁻¹) := by
    calc ∑ d, cellSidesT 𝔰 P' d
        ≤ ∑ _d : 𝔰.FrameCoord, ((16 * n * P' ^ 7)⁻¹ + (256 * n ^ 3 * K)⁻¹) :=
          Finset.sum_le_sum fun d _ ↦ hle d
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_frameCoord']
  have hS0 : 0 ≤ ∑ d, cellSidesT 𝔰 P' d :=
    Finset.sum_nonneg fun d _ ↦ (cellSidesT_pos hP0 d).le
  have hnK : n * K ≤ P' ^ 2 := by nlinarith
  have hP7 : 256 * P' ^ 2 ≤ P' ^ 7 := by
    have : (256 : ℝ) ≤ P' ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num) hP 5]
    nlinarith [sq_nonneg P']
  have e1 : 22 * n * K * (2 * n ^ 2 * ((16 * n * P' ^ 7)⁻¹ + (256 * n ^ 3 * K)⁻¹)) =
      11 * (n * K) / (4 * P' ^ 7) * n + 11 / 64 := by
    field_simp; ring
  have h2 : 11 * (n * K) / (4 * P' ^ 7) * n ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h3 : n * K * n ≤ P' ^ 2 * P' := mul_le_mul hnK hn hn0.le (by positivity)
    have h4 : 256 * P' ^ 3 ≤ P' ^ 7 := by
      have : (256 : ℝ) ≤ P' ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hP 4]
      have e : P' ^ 7 = P' ^ 4 * P' ^ 3 := by ring
      rw [e]; nlinarith [pow_pos hP0 3]
    nlinarith
  calc 22 * n * ((𝔰.k : ℝ) + 𝔰.ϱ) * ∑ d, cellSidesT 𝔰 P' d
      ≤ 22 * n * K * ∑ d, cellSidesT 𝔰 P' d := by gcongr
    _ ≤ 22 * n * K * (2 * n ^ 2 * ((16 * n * P' ^ 7)⁻¹ + (256 * n ^ 3 * K)⁻¹)) := by gcongr
    _ ≤ 1 := by rw [e1]; linarith

lemma cellSidesT_le_one {P' : ℝ} (hP : 1 ≤ P') (d : 𝔰.FrameCoord) : cellSidesT 𝔰 P' d ≤ 1 :=
  (cellSidesT_le (by linarith) d).trans (cellSides_le_one hP d)

end SidesT

/-! ### `∏ 2/ε ≤ letterBound` for the tight sides — no re-freeze -/

section NumbersT

variable {P : Parameters} (D : Data P)

/-- `512 n³ (k+n) = 256 n² N̂ ≤ b²`. -/
lemma tightSide_le_b_sq :
    512 * (n D : ℝ) ^ 3 * ((D.shape.k : ℝ) + n D) ≤ D.filling.b ^ 2 := by
  have h := kappa_le_b D
  have hN0 := Nhat_nonneg D
  have hN : Nhat D + 1 ≤ (Nhat D + 1) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hn : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hb1 := thousand_le_b D
  have e : 512 * (n D : ℝ) ^ 3 * ((D.shape.k : ℝ) + n D) = 256 * (n D : ℝ) ^ 2 * Nhat D := by
    unfold Nhat; ring
  rw [e]
  have h1 : 256 * (n D : ℝ) ^ 2 * Nhat D ≤ 1000 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 6 := by
    have : 0 ≤ (n D : ℝ) ^ 2 := by positivity
    nlinarith
  nlinarith

end NumbersT

end New.Strip34.Cover
