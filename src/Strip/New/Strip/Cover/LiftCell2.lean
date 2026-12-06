module

public import Strip.New.Strip.Cover.LiftCell

set_option autoImplicit false

/-! # The cover: the envelope of a rotated cell

The envelope lemmas of
`RotReorderedCellLiftCover` (`liftH`, `lastRowEnv`, `topRowEta`) for one cell. A `RotCellPre` is a
`RotCell` without the envelope `𝔵` and its bound `𝔵_ge`, but with a bound `K` on the fixer factors
over `𝔅`, the neighbourhood inside twice the box and a bound `ξ` on the parabolic letters. Then

* `RotCellPre.env`: the explicit envelope `𝔵 d = 𝔵_⊥ = H² P⁴³ ‖Z‖ · 8/7` on the last row and
  `𝔵 d = η_⊤ + ξ_d` elsewhere, with `H = 45 K` (`liftH`) and `η_⊤ = H² P⁴³ ‖Z‖ (2 ε_⊥) (8/7)²`;
* `RotCellPre.env_ge`: the field `𝔵_ge` of `RotCell` for this envelope (proved);
* `RotCellPre.toRotCell`: the rotated cell;
* `RotCellPre.abs_env_le`, `xη_small_of_εTop`: the `LetterData` fields `abs_𝔵_le` (with
  `xη := topRowEta`, `xξ := ξ`) and `xη_small` (from `N (C ε_⊥ R_A²)² ≤ 1`). -/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Fintype Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

/-- **A rotated cell before its envelope**: `RotCell` minus `𝔵, 𝔵_ge`, plus `K ≥ ‖k_ω‖` on `𝔅`,
`|y_d| ≤ 2 ε_d` on the neighbourhood, and a bound `ξ` on the parabolic letters. -/
structure RotCellPre (𝔰 : Shape) where
  a : Fin (𝔰.ϱ + 1) → ℝ
  a_pos (j : Fin (𝔰.ϱ + 1)) : 0 < a j
  κm : 𝔰.FrameMatrix
  κm_unitary : κm * κmᴴ = 1
  Z_mem : diagonal (fun j ↦ (a j : ℂ)) * κm ∈ 𝔰.openCell
  U₀ : GL (Fin 𝔰.ϱ) ℂ
  U₀_unitary : ((U₀ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U₀ = 1
  Z₀ : 𝔰.FrameMatrix
  Z_eq : diagonal (fun j ↦ (a j : ℂ)) * κm = Z₀ * leviFrame U₀
  𝔅 : Set 𝔰.FixerFactors
  measurableSet_𝔅 : MeasurableSet 𝔅
  𝔅_ne_zero : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ 0
  𝔅_ne_top : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ ⊤
  K : ℝ
  𝔅_norm : ∀ ω ∈ 𝔅, ‖((𝔰.fixerShift ω : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ K
  ε : 𝔰.FrameCoord → ℝ
  ε_pos (d : 𝔰.FrameCoord) : 0 < ε d
  ε_le (d : 𝔰.FrameCoord) : ε d ≤ 1
  h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1
  h_last : (∑ c, (ε (0, 𝔰.top, c) + ε (1, 𝔰.top, c))) *
      (16 / 15 * ‖(diagonal (fun j ↦ (a j : ℂ)) * κm)⁻¹‖) ≤
    oneSubNormSqInvCorner (diagonal (fun j ↦ (a j : ℂ)) * κm) / 12
  α : (𝔰.FrameCoord → ℝ) → GL (Fin 𝔰.ϱ) ℂ
  β : (𝔰.FrameCoord → ℝ) → Fin 𝔰.ϱ → ℂ
  Lf_meas : Measurable ↿(rotLift (diagonal (fun j ↦ (a j : ℂ)) * κm) 1 1 U₀ α β)
  nbhd : Set (𝔰.FrameCoord → ℝ)
  isOpen_nbhd : IsOpen nbhd
  box_subset : Set.Icc 0 ε ⊆ nbhd
  nbhd_le : ∀ y ∈ nbhd, ∀ d, |y d| ≤ 2 * ε d
  α_eq : ∀ y ∈ nbhd,
    (α y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = blockCLM (1 + frameCoordEquiv 𝔰 y)
  β_eq : ∀ y ∈ nbhd, β y = columnCLM (frameCoordEquiv 𝔰 y)
  isUnit_M : ∀ y ∈ nbhd, IsUnit (1 + topPart (frameCoordEquiv 𝔰 y))
  P : ℝ
  P_ge : 8 ≤ P
  cell : ∀ y ∈ nbhd, IsBoundedInCell (perpChart (diagonal (fun j ↦ (a j : ℂ)) * κm) y) P
  ξ : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ
  ξ_ge : ∀ d, ∀ y ∈ nbhd, ∀ d' c',
    ‖parabLetter (α y) (β y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
      (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ ≤ ξ d d' c'
  J : ℝ≥0∞
  J_ne_top : J ≠ ⊤
  J_ge : ∀ x ∈ Set.Icc 0 ε,
    ENNReal.ofReal (‖((α x : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) ≤ J

namespace RotCellPre

variable {𝔰 : Shape} (C : RotCellPre 𝔰)

/-- The rotated chart base `Z = diag(a) κ`. -/
abbrev Z : 𝔰.FrameMatrix := diagonal (fun j ↦ (C.a j : ℂ)) * C.κm

lemma sum_eps_le : ∑ d, C.ε d ≤ 1 / 16 := by
  have h := C.h_all
  have hs : 0 ≤ ∑ d, C.ε d := Finset.sum_nonneg fun d _ ↦ (C.ε_pos d).le
  have h1 : (1 : ℝ) ≤ (𝔰.ϱ : ℝ) + 1 := by linarith [(Nat.cast_nonneg 𝔰.ϱ : (0 : ℝ) ≤ 𝔰.ϱ)]
  nlinarith

lemma entrySum_le_nbhd {y : 𝔰.FrameCoord → ℝ} (hy : y ∈ C.nbhd) : entrySum y ≤ 1 / 8 := by
  calc entrySum y ≤ ∑ d, |y d| := entrySum_le y
    _ ≤ ∑ d, 2 * C.ε d := Finset.sum_le_sum fun d _ ↦ C.nbhd_le y hy d
    _ = 2 * ∑ d, C.ε d := by rw [Finset.mul_sum]
    _ ≤ 1 / 8 := by linarith [C.sum_eps_le]

lemma norm_invM_le {y : 𝔰.FrameCoord → ℝ} (hy : y ∈ C.nbhd) :
    ‖(1 + topPart (frameCoordEquiv 𝔰 y))⁻¹‖ ≤ 8 / 7 := by
  have hT : ‖topPart (frameCoordEquiv 𝔰 y)‖ ≤ 1 / 8 :=
    (norm_topPart_le_sum _).trans (C.entrySum_le_nbhd hy)
  have := norm_inv_one_add_le hT (by norm_num)
  norm_num at this ⊢; exact this

lemma norm_α_sub_one_le {y : 𝔰.FrameCoord → ℝ} (hy : y ∈ C.nbhd) :
    ‖((C.α y : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) - 1‖ ≤ 1 / 8 := by
  rw [C.α_eq y hy, map_add, blockCLM_one, add_sub_cancel_left]
  exact (norm_blockCLM_le y).trans (C.entrySum_le_nbhd hy)

lemma norm_leviElement_α_le {y : 𝔰.FrameCoord → ℝ} (hy : y ∈ C.nbhd) :
    ‖((leviElement (C.α y) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 4 / 3 := by
  refine (norm_leviMatrix_of_le (C.norm_α_sub_one_le hy) (by norm_num)).trans ?_
  norm_num

lemma norm_liftColumn_β_le {y : 𝔰.FrameCoord → ℝ} (hy : y ∈ C.nbhd) :
    ‖((liftColumn (C.β y) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 4 / 3 := by
  rw [val_liftColumn, C.β_eq y hy]
  have h := (norm_colVec_columnCLM_le y).trans (C.entrySum_le_nbhd hy)
  have h0 := norm_nonneg (colVec (columnCLM (frameCoordEquiv 𝔰 y)))
  refine (norm_colN_le _).trans ?_
  nlinarith

/-- **The bound `H = 45 K` on the lift element** `n(β) (ℓ₀⁻¹ k_ω ℓ₀) ℓ(α)`. -/
def liftH : ℝ := 45 * C.K

theorem norm_lift_le {ω : 𝔰.FixerFactors} (hω : ω ∈ C.𝔅) {y : 𝔰.FrameCoord → ℝ}
    (hy : y ∈ C.nbhd) :
    ‖((liftColumn (C.β y) * conjShift C.U₀ ω * leviElement (C.α y) :
        𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ C.liftH := by
  have hK := C.𝔅_norm ω hω
  have hK0 : 0 ≤ C.K := (norm_nonneg _).trans hK
  have hl := norm_leviMatrix_unitary_le C.U₀_unitary
  have hli := norm_leviElement_inv_unitary_le C.U₀_unitary
  have hn := C.norm_liftColumn_β_le hy
  have ha := C.norm_leviElement_α_le hy
  simp only [conjShift, Subgroup.coe_mul, Units.val_mul]
  grw [l2_opNorm_mul, l2_opNorm_mul, l2_opNorm_mul, l2_opNorm_mul]
  have hl' : ‖((leviElement C.U₀ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ 5 := hl
  calc _ ≤ (4 / 3) * (5 * C.K * 5) * (4 / 3) := by gcongr
    _ ≤ C.liftH := by unfold liftH; nlinarith

/-- The last-row envelope `𝔵_⊥ = H² P⁴³ ‖Z‖ · 8/7`. -/
def lastRowEnv : ℝ := C.liftH ^ 2 * (C.P ^ 43 * (‖C.Z‖ * (8 / 7)))

/-- The last-row sides `ε_⊥`. -/
def εTop : ℝ := ∑ c, (C.ε (0, 𝔰.top, c) + C.ε (1, 𝔰.top, c))

lemma εTop_nonneg : 0 ≤ C.εTop :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (C.ε_pos _).le (C.ε_pos _).le

/-- The top-row η-envelope `η_⊤ = H² P⁴³ ‖Z‖ (2 ε_⊥) (8/7)²`. -/
def topRowEta : ℝ := C.liftH ^ 2 * (C.P ^ 43 * (‖C.Z‖ * (2 * C.εTop) * (8 / 7) ^ 2))

lemma topRowEta_nonneg : 0 ≤ C.topRowEta := by
  have hP : 0 ≤ C.P := by linarith [C.P_ge]
  unfold topRowEta
  have := C.εTop_nonneg
  positivity

/-- **The explicit envelope**: `𝔵_⊥` on the last row, `η_⊤ + ξ_d` elsewhere. -/
def env (d : 𝔰.FrameCoord) (d' c' : 𝔰.BesselIndex) : ℝ :=
  if lastRow 𝔰 d then C.lastRowEnv else C.topRowEta + C.ξ d d' c'

/-- **`𝔵_ge` for the explicit envelope** (`lastRow_envelope_le`, `norm_perpChartDeriv_top_le`). -/
theorem env_ge : ∀ ω ∈ C.𝔅, ∀ d, ∀ y ∈ C.nbhd, ∀ d' c',
    ‖((liftColumn (C.β y) * conjShift C.U₀ ω * leviElement (C.α y) : 𝔰.G₁) :
        Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ^ 2 *
        (C.P ^ 43 * ‖perpChartDeriv C.Z y d‖) +
      ‖parabLetter (C.α y) (C.β y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
        (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ ≤ C.env d d' c' := by
  intro ω hω d y hy d' c'
  have hP : 0 ≤ C.P := by linarith [C.P_ge]
  have hH := C.norm_lift_le hω hy
  unfold env
  split_ifs with hd
  · refine (RealPlace.lastRow_envelope_le C.Z y hd _ _ _ hP d' c').trans ?_
    unfold lastRowEnv
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hH 2)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (C.norm_invM_le hy) (norm_nonneg _))
        (by positivity))
      (by positivity) (by have := (norm_nonneg _).trans hH; positivity)
  · refine add_le_add ?_ (C.ξ_ge d y hy d' c')
    have hM := C.norm_invM_le hy
    have hE : ∑ b, ‖frameCoordEquiv 𝔰 y (Fin.last 𝔰.ϱ) b‖ ≤ 2 * C.εTop := by
      unfold εTop
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [frameCoordEquiv_apply]
      have h0 := C.nbhd_le y hy (0, Fin.last 𝔰.ϱ, b)
      have h1 := C.nbhd_le y hy (1, Fin.last 𝔰.ϱ, b)
      grw [norm_add_le, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, h0, h1]
      simp only [Shape.top]; linarith
    have hD := norm_perpChartDeriv_top_le C.Z y hd (C.isUnit_M y hy)
    have hM0 := norm_nonneg (1 + topPart (frameCoordEquiv 𝔰 y))⁻¹
    unfold topRowEta
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hH 2) ?_ (by positivity)
      (by have := (norm_nonneg _).trans hH; positivity)
    refine mul_le_mul_of_nonneg_left (hD.trans ?_) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
      (pow_le_pow_left₀ hM0 hM 2) (by positivity)
      (mul_nonneg (norm_nonneg _) (mul_nonneg zero_le_two C.εTop_nonneg))

/-- **The rotated cell** with the explicit envelope. -/
def toRotCell : RotCell 𝔰 where
  a := C.a
  a_pos := C.a_pos
  κm := C.κm
  κm_unitary := C.κm_unitary
  Z_mem := C.Z_mem
  U₀ := C.U₀
  U₀_unitary := C.U₀_unitary
  Z₀ := C.Z₀
  Z_eq := C.Z_eq
  𝔅 := C.𝔅
  measurableSet_𝔅 := C.measurableSet_𝔅
  𝔅_ne_zero := C.𝔅_ne_zero
  𝔅_ne_top := C.𝔅_ne_top
  ε := C.ε
  ε_pos := C.ε_pos
  ε_le := C.ε_le
  h_all := C.h_all
  h_last := C.h_last
  α := C.α
  β := C.β
  Lf_meas := C.Lf_meas
  nbhd := C.nbhd
  isOpen_nbhd := C.isOpen_nbhd
  box_subset := C.box_subset
  α_eq := C.α_eq
  β_eq := C.β_eq
  isUnit_M := C.isUnit_M
  P := C.P
  P_ge := C.P_ge
  cell := C.cell
  𝔵 := C.env
  𝔵_ge := C.env_ge
  J := C.J
  J_ne_top := C.J_ne_top
  J_ge := C.J_ge

/-- **`xη_small` from the last-row sides**: `N (C ε_⊥ R_A²)² ≤ 1` with `C = (128/49) H² P⁴³ ‖Z‖`. -/
theorem xη_small_of_εTop {RA : ℝ}
    (hε : (card 𝔰.ConvolutionDerivIndex : ℝ) *
      ((128 / 49) * C.liftH ^ 2 * C.P ^ 43 * ‖C.Z‖ * C.εTop * RA ^ 2) ^ 2 ≤ 1) :
    (card 𝔰.ConvolutionDerivIndex : ℝ) * (C.topRowEta * RA ^ 2) ^ 2 ≤ 1 := by
  refine le_of_eq_of_le ?_ hε
  unfold topRowEta; ring_nf

end RotCellPre

/-! ### The standard chart of a cell: `nbhd`, `α`, `β`, `isUnit_M`, `J` -/

section StdChart

variable {𝔰 : Shape}

/-- The standard neighbourhood `∏_d (−ε_d, 2ε_d)` of the box. -/
def boxNbhd (ε : 𝔰.FrameCoord → ℝ) : Set (𝔰.FrameCoord → ℝ) :=
  {y | ∀ d, -ε d < y d ∧ y d < 2 * ε d}

lemma isOpen_boxNbhd (ε : 𝔰.FrameCoord → ℝ) : IsOpen (boxNbhd ε) := by
  have : boxNbhd ε = ⋂ d, {y : 𝔰.FrameCoord → ℝ | -ε d < y d ∧ y d < 2 * ε d} := by
    ext y; simp [boxNbhd]
  rw [this]
  exact isOpen_iInter_of_finite fun d ↦
    (isOpen_lt continuous_const (continuous_apply d)).inter
      (isOpen_lt (continuous_apply d) continuous_const)

lemma box_subset_boxNbhd {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d) :
    Set.Icc 0 ε ⊆ boxNbhd ε := fun y hy d ↦ by
  have h1 : 0 ≤ y d := hy.1 d
  have h2 : y d ≤ ε d := hy.2 d
  have h3 := hε d
  constructor <;> linarith

lemma abs_le_of_mem_boxNbhd {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d) {y : 𝔰.FrameCoord → ℝ}
    (hy : y ∈ boxNbhd ε) (d : 𝔰.FrameCoord) : |y d| ≤ 2 * ε d := by
  rw [abs_le]; constructor <;> linarith [(hy d).1, (hy d).2, hε d]

lemma entrySum_le_of_boxNbhd {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1) {y : 𝔰.FrameCoord → ℝ}
    (hy : y ∈ boxNbhd ε) : entrySum y ≤ 1 / 8 := by
  have hs : 0 ≤ ∑ d, ε d := Finset.sum_nonneg fun d _ ↦ (hε d).le
  have h1 : (1 : ℝ) ≤ (𝔰.ϱ : ℝ) + 1 := by linarith [(Nat.cast_nonneg 𝔰.ϱ : (0 : ℝ) ≤ 𝔰.ϱ)]
  have h16 : ∑ d, ε d ≤ 1 / 16 := by nlinarith
  calc entrySum y ≤ ∑ d, |y d| := entrySum_le y
    _ ≤ ∑ d, 2 * ε d := Finset.sum_le_sum fun d _ ↦ abs_le_of_mem_boxNbhd hε hy d
    _ = 2 * ∑ d, ε d := by rw [Finset.mul_sum]
    _ ≤ 1 / 8 := by linarith

/-- A square matrix within `1` of the identity (operator norm) is a unit. -/
lemma isUnit_of_norm_sub_one_lt {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℂ} (h : ‖A - 1‖ < 1) : IsUnit A := by
  have h' : ‖1 - A‖ < 1 := by rwa [norm_sub_rev]
  simpa using (Units.oneSub (1 - A) h').isUnit

lemma isUnit_of_norm_sub_one_lt' {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (h : ‖A - 1‖ < 1) : IsUnit A := by
  cases isEmpty_or_nonempty m
  · exact (Matrix.isUnit_iff_isUnit_det A).2 (by simp [Matrix.det_isEmpty])
  · exact isUnit_of_norm_sub_one_lt h

open Classical in
/-- The standard chart `α(y) = blockCLM(1 + E(y))` (as a unit where it is one, `1` elsewhere). -/
def stdα (y : 𝔰.FrameCoord → ℝ) : GL (Fin 𝔰.ϱ) ℂ :=
  if h : IsUnit (blockCLM (1 + frameCoordEquiv 𝔰 y)) then h.unit else 1

/-- The standard chart `β(y) = columnCLM(E(y))`. -/
def stdβ (y : 𝔰.FrameCoord → ℝ) : Fin 𝔰.ϱ → ℂ := columnCLM (frameCoordEquiv 𝔰 y)

lemma isUnit_blockCLM_of_entrySum {y : 𝔰.FrameCoord → ℝ} (hy : entrySum y ≤ 1 / 8) :
    IsUnit (blockCLM (1 + frameCoordEquiv 𝔰 y)) := by
  refine isUnit_of_norm_sub_one_lt' ?_
  rw [map_add, blockCLM_one, add_sub_cancel_left]
  exact (norm_blockCLM_le y).trans_lt (by linarith)

lemma stdα_eq {y : 𝔰.FrameCoord → ℝ} (hy : entrySum y ≤ 1 / 8) :
    (stdα y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = blockCLM (1 + frameCoordEquiv 𝔰 y) := by
  unfold stdα
  rw [dif_pos (isUnit_blockCLM_of_entrySum hy)]
  rfl

lemma isUnit_M_of_entrySum {y : 𝔰.FrameCoord → ℝ} (hy : entrySum y ≤ 1 / 8) :
    IsUnit (1 + topPart (frameCoordEquiv 𝔰 y)) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_one_add
    ((norm_topPart_le_sum _).trans_lt (by unfold entrySum at hy; linarith)))

/-- The Jacobian bound of the standard chart: `|det α| ≤ ϱ! (9/8)^ϱ` (Hadamard, entries `≤ 9/8`). -/
def stdJ (𝔰 : Shape) : ℝ≥0∞ :=
  ENNReal.ofReal (((𝔰.ϱ.factorial : ℝ) * (9 / 8) ^ 𝔰.ϱ) ^ (2 * 𝔰.k + 2 * 𝔰.ϱ))

lemma norm_det_stdα_le {y : 𝔰.FrameCoord → ℝ} (hy : entrySum y ≤ 1 / 8) :
    ‖((stdα y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ≤ (𝔰.ϱ.factorial : ℝ) * (9 / 8) ^ 𝔰.ϱ := by
  have hA : ‖(stdα y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)‖ ≤ 9 / 8 := by
    rw [stdα_eq hy]
    have h1 : ‖blockCLM (1 + frameCoordEquiv 𝔰 y) - 1‖ ≤ 1 / 8 := by
      rw [map_add, blockCLM_one, add_sub_cancel_left]
      exact (norm_blockCLM_le y).trans hy
    have h2 : ‖(1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)‖ ≤ 1 := by
      cases isEmpty_or_nonempty (Fin 𝔰.ϱ)
      · simp [Subsingleton.elim (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) 0]
      · simp
    calc ‖blockCLM (1 + frameCoordEquiv 𝔰 y)‖
        = ‖(blockCLM (1 + frameCoordEquiv 𝔰 y) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ 1 / 8 + 1 := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = 9 / 8 := by norm_num
  have h := Matrix.det_le (A := (stdα y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)) (abv := (NormedField.toMulRingNorm ℂ).toAbsoluteValue)
    (x := 9 / 8) fun i j ↦ (norm_apply_le_l2_opNorm _ i j).trans hA
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

lemma stdJ_ge {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d)
    (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1) :
    ∀ x ∈ Set.Icc 0 ε,
      ENNReal.ofReal (‖((stdα x : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) ≤
        stdJ 𝔰 := fun x hx ↦
  ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (norm_det_stdα_le (entrySum_le_of_boxNbhd hε h_all (box_subset_boxNbhd hε hx))) _)

end StdChart

/-- **The standard rotated cell**: `nbhd = ∏(−ε, 2ε)`, `α = stdα`, `β = stdβ`, `J = stdJ`, so
`α_eq, β_eq, isUnit_M, nbhd_le, box_subset, isOpen_nbhd, J_ge` are proved. The remaining inputs are
the base data, `h_all, h_last`, `Lf_meas`, the cell bound `P`, the letter bound `ξ` and `K`. -/
def RotCellPre.std {𝔰 : Shape} (a : Fin (𝔰.ϱ + 1) → ℝ) (a_pos : ∀ j, 0 < a j)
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
    RotCellPre 𝔰 where
  a := a
  a_pos := a_pos
  κm := κm
  κm_unitary := κm_unitary
  Z_mem := Z_mem
  U₀ := U₀
  U₀_unitary := U₀_unitary
  Z₀ := Z₀
  Z_eq := Z_eq
  𝔅 := 𝔅
  measurableSet_𝔅 := measurableSet_𝔅
  𝔅_ne_zero := 𝔅_ne_zero
  𝔅_ne_top := 𝔅_ne_top
  K := K
  𝔅_norm := 𝔅_norm
  ε := ε
  ε_pos := ε_pos
  ε_le := ε_le
  h_all := h_all
  h_last := h_last
  α := stdα
  β := stdβ
  Lf_meas := Lf_meas
  nbhd := boxNbhd ε
  isOpen_nbhd := isOpen_boxNbhd ε
  box_subset := box_subset_boxNbhd ε_pos
  nbhd_le := fun y hy d ↦ abs_le_of_mem_boxNbhd ε_pos hy d
  α_eq := fun y hy ↦ stdα_eq (entrySum_le_of_boxNbhd ε_pos h_all hy)
  β_eq := fun _ _ ↦ rfl
  isUnit_M := fun y hy ↦ isUnit_M_of_entrySum (entrySum_le_of_boxNbhd ε_pos h_all hy)
  P := P
  P_ge := P_ge
  cell := cell
  ξ := ξ
  ξ_ge := ξ_ge
  J := stdJ 𝔰
  J_ne_top := ENNReal.ofReal_ne_top
  J_ge := stdJ_ge ε_pos h_all

/-! ### (MB): the tube mass from a fibre bound -/

section TubeMass

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- The unit tube mass is `∫_A ‖W‖²`. -/
lemma tubeMeas_univ (X : BesselSystem 𝔰 b f) (A : Set 𝔰.G₁) :
    tubeMeas X A 1 .univ = ∫⁻ y, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 := by
  rw [tubeMeas, one_smul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

end TubeMass

end New.Strip34.Cover
