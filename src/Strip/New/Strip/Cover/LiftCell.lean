module

public import Strip.New.Strip.Cover.Interface
public import Strip.New.Strip.Cover.Ledger
public import Strip.New.Strip.RotatedCover

set_option autoImplicit false

/-! # The cover: the rotated class lift (Theorem A per class)

A class region `Ω` (taken abstractly) gets a
`ClassLift` from

* a **rotated cell** `RotCell` (the per-cell analytic data of `RotReorderedCellLiftCover`, one cell,
  no cut, no types, no capture): chart base `Z = diag(a) κ = Z₀ · leviFrame U₀`, the base `𝔅`, the
  box `ε`, the chart maps `α, β`, the cell bound `P`, the envelope `𝔵` and the Jacobian bound `J`.
  From it the Theorem A fields `Lf, Lf_zero, der, 𝔳, box` are *proved* (`rotLift_zero`,
  `der_rotLift_split`, `hBox_rotLift`, with `s₁ = f₁ = 1` by cf175daa7) — this is the
  `RotReorderedCellLiftCover`-free "Levi-ball base ⇒ lift" lemma of the plan;
* the class data `RotClassLift` on top of the cell: shift data at `Z₀`, the tube `A` in the
  eigenframe (`g₀ = ℓ(U₀)`), the tube capture of `Ω`, the letter data, and the **three numeric
  inputs of (LB)**: `∏ 2/ε ≤ letterBound`, `det(1+Q)^k ≤ letterBound`, `|𝔵_⊥| ≤ perpBound`, plus
  `1 ≤ R_A ≤ T⁹` and the (MB) tube mass.

The (LB) row is then a theorem: `LetterData.const ≤ LiftBound` (`const_le_liftBound`), using only
`r, n ≤ b`, `b ≥ 1000`, `ρ, T ≥ 1` (`card ConvolutionDerivIndex = r⁴`, `2n` last-row coordinates).

The headline is `RotClassLift.toClassLift : RotClassLift D v γ Ω → 1 ≤ T γ → ClassLift D v γ Ω`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ProbabilityTheory Measure Matrix Fintype

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.AvgC Matrix.Norms.L2Operator

/-! ### (LB) in closed form -/

section LetterNumbers

variable {P : Parameters} (D : Data P)

/-- The per-factor budget of `∏ 2/ε` and of `det(1+Q)^k`: `T^{1000n} ρ^{100n²} b^{10⁶n³}`
(paper: the `2n` last-row sides carry `T^{O(1)}` each, the other `2n² − 2n` sides are `κ`-poly;
`det(1+Q) ≤ T^{O(1)}` raised to `k = 2ϱ`). -/
def letterBound (γ : D.shape.G₁) : ℝ :=
  T D γ ^ (1000 * n D) * ρ D ^ (200 * n D ^ 2) * D.filling.b ^ (1000000 * n D ^ 3)

/-- The earlier letter bound (`ρ^{100n²}`), kept for the old proofs. -/
def letterBound₀ (γ : D.shape.G₁) : ℝ :=
  T D γ ^ (1000 * n D) * ρ D ^ (100 * n D ^ 2) * D.filling.b ^ (1000000 * n D ^ 3)

/-- The budget of the last-row envelope `𝔵_⊥ = H² P⁴³ ‖Z‖ · 8/7`: `T^{1000} ρ^{100n} b^{10⁶n²}`. -/
def perpBound (γ : D.shape.G₁) : ℝ :=
  T D γ ^ 1000 * ρ D ^ (100 * n D) * D.filling.b ^ (1000000 * n D ^ 2)

lemma n_eq : n D = D.shape.ϱ + 1 := rfl

lemma thousand_le_b : (1000 : ℝ) ≤ D.filling.b := by
  have h := kappa_le_b D
  have hn : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have h0 := Nhat_nonneg D
  have h1 : (1 : ℝ) ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ (n D : ℝ) ^ 2 := one_le_pow₀ hn
  nlinarith

lemma one_le_b : (1 : ℝ) ≤ D.filling.b := by linarith [thousand_le_b D]

lemma one_le_ρ : (1 : ℝ) ≤ ρ D := by
  show (1 : ℝ) ≤ D.filling.b ^ (37 * D.shape.n)
  exact one_le_pow₀ (one_le_b D)

/-- **The re-freeze is monotone**: `letterBound₀ ≤ letterBound`. -/
lemma letterBound₀_le {γ : D.shape.G₁} (hT : 1 ≤ T D γ) : letterBound₀ D γ ≤ letterBound D γ := by
  unfold letterBound₀ letterBound
  have hρ := one_le_ρ D
  have hb := one_le_b D
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ ?_)
    (pow_nonneg (by linarith) _)) (pow_nonneg (by linarith) _)
  exact Nat.mul_le_mul_right _ (by norm_num)

lemma r_le_b : (D.shape.r : ℝ) ≤ D.filling.b := by
  have hr' : ∀ 𝔰 : Shape, 𝔰.r = 2 * 𝔰.ϱ + 1 + 𝔰.k := fun 𝔰 ↦ by
    show card 𝔰.BesselIndex = _; simp +arith
  have hr := hr' D.shape
  have h := Nhat_add_one_le_b D
  unfold Nhat at h
  rw [n_eq] at h
  rw [hr]
  push_cast at h ⊢
  have hϱ : (0 : ℝ) ≤ D.shape.ϱ := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ D.shape.k := Nat.cast_nonneg _
  nlinarith

lemma n_le_b : (n D : ℝ) ≤ D.filling.b := by linarith [n_add_one_le_b D]

lemma card_convolutionDerivIndex :
    (card D.shape.ConvolutionDerivIndex : ℝ) = (D.shape.r : ℝ) ^ 4 := by
  simp only [Shape.r, Fintype.card_prod]
  push_cast; ring

lemma card_frameCoord : card D.shape.FrameCoord = 2 * n D ^ 2 := by
  simp only [Shape.FrameCoord, Fintype.card_prod, Fintype.card_fin]
  rw [n_eq]; ring

/-- `C = letterConst ≤ (1 + M)² b¹¹ ρ⁴`. -/
lemma letterConst_le {M : ℝ} (hM : 0 ≤ M) :
    letterConst D.shape (ρ D) M ≤ (1 + M) ^ 2 * (D.filling.b ^ 11 * ρ D ^ 4) := by
  have hb := thousand_le_b D
  have hb1 := one_le_b D
  have hρ := one_le_ρ D
  have hr := r_le_b D
  have hn := n_le_b D
  have hr0 : (0 : ℝ) ≤ D.shape.r := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n D := Nat.cast_nonneg _
  have hN : (card D.shape.ConvolutionDerivIndex : ℝ) ≤ D.filling.b ^ 4 := by
    rw [card_convolutionDerivIndex]; exact pow_le_pow_left₀ hr0 hr 4
  have hr2 : (D.shape.r : ℝ) ^ 2 ≤ D.filling.b ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hn4 : (D.shape.n : ℝ) ^ 4 ≤ D.filling.b ^ 4 := pow_le_pow_left₀ hn0 hn 4
  set X : ℝ := D.filling.b ^ 10 * ρ D ^ 4 with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hρ)
  have hρ4 : (0 : ℝ) ≤ ρ D ^ 4 := by positivity
  have hinner : 1 + (D.shape.r : ℝ) ^ 2 * letterBudgetConst D.shape (ρ D) ≤ 5 * (D.filling.b ^ 6 * ρ D ^ 4) := by
    unfold letterBudgetConst
    have h6 : (1 : ℝ) ≤ D.filling.b ^ 6 * ρ D ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hρ)
    calc 1 + (D.shape.r : ℝ) ^ 2 * (4 * (D.shape.n : ℝ) ^ 4 * ρ D ^ 4)
        ≤ 1 + D.filling.b ^ 2 * (4 * D.filling.b ^ 4 * ρ D ^ 4) := by gcongr
      _ = 1 + 4 * (D.filling.b ^ 6 * ρ D ^ 4) := by ring
      _ ≤ 5 * (D.filling.b ^ 6 * ρ D ^ 4) := by linarith
  have hin0 : 0 ≤ 1 + (D.shape.r : ℝ) ^ 2 * letterBudgetConst D.shape (ρ D) := by
    unfold letterBudgetConst; positivity
  unfold letterConst
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  calc 1 + 2 * (card D.shape.ConvolutionDerivIndex : ℝ) * M ^ 2 *
        (1 + (D.shape.r : ℝ) ^ 2 * letterBudgetConst D.shape (ρ D))
      ≤ 1 + 2 * D.filling.b ^ 4 * M ^ 2 * (5 * (D.filling.b ^ 6 * ρ D ^ 4)) := by gcongr
    _ = 1 + 10 * M ^ 2 * X := by rw [hX]; ring
    _ ≤ 10 * (1 + M) ^ 2 * X := by nlinarith
    _ ≤ (1 + M) ^ 2 * (D.filling.b * X) := by
        have : (0 : ℝ) ≤ (1 + M) ^ 2 * X := by positivity
        nlinarith
    _ = (1 + M) ^ 2 * (D.filling.b ^ 11 * ρ D ^ 4) := by rw [hX]; ring

/-- `𝔎_⊥ = perpConst ≤ (1 + M)² · b⁸ T³⁶ X²` for `R_A ≤ T⁹`, `|𝔵_⊥| ≤ X`, `1 ≤ X`. -/
lemma perpConst_le {γ : D.shape.G₁} (hT : 1 ≤ T D γ) {M RA XP X : ℝ} (hM : 0 ≤ M)
    (hRA0 : 0 ≤ RA) (hRA : RA ≤ T D γ ^ 9) (hXP : |XP| ≤ X) (hX : 1 ≤ X) :
    perpConst D.shape RA M XP ≤ (1 + M) ^ 2 * (D.filling.b ^ 8 * T D γ ^ 36 * X ^ 2) := by
  have hb1 := one_le_b D
  have hr0 : (0 : ℝ) ≤ D.shape.r := Nat.cast_nonneg _
  have hN : (card D.shape.ConvolutionDerivIndex : ℝ) ^ 2 ≤ D.filling.b ^ 8 := by
    rw [card_convolutionDerivIndex, ← pow_mul]; exact pow_le_pow_left₀ (by positivity) (r_le_b D) 8
  have hR4 : (RA ^ 2 * XP) ^ 2 ≤ T D γ ^ 36 * X ^ 2 := by
    rw [mul_pow, ← pow_mul, show T D γ ^ 36 = (T D γ ^ 9) ^ (2 * 2) by rw [← pow_mul]]
    have h1 : XP ^ 2 ≤ X ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hXP 2
    exact mul_le_mul (pow_le_pow_left₀ hRA0 hRA _) h1 (sq_nonneg _) (by positivity)
  set Y : ℝ := D.filling.b ^ 8 * T D γ ^ 36 * X ^ 2 with hY
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hT)) (one_le_pow₀ hX)
  unfold perpConst
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  calc 1 + (card D.shape.ConvolutionDerivIndex : ℝ) ^ 2 * M ^ 2 * (RA ^ 2 * XP) ^ 2
      ≤ 1 + D.filling.b ^ 8 * M ^ 2 * (T D γ ^ 36 * X ^ 2) := by gcongr
    _ = 1 + M ^ 2 * Y := by rw [hY]; ring
    _ ≤ (1 + M) ^ 2 * Y := by nlinarith

end LetterNumbers

/-! ### One rotated cell: the Theorem A lift -/

/-- **A rotated cell** (one cell of `RotReorderedCellLiftCover`, without cut, types or capture):
the chart base `Z = diag(a) κ = Z₀ · leviFrame U₀`, the base `𝔅` (Haar density `c = 𝗀(Z)/2`), the
box `ε`, the reordered chart maps `α, β` on the neighbourhood, the cell bound `P`, an envelope `𝔵`
of the (H-der) letters and a bound `J` on the Jacobian of `α`. -/
structure RotCell (𝔰 : Shape) where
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
  α_eq : ∀ y ∈ nbhd,
    (α y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = blockCLM (1 + frameCoordEquiv 𝔰 y)
  β_eq : ∀ y ∈ nbhd, β y = columnCLM (frameCoordEquiv 𝔰 y)
  isUnit_M : ∀ y ∈ nbhd, IsUnit (1 + topPart (frameCoordEquiv 𝔰 y))
  P : ℝ
  P_ge : 8 ≤ P
  cell : ∀ y ∈ nbhd, IsBoundedInCell (perpChart (diagonal (fun j ↦ (a j : ℂ)) * κm) y) P
  𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ
  𝔵_ge : ∀ ω ∈ 𝔅, ∀ d, ∀ y ∈ nbhd, ∀ d' c',
    ‖((liftColumn (β y) * conjShift U₀ ω * leviElement (α y) : 𝔰.G₁) :
        Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ^ 2 *
        (P ^ 43 * ‖perpChartDeriv (diagonal (fun j ↦ (a j : ℂ)) * κm) y d‖) +
      ‖parabLetter (α y) (β y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
        (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ ≤ 𝔵 d d' c'
  J : ℝ≥0∞
  J_ne_top : J ≠ ⊤
  J_ge : ∀ x ∈ Set.Icc 0 ε,
    ENNReal.ofReal (‖((α x : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) ≤ J

namespace RotCell

variable {𝔰 : Shape} (C : RotCell 𝔰)

/-- The rotated chart base `Z = diag(a) κ`. -/
abbrev Z : 𝔰.FrameMatrix := diagonal (fun j ↦ (C.a j : ℂ)) * C.κm

/-- The Haar density parameter `c = 𝗀(Z)/2`. -/
abbrev c : ℝ := gramDiscReal C.Z / 2

/-- The lift `rotLift Z 1 1 U₀ α β`. -/
abbrev Lf : (𝔰.FrameCoord → ℝ) → 𝔰.FixerFactors → 𝔰.G₁ := rotLift C.Z 1 1 C.U₀ C.α C.β

lemma Z₀_mem : C.Z₀ ∈ 𝔰.openCell :=
  (mul_leviFrame_mem_openCell_iff C.U₀ C.U₀_unitary).1 (C.Z_eq ▸ C.Z_mem)

lemma rot_eq : 1 * gramSection C.Z * 1 = gramSection C.Z₀ * leviElement C.U₀ := by
  rw [mul_one, one_mul, show C.Z = C.Z₀ * leviFrame C.U₀ from C.Z_eq,
    gramSection_mul_leviFrame C.Z₀_mem C.U₀_unitary]

/-- `𝗀(Z) = 𝗀(Z₀)`. -/
lemma gramDiscReal_Z : gramDiscReal C.Z = gramDiscReal C.Z₀ := by
  rw [show C.Z = C.Z₀ * leviFrame C.U₀ from C.Z_eq]
  exact gramDiscReal_mul_leviFrame (mem_openCell.1 C.Z₀_mem).1 C.U₀ C.U₀_unitary

lemma zero_mem_nbhd : (0 : 𝔰.FrameCoord → ℝ) ∈ C.nbhd :=
  C.box_subset ⟨le_rfl, fun d ↦ (C.ε_pos d).le⟩

lemma α_zero : C.α 0 = 1 := by
  ext1
  rw [C.α_eq 0 C.zero_mem_nbhd, map_zero, add_zero]
  ext i j
  change (1 : 𝔰.FrameMatrix) (Fin.castSucc i) (Fin.castSucc j) =
    (1 : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) i j
  simp [Matrix.one_apply]

lemma β_zero : C.β 0 = 0 := by
  rw [C.β_eq 0 C.zero_mem_nbhd, map_zero, map_zero]

/-- The (H-box) constant `𝔳 = J |det Z|^{−2n} ∏_{i<j} π (a_j / (7n a_i))²`. -/
def 𝔳 : ℝ≥0∞ :=
  C.J * (ENNReal.ofReal ((‖C.Z.det‖ ^ (2 * (𝔰.ϱ + 1)))⁻¹) *
    ENNReal.ofReal (∏ q : {q : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // q.1 < q.2},
      Real.pi * (C.a q.1.2 / (7 * ((𝔰.ϱ : ℝ) + 1) * C.a q.1.1)) ^ 2))

lemma 𝔳_ne_top : C.𝔳 ≠ ⊤ :=
  ENNReal.mul_ne_top C.J_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

/-- `Lf (0, ω) = γ_{Z₀} k_ω ℓ₀`. -/
lemma Lf_zero (ω : 𝔰.FixerFactors) :
    C.Lf 0 ω = gramSection C.Z₀ * 𝔰.fixerShift ω * leviElement C.U₀ :=
  rotLift_zero C.rot_eq C.α_zero C.β_zero ω

/-- **(H-der)** of the cell lift (`der_rotLift_split` with `s₁ = f₁ = 1`). -/
theorem der : ∀ ω ∈ C.𝔅, ∀ d x t', Function.update x d t' ∈ C.nbhd →
    ∃ A' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
      HasDerivAt (fun s' : ℝ ↦ ((C.Lf (Function.update x d s') ω : 𝔰.G₁) :
        Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
        ((C.Lf (Function.update x d t') ω : 𝔰.G₁) * A') t' ∧
      ∀ d' c', ‖A' d' c'‖ ≤ C.𝔵 d d' c' :=
  der_rotLift_split C.Z 1 (one_mem _) C.U₀ C.isOpen_nbhd C.α_eq C.β_eq C.isUnit_M C.P_ge C.cell
    (fun ω hω d y hy d' c' ↦ by rw [one_mul]; exact C.𝔵_ge ω hω d y hy d' c')

/-- **(H-box)** of the cell lift (`hBox_rotLift`). -/
theorem box (w : 𝔰.G₁ → ℝ≥0∞) (hw : Measurable w) (hw_inv : besselS.FixesLeft w) :
    ∫⁻ x in Set.Icc 0 C.ε, ∫⁻ ω in C.𝔅, w (C.Lf x ω) ∂𝔰.fixerMeasure C.c ≤
      C.𝔳 * ∫⁻ g, w g ∂besselQuotMeasure := by
  have h := hBox_rotLift C.a_pos C.κm_unitary C.Z_mem C.h_all C.h_last (one_mem _) (one_mem _)
    C.U₀ C.U₀_unitary C.α C.β C.J_ne_top C.J_ge C.𝔅 w hw hw_inv
  simpa only [𝔳, mul_assoc] using h

end RotCell

/-! ### The class lift -/

/-! ### The fixer-orbit property of a tube (interface request) -/

section Orbit

variable {𝔰 : Shape}

/-- **(a)** `|W|` is constant on fixer orbits: `‖W(f y)‖ = ‖W(y)‖` for `f` in the fixer. -/
theorem enorm_besselFn_fixer_mul {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) {s : 𝔰.G₁}
    (hs : s ∈ besselFixer) (y : 𝔰.G₁) :
    ‖X.besselFn .full (s * y)‖ₑ = ‖X.besselFn .full y‖ₑ :=
  (X.isCutPair.isBesselFunction .full).enorm_besselS_mul (mem_besselS_of_mem_besselFixer hs) y

/-- The fixer constant `C_c = openCellConst · c^{k−1}` of `fixerMeasure c = C_c · fixerHaar`. -/
def fixerConst (𝔰 : Shape) (c : ℝ) : ℝ≥0∞ := ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1))

/-- The pull-back of a fixer set: `μ_c(k⁻¹(B)) = C_c · fixerHaar(B)`. -/
theorem fixerMeasure_preimage_fixerShift {B : Set 𝔰.G₁} (hB : MeasurableSet B) (c : ℝ) :
    𝔰.fixerMeasure c (𝔰.fixerShift ⁻¹' B) = fixerConst 𝔰 c * fixerHaar 𝔰 B := by
  have h := lintegral_fixerMeasure_fixerShift (𝔰 := 𝔰) (measurable_one.indicator hB) c
  rw [show (fun ω ↦ B.indicator 1 (𝔰.fixerShift ω)) = (𝔰.fixerShift ⁻¹' B).indicator
      (1 : 𝔰.FixerFactors → ℝ≥0∞) from funext fun ω ↦ (Set.indicator_comp_right _).symm,
    lintegral_indicator_one (𝔰.measurable_fixerShift hB), lintegral_indicator_one hB] at h
  exact h

/-- **(b)** for a tube `A = B·K` with `B` in the fixer: every fixer-orbit section of `A` has
`fixerHaar` volume at least `fixerHaar(B)` (right invariance, `lintegral_fixerHaar_mul_right`). -/
theorem fixerHaar_le_orbitSection {B K : Set 𝔰.G₁} (hB : MeasurableSet B)
    (hBf : ∀ b ∈ B, b ∈ besselFixer) {y : 𝔰.G₁} (hy : y ∈ Set.image2 (· * ·) B K) :
    fixerHaar 𝔰 B ≤ fixerHaar 𝔰 {s | s * y ∈ Set.image2 (· * ·) B K} := by
  obtain ⟨b₀, hb₀, k₀, hk₀, rfl⟩ := hy
  have hpre : MeasurableSet ((· * b₀) ⁻¹' B : Set 𝔰.G₁) := (measurable_mul_const b₀) hB
  have h := lintegral_fixerHaar_mul_right (𝔰 := 𝔰) (measurable_one.indicator hB) (hBf b₀ hb₀)
  rw [show (fun s ↦ B.indicator 1 (s * b₀)) = ((· * b₀) ⁻¹' B).indicator
      (1 : 𝔰.G₁ → ℝ≥0∞) from funext fun s ↦ (Set.indicator_comp_right (· * b₀)).symm,
    lintegral_indicator_one hpre, lintegral_indicator_one hB] at h
  rw [← h]
  exact measure_mono fun s hs ↦ ⟨s * b₀, hs, k₀, hk₀, by simp only [mul_assoc]⟩

end Orbit

end New.Strip34.Cover
