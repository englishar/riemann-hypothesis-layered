module

public import Strip.New.Strip.Cover.SidesT2
public import Strip.New.Strip.Cover.LetterPattern

set_option autoImplicit false

/-! # Lift item 1, RotCellPre half: `RotCellPre.ofPiece`

The rotated cell of one class piece, from the piece's base data (`a`, `κm`, `U₀`, `Z₀`, the fixer
base `𝔅`, `IsBoundedInCell Z P′`) at the doubly tight sides `ε = cellSidesT2 P′ W`:

* the ε-cell with `h_all`, `h_tight`, `h_last` (`cellSidesT2` monotonicity, `ofBaseT2`);
* `IsBoundedInCell (perpChart Z y) (2P′)` on `nbhd = boxNbhd ε` (`cell_of_base`);
* `J = stdJT`, `J_ge` (`stdJT_ge`);
* **`ξ = letterXi`**, `ξ_ge` from `norm_parabLetter_le_letterXi` (`entrySum y ≤ 1/8` on `nbhd`);
* `Lf_meas` (`measurable_rotLift_std`); `α = stdα`, `β = stdβ` with `α_eq`/`β_eq` on `nbhd`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {𝔰 : Shape}

/-- **`ξ_ge` at the standard chart with `ξ = letterXi`**, on `boxNbhd (cellSidesT2 P′ W)`. -/
theorem letterXi_ge_cellSidesT2 {P' W : ℝ} (hP : 4 ≤ P') (hn : (𝔰.n : ℝ) ≤ P') (hW : 1 ≤ W)
    (d : 𝔰.FrameCoord) (y : 𝔰.FrameCoord → ℝ) (hy : y ∈ boxNbhd (cellSidesT2 𝔰 P' W))
    (d' c : 𝔰.BesselIndex) :
    ‖parabLetter (stdα y) (stdβ y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
      (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c‖ ≤ letterXi d d' c :=
  norm_parabLetter_le_letterXi d
    (entrySum_le_of_boxNbhd (cellSidesT2_pos (by linarith) (by linarith))
      (h_all_cellSidesT2 hP hn hW) hy) d' c

/-- **The rotated cell of a class piece** (RotCellPre half): `ofBaseT2` at
`ξ = letterXi`, with the piece's base data as hypotheses. -/
def RotCellPre.ofPiece (a : Fin (𝔰.ϱ + 1) → ℝ) (a_pos : ∀ j, 0 < a j)
    (κm : 𝔰.FrameMatrix) (κm_unitary : κm * κmᴴ = 1) (U₀ : GL (Fin 𝔰.ϱ) ℂ)
    (U₀_unitary : ((U₀ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U₀ = 1)
    (Z₀ : 𝔰.FrameMatrix) (Z_eq : diagonal (fun j ↦ (a j : ℂ)) * κm = Z₀ * leviFrame U₀)
    (𝔅 : Set 𝔰.FixerFactors) (measurableSet_𝔅 : MeasurableSet 𝔅)
    (𝔅_ne_zero : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ 0)
    (𝔅_ne_top : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ ⊤)
    (K : ℝ) (𝔅_norm : ∀ ω ∈ 𝔅,
      ‖((ω.2 : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ K)
    (P' W : ℝ) (hZ : IsBoundedInCell (diagonal (fun j ↦ (a j : ℂ)) * κm) P') (hP : 4 ≤ P')
    (hn : (𝔰.n : ℝ) ≤ P') (hk : (𝔰.k : ℝ) + 𝔰.n ≤ P') (hW : 1 ≤ W) : RotCellPre 𝔰 :=
  RotCellPre.ofBaseT2 a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
    𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW letterXi
    (fun d y hy d' c ↦ letterXi_ge_cellSidesT2 hP hn hW d y hy d' c)

section Fields

variable (a : Fin (𝔰.ϱ + 1) → ℝ) (a_pos : ∀ j, 0 < a j) (κm : 𝔰.FrameMatrix)
  (κm_unitary : κm * κmᴴ = 1) (U₀ : GL (Fin 𝔰.ϱ) ℂ)
  (U₀_unitary : ((U₀ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U₀ = 1)
  (Z₀ : 𝔰.FrameMatrix) (Z_eq : diagonal (fun j ↦ (a j : ℂ)) * κm = Z₀ * leviFrame U₀)
  (𝔅 : Set 𝔰.FixerFactors) (measurableSet_𝔅 : MeasurableSet 𝔅)
  (𝔅_ne_zero : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ 0)
  (𝔅_ne_top : 𝔰.fixerMeasure (gramDiscReal (diagonal (fun j ↦ (a j : ℂ)) * κm) / 2) 𝔅 ≠ ⊤)
  (K : ℝ) (𝔅_norm : ∀ ω ∈ 𝔅, ‖((ω.2 : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ K)
  (P' W : ℝ) (hZ : IsBoundedInCell (diagonal (fun j ↦ (a j : ℂ)) * κm) P') (hP : 4 ≤ P')
  (hn : (𝔰.n : ℝ) ≤ P') (hk : (𝔰.k : ℝ) + 𝔰.n ≤ P') (hW : 1 ≤ W)

@[simp] lemma RotCellPre.ofPiece_ε :
    (RotCellPre.ofPiece a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW).ε = cellSidesT2 𝔰 P' W := rfl

@[simp] lemma RotCellPre.ofPiece_ξ :
    (RotCellPre.ofPiece a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW).ξ = letterXi := rfl

@[simp] lemma RotCellPre.ofPiece_a :
    (RotCellPre.ofPiece a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW).a = a := rfl

@[simp] lemma RotCellPre.ofPiece_κm :
    (RotCellPre.ofPiece a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW).κm = κm := rfl

@[simp] lemma RotCellPre.ofPiece_U₀ :
    (RotCellPre.ofPiece a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW).U₀ = U₀ := rfl

@[simp] lemma RotCellPre.ofPiece_𝔅 :
    (RotCellPre.ofPiece a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW).𝔅 = 𝔅 := rfl

@[simp] lemma RotCellPre.ofPiece_P :
    (RotCellPre.ofPiece a a_pos κm κm_unitary U₀ U₀_unitary Z₀ Z_eq 𝔅 measurableSet_𝔅 𝔅_ne_zero
      𝔅_ne_top K 𝔅_norm P' W hZ hP hn hk hW).P = 2 * P' := rfl

end Fields

end New.Strip34.Cover
