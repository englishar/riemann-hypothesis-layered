module

public import Strip.New.Strip.Cover.LetterOfEigen
public import Strip.New.Strip.Cover.LiftCell2
public import Strip.New.Strip.Cover.SidesT2

set_option autoImplicit false

/-! # Merge item 1, batch 3: `lettersOfCell` — the letters of a cell with `ξ = letterXi`

`xη d = 𝔵_⊥` on the last row and `η_⊤` elsewhere, `XP = 𝔵_⊥ = lastRowEnv`; then `abs_𝔵_le` and
`x_last` hold for `C.env` by definition. Only `xη_small` (`#N·(η_⊤ RA²)² ≤ 1`) and the envelope
inputs of `ofEnv` remain. -/

@[expose] public section

noncomputable section

open Matrix Fintype Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace

variable {𝔰 : Shape}

lemma RotCellPre.lastRowEnv_nonneg' (C : RotCellPre 𝔰) : 0 ≤ C.lastRowEnv := by
  have hP : 0 ≤ C.P := by linarith [C.P_ge]
  show 0 ≤ C.liftH ^ 2 * (C.P ^ 43 * (‖C.Z‖ * (8 / 7)))
  positivity

/-- The non-letter split of the cell envelope. -/
def RotCellPre.xη (C : RotCellPre 𝔰) (d : 𝔰.FrameCoord) : ℝ :=
  if lastRow 𝔰 d then C.lastRowEnv else C.topRowEta

/-- **The letters of a cell** (`ξ = letterXi`, radii at the envelopes). -/
def lettersOfCell (C : RotCellPre 𝔰) (hξ : C.ξ = letterXi) {ρ RA : ℝ} (hρ : 1 ≤ ρ)
    (hRA : 0 ≤ RA) {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef)
    (xη_small : (card 𝔰.ConvolutionDerivIndex : ℝ) * (C.topRowEta * RA ^ 2) ^ 2 ≤ 1) :
    LetterData ρ RA (REnv ρ RA (lamOf hQ)) C.env :=
  have hL := C.lastRowEnv_nonneg'
  have hT := C.topRowEta_nonneg
  LetterData.ofEnv hρ hRA hQ C.xη
    (fun d ↦ by unfold RotCellPre.xη; split_ifs <;> assumption)
    (fun d d' c ↦ by
      unfold RotCellPre.env RotCellPre.xη
      have hx := letterXi_nonneg (𝔰 := 𝔰) d d' c
      split_ifs with hd
      · rw [abs_of_nonneg hL]; linarith
      · rw [hξ, abs_of_nonneg (by linarith)])
    (fun d hd ↦ by unfold RotCellPre.xη; rw [if_neg hd]; exact xη_small)
    C.lastRowEnv
    (fun d hd d' c ↦ by unfold RotCellPre.env; rw [if_pos hd, abs_of_nonneg hL])

/-- **The letters of a doubly-tight cell** (`xη_small` from `xη_small_cellSidesT2`). -/
def lettersOfCellT2 {P : Parameters} {D : Data P} {γ : D.shape.G₁} (hT : 1 ≤ T D γ)
    (C : RotCellPre D.shape) (hξ : C.ξ = letterXi) {P' : ℝ}
    (hε : C.ε = cellSidesT2 D.shape P' (topW D γ)) (hP4 : 4 ≤ P')
    (hK0 : 0 ≤ C.K) (hK : C.K ≤ T D γ ^ 9 * ρ D ^ (4 * n D))
    (hPC : C.P ≤ 4 * (T D γ * ρ D ^ (4 * n D))) (hZ : ‖C.Z‖ ≤ 2 * (T D γ * ρ D ^ (4 * n D)))
    {RA : ℝ} (hRA0 : 0 ≤ RA) (hRA : RA ≤ T D γ ^ 9)
    {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : Q.PosSemidef) :
    LetterData (ρ D) RA (REnv (ρ D) RA (lamOf hQ)) C.env :=
  lettersOfCell C hξ (one_le_ρ D) hRA0 hQ
    (xη_small_cellSidesT2 D hT C hε hP4 hK0 hK hPC hZ hRA0 hRA)

end New.Strip34.Cover
