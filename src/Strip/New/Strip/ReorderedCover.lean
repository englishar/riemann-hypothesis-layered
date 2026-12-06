module

public import Strip.New.Strip.Letters

set_option autoImplicit false

/-!
# Cell covers with the reordered lift (stage 1 of the 3/4 port)

`New.BesselSystem.ReorderedCellLiftCover`: a cell cover whose lift on every cell is the reordered
lift `Σ(x, ω) = γ_{Y⊥(x)} n(β x) k_ω ℓ(α x)` on the chart
`Y(x) = Z(1 + E x)`, `Z = diag(a) κ`. The fields (H-der), (H-box) and `Lf 0 ω = γ_Z k_ω` of
`New.BesselSystem.CellLiftCoverGen` are theorems here (`der_reorderedLift`, `hBox_reorderedLift`,
`reorderedLift_zero`); what remains per cell is the chart data ((C1)–(C4) sides, cell bound of
`Y⊥` on a neighbourhood, Levi Jacobian `J`), the letter envelope `𝔵 ≥ reorderedDerivBound`,
measurability of the lift, the weight domain with its radii, and capture.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Fintype Set Function

