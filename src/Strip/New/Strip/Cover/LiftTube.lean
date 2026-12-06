module

public import Strip.New.Strip.Cover.TubeCapture
public import Strip.New.Strip.Cover.LiftShiftK

set_option autoImplicit false

/-! # Merge: the `tube` field at the slice shift

With `t = sliceShift B`, `B_f := {(t x)⁻¹ : x ∈ 𝔅}` and
`K_t := {y : k₀y ∈ levelTubeσ univ 1 Q_{k,i} (skewOf σ) R_cap}`, `tube_cellRegionSP` gives the
`tube` field of the lift for the region `cellRegionSP c i` (`tube_sliceShift`). -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ}

end New.Strip34.Cover
