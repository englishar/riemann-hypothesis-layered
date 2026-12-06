module

public import Strip.New.Strip.Cover.Assembly
public import Strip.New.Strip.Cover.ClassSmooth
public import Strip.New.Strip.Cover.SepSmoothClass
public import Strip.New.Strip.Cover.SliceAdapt

set_option autoImplicit false

/-! # The cover theorem on the smoothed classes

The classes are `classWeightsσs34` at the slice shear `sliceShear` (base point from
`exists_sliceBase_fixer_of_slice`, `Z = realFrameGram γ`, radius `ρ' = ρ`). What is left per slice
is the named input `SmoothCoverHypothesis`: a chart `c`, a smoothing input `d`, the
rotated class lifts (`RotCellPre.ofBaseT`, the capture `mem_levelTubeσ_of_cellRegion_one`,
`tubeMass_le_classσ_slice_unitary`) and the separation `ClassSep` (via `smoothClassSep`).
`coverTheoremVol_of_smooth` turns it into `CoverTheoremVol`, and the 3/4 theorems follow.
-/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

end New.Strip34.Cover
