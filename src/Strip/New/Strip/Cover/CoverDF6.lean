module

public import Strip.New.Strip.Cover.LiftAssemble
public import Strip.New.Strip.Cover.SliceHN
public import Strip.New.Strip.Cover.LetterPiece

set_option autoImplicit false

/-! # Cover (collapse): `det dualGram(tubeSlicePt β z) ≤ T⁶ (ρ+1)^{63ϱ+43}`

The structured bound `det_dualGram_tubeSlicePt_le_struct` collapsed to a single power of `T`
and of `ρ + 1`. The comparison `1/|det Z|² ≤ T` is the field `SliceBase.detZ`.
-/

@[expose] public section

noncomputable section

open Matrix

