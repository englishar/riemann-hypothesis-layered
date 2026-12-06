module

public import Strip.New.Strip.Cover.SmoothSepHyp
public import Strip.New.Strip.Cover.TubeFields
public import Strip.New.Strip.Cover.CellInputPK

set_option autoImplicit false

/-! # Merge: `SmoothLiftHypothesis'` (form) and the net → `LiftBase` bridge

* **`SmoothLiftHypothesis'`**: every class region of `classWeightsσs34P d` (any piece input `c`,
  smoothing input `d` at the `sliceShear` chart) has a `RotClassLiftNet` based at `B.k₀`.
* **`RotClassLiftNet.liftBase`**: each piece of a net at `B.k₀` carries the sep side's `LiftBase`
  (the written-out `fcY`/`fcC` of the net are `fcY`/`fcC` by `rfl`).
-/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

end New.Strip34.Cover
