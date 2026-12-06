module

public import Strip.New.Strip.Cover.LiftSmoothClass
public import Strip.New.Strip.Cover.SidesT2
public import Strip.New.Strip.Cover.AssemblySmooth
public import Strip.New.Strip.Cover.CellFields3
public import Strip.New.Strip.Cover.TubeSlice

set_option autoImplicit false

/-! # `RotClassLift.ofCellPreT2`, the class lift on the doubly tight sides -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.ShearHaar

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

end New.Strip34.Cover
