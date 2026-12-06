module

public import Strip.New.Strip.Cover.LiftSmoothT2
public import Strip.New.Strip.Cover.LetterPiece

set_option autoImplicit false

/-! # `RotClassLift.ofCellPreT2P` — the class lift with the letter matrix from a Loewner
piece (`Q = 2P′ − 1`) instead of the class type `(typeP C)⁻¹`. -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.ShearHaar

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

end New.Strip34.Cover
