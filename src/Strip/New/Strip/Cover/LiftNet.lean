module

public import Strip.New.Strip.Cover.LiftPiece
public import Strip.New.Strip.Cover.Classes

set_option autoImplicit false

/-! # `RotClassLiftNet` — a class lift per y-side Loewner piece

The tube of a class is split into the pieces `W j = {½P′_j ≤ dualGram y ≤ 2P′_j, first j}` of the
Loewner net (`card ≤ ρ^{ϱ²+2ϱ} X^{2ϱ}`, `X = T³ρ^{19ϱ+25}`); on each piece the class has its own
lift (letter matrix `2P′_j − 1`, `ofCellPreT2P`). -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {P : Parameters}

/-- **The k₀-twisted base**: fixer coordinates `x = (h, v)` with
`k₀·(v·h) ∈ u(S)·U(κ)`. -/
def twistBase {𝔰 : Shape} (k₀ : 𝔰.G₁) (S : Set 𝔰.UnipotentParams) : Set 𝔰.FixerFactors :=
  {x | ∃ q ∈ S, ∃ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
    k₀ * ((x.2 : 𝔰.G₁) * embedH x.1) = unipotentOf q * embedH h}

end New.Strip34.Cover
