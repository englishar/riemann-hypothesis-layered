module

public import Strip.New.Strip.Cover.CellQinv
public import Strip.New.Strip.Cover.TubeCapture

set_option autoImplicit false

/-! # HG reduced to a type comparison at one point of the piece

`hG : Φ_E(y)ᴴΦ_E(y) ≤ (1+η)P_{Λj}` is **not** implied by `y ∈ cellRegionSP` (Levi points
`ℓ(α)` are centres, `q` is blind to them, and `Φ_E(ℓ(α))ᴴΦ_E(ℓ(α)) = α⁻ᴴα⁻¹`). What holds:
a comparison `Φ_E(y)ᴴΦ_E(y) ≤ P_Λ` at any one point `Λ` of the piece transfers to the centre
`Λj` by η-fineness, and then closes (H-Φ) through `norm_PhiE_mul_Qinv_le`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

end New.Strip34.Cover
