module

public import Strip.New.Strip.Cover.CentreTransversal
public import Strip.New.Strip.Tube

set_option autoImplicit false

/-! # The additive envelope on the tube

For `y = u(q)⁻¹ · g` (`g = τ y` the transversal point, `u(q)` the base unipotent):
`Γ*(y) = Γ*(g) + Φ_E(g)·H_q − N(g)·Y_qᴴ` (`dualFrame_unip_inv_mul`), hence
`Γ*(y)ᴴΓ*(y) ≤ 3(Γ*(g)ᴴΓ*(g) + ‖Φ_E(g)‖² H_qᴴH_q + ‖N(g)‖² Y_q Y_qᴴ)` (`gram_le_of_unip`).
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

end New.Strip34.Cover
