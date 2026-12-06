module

public import Strip.New.Strip.Cover.LiftNetAssemble

set_option autoImplicit false

/-! # The corrected envelope at the slice point

Sandwich form, no commutation: `(K αᴴ)ᴴ(K αᴴ) ≤ ‖K‖² ααᴴ` (`gram_sandwich_le`), applied with
`K = (Φ_E α) H̃` (`gram_Phi_term_le`) and `K = −N Ỹᴴ` (`gram_N_term_le`).
**`gram_le_of_slicePt`**: with `‖N(σ)‖ ≤ c_N`, `‖Φ_E(σ) α‖ ≤ c_Φ` (the (H-N), (H-Φ) inputs),
`Γ*ᴴΓ* ≤ 3(Γ*(σ)ᴴΓ*(σ) + cEnv·ααᴴ)`, `cEnv = c_N²R² + c_Φ²(9/4)R⁴`.
**`det_one_add_Qj_le_T4`**: `det(1 + 6P′ + c·ααᴴ) ≤ T⁴ρ^{42ϱ+30}` from the three factor bounds.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape

variable {𝔰 : Shape}

local notation "Mϱ" => Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ

end New.Strip34.Cover
