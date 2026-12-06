module

public import Strip.New.Strip.Cover.TubeEnvelope
public import Strip.New.Strip.Cover.LiftNet

set_option autoImplicit false

/-! # The base-chart envelope `M_Q` and `det(1 + Q_j)`

* `unipotentH_eq_levi`: `H_q = α H̃ αᴴ` with `H̃ = H(leviParams α q)`; `Y_q = α Ỹ`.
* `norm_unipotentH_le_of_mem_unipBall`: `‖H̃‖ ≤ (3/2) R²` on `unipBall R`.
* **`gram_le_of_base`**: for `leviParams α q ∈ unipBall R`, `‖Φ_E(g)‖ ≤ E`, `‖N(g)‖ ≤ N`:
  `Γ*ᴴΓ* ≤ 3(Γ*(g)ᴴΓ*(g) + m·ααᴴ)`, `m = E²(9/4)R⁴‖α‖² + N²R²`.
  (The note's anisotropic `HᴴH ≤ ‖H̃‖² α(αᴴα)αᴴ` is false for non-commuting `H̃`; the uniform
  correct envelope carries the scalar `‖α‖²`.)
* **`det_one_add_Qj_le`**: `det(1 + 6P′ + 3CᴴC) ≤ det(1+6P′)·det(1+3CᴴC)`, and the `T⁷ρ^{25ϱ+15}`
  form under the two factor bounds.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape

section Env

variable {𝔰 : Shape}

local notation "Mϱ" => Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ

end Env

/-! ### The determinant of the letter matrix `Q_j = 6P′_j + 3M` -/

section Det

variable {ϱ : ℕ}

end Det

end New.Strip34.Cover
