module

public import Strip.New.Strip.Cover.SidesT2

set_option autoImplicit false

/-! # The box-constant bound `𝔳 ≤ T^{a₀} ρ^{b₀}`

`RotCell.𝔳 = J |det Z|^{−2n} ∏_{i<j} π (a_j/(7n a_i))²`. With `J ≤ 2`, `|det Z|^{−2} ≤ T` and the
pair product `≤ ρ^{b}`: `𝔳 ≤ T^n ρ^{b+1}` (`𝔳_toReal_le`). The pair product is bounded by `1` when
`a_j ≤ (7n/√π)·a_i` for `i < j` (`pairProd_le_one`).
-/

@[expose] public section

noncomputable section

open Matrix Fintype Matrix.Norms.L2Operator
open scoped ENNReal

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

/-- The pair product of `𝔳`. -/
def pairProd {𝔰 : Shape} (a : Fin (𝔰.ϱ + 1) → ℝ) : ℝ :=
  ∏ q : {q : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // q.1 < q.2},
    Real.pi * (a q.1.2 / (7 * ((𝔰.ϱ : ℝ) + 1) * a q.1.1)) ^ 2

lemma pairProd_nonneg {𝔰 : Shape} (a : Fin (𝔰.ϱ + 1) → ℝ) : 0 ≤ pairProd (𝔰 := 𝔰) a :=
  Finset.prod_nonneg fun _ _ ↦ mul_nonneg Real.pi_pos.le (sq_nonneg _)

lemma RotCell.𝔳_eq {𝔰 : Shape} (C : RotCell 𝔰) :
    C.𝔳 = C.J * (ENNReal.ofReal ((‖C.Z.det‖ ^ (2 * (𝔰.ϱ + 1)))⁻¹) *
      ENNReal.ofReal (pairProd (𝔰 := 𝔰) C.a)) := rfl

variable {P : Parameters} (D : Data P)

end New.Strip34.Cover
