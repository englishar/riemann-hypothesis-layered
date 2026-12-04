module

import Mathlib.Data.Rat.Cast.OfScientific
public import Galois.Interface.New.OneLift.HeckeValues.CharacterLiftNorm
import Galois.Interface.New.Determinant.Twist.FitTwists
import Galois.Interface.New.OneLift.ComparisonOperator.FirstFactors
import Strip.New.UpperBound.Divisibility.ChainValuation
public import Twist.New.UpperBound.Kernels.ThetaLiftGauge
public import Galois.Interface.New.UpperBound.Objects.LiftChains
public import Galois.Interface.New.OneLift.HeckeValues.AlgebraicPartIntegrality

/-! # `Galois.Interface.New.OneLift.HeckeValues.AlgebraicPartIntegrality`: `Galois.Proof` part

The `Galois.Proof`-layer declarations of `Galois.Interface.New.OneLift.HeckeValues.AlgebraicPartIntegrality`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.OneLift.HeckeValues.AlgebraicPartIntegrality` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {P : Parameters} {D : Data P} {p : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- If `F` is an integral measure at the modulus `Q` of the tame character `ϑ`, that is, given on
the characters of modulus `Q` by an element of the group ring of `U(1)(𝔸)` that is integral away
from `Q`, then so is `ϑ' ↦ ‖F ϑ'‖ ^ 2`. Its element is the product of that of `F` and the image of
it under the conjugate-linear map with `[u] ↦ [u⁻¹]`. -/
lemma TameChar.IsIntegralMeasure.norm_sq {F : D.TameChar → ℂ} (hF : ϑ.IsIntegralMeasure F) :
    ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦ (‖F ϑ'‖ : ℂ) ^ 2 := by
  obtain ⟨α, _, u, c, h_int, eq_sum⟩ := hF
  -- `‖F ϑ'‖² = F ϑ' * conj (F ϑ')` is a double sum, and `conj (ϑ'.toAutChar u) = ϑ'.toAutChar u⁻¹`
  -- the conjugate of `c y` is integral at `j` since `c y` is integral at `j ∘ conj`
  refine ⟨α × α, inferInstance, fun (x, y) ↦ u x * (u y)⁻¹, fun (x, y) ↦ c x * star (c y),
    fun (x, y) ↦ mul_mem (h_int x) fun l _ hl j ↦ h_int y l hl (j.comp (starRingEnd ℂ)),
    fun ϑ' hQ ↦ ?_⟩
  calc (‖F ϑ'‖ : ℂ) ^ 2 = F ϑ' * starRingEnd ℂ (F ϑ') := (mul_conj' _).symm
    _ = ∑ x : α, ∑ y : α, c x * ϑ'.toAutChar.val (u x) *
          starRingEnd ℂ (c y * ϑ'.toAutChar.val (u y)) := by
      rw [eq_sum ϑ' hQ, map_sum, univ.sum_mul_sum]
    _ = _ := by
      simp only [sum_prod_type, map_mul, map_inv, Circle.coe_mul, coe_inv_eq_conj, RCLike.star_def]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_mul_mul_comm ..

end New.Data

end
