module

import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Strip.New.Reduction.IntegralTargetForms
public import Twist.New.Determinant.AuxiliaryForms.Turns
public import Strip.New.Reduction.PrimeSums
import Twist.New.Determinant.AuxiliaryForms.SpanningForms
import Galois.Interface.New.OneLift.LiftVolumeHeight
import Strip.New.UpperBound.Size.ArchimedeanSize
public import Comparison.New.Reduction.Lattices.TwistForEachPrime
public import Twist.New.Determinant.Twist.LongForms
public import Twist.New.Determinant.Chain.NormOfChain
public import Galois.Interface.New.Determinant.Twist.FitTwists

/-! # `Twist.New.Determinant.Twist.LongForms`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Twist.New.Determinant.Twist.LongForms`, split out of it in the layered
refactor (stage 3). See `Twist.New.Determinant.Twist.LongForms` for the overview. -/

@[expose] public section

namespace New

/-- **Regular twists exist** (`IsRegularFamily`) for all data. This is the only input of the proof
that uses the theory of Galois representations; `New.regularTwistsExist_of_galoisInput` derives it
from `New.GaloisInput`. -/
def RegularTwistsExist : Prop := ∀ (P : Parameters) (D : Data P), ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ

end New

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters} {D : Data P}
  [D.profile.IsFullScale]

/-! ### The inverse ratio -/

variable (D) in
/-- **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each
prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family
`Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / m - k D.directionAmount)`. -/
theorem exists_hasSmallRatios_heightLe_liftDeterminant_div (hreg : RegularTwistsExist) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j ∈ Icc 1 D.m,
      HeightLe (fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
        (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount)) := by
  -- Every regular family serves.
  obtain ⟨θ, hθ⟩ := hreg P D
  refine ⟨θ, hθ.toHasSmallRatios, fun j hj ↦ ?_⟩
  have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
    rw [denominatorBudget, errorUnit]
    field_simp
  rw [← h_budget, ← mul_sub]
  exact heightLe_liftDeterminant_ratio hθ ⟨j, mem_Icc.1 hj⟩

/-- Regular twists give single-lift heights for all data. -/
theorem _root_.New.RegularTwistsExist.liftHeightsExist (hreg : RegularTwistsExist) :
    LiftHeightsExist :=
  fun _ D _ ↦ D.exists_hasSmallRatios_heightLe_liftDeterminant_div hreg

end New.Data
