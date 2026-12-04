module

import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Topology.Algebra.ProperConstSMul
public import Strip.Lib.Adelic.Reduction.FiniteVolume
public import Strip.Lib.Adelic.Reduction.FirstMinimumShortBases
public import Strip.Lib.Adelic.Hecke.ClassSums
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.WeakApproximation
import Strip.Lib.DiscreteSeries.Haar.GramPolar
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.General.Measure.IdempotentKernel
public import Strip.Lib.Adelic.Reduction.DefiniteClassSums

/-! # `Strip.Lib.Adelic.Reduction.DefiniteClassSums`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.Reduction.DefiniteClassSums`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Reduction.DefiniteClassSums` for the overview. -/

@[expose] public section

/-!
## Unimodularity and the integral over [G] as a class sum

The Haar measures of `New.Gf` (finite points) and `New.G` (all adelic points) are right invariant.
-/

namespace New

open MeasureTheory Measure Set DoubleCoset Subgroup HasFiniteType

section FinitePart

variable {E n : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- The group `Gf E Unit` of `1 × 1` matrices is commutative. -/
instance instIsMulCommutativeGfUnit : IsMulCommutative (Gf E Unit) where
  -- `1 × 1` matrices over a commutative ring commute
  is_comm := ⟨by aesop (add simp [Matrix.mul_apply, mul_comm])⟩

end FinitePart

end New
