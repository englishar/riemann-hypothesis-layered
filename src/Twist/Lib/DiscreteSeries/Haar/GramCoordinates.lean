module

public import TauCeti.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.General.LinearAlgebra.HermitianMatrices
import Strip.Lib.DiscreteSeries.Haar.CayleyChart
public import Strip.Lib.DiscreteSeries.Haar.GramCoordinates

/-! # `Strip.Lib.DiscreteSeries.Haar.GramCoordinates`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Haar.GramCoordinates`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.Lib.DiscreteSeries.Haar.GramCoordinates` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Matrix MeasureTheory Measure Complex Fintype ENNReal Norms.L2Operator Filter Topology

variable {ι n n₁ n₂ : Type}

/-! ### Columns and transposes -/

/-- Evaluation of `toCorner` on a vector and real scalar pair. -/
theorem toCorner_apply {κ : Type} (v : κ → ℂ) (r : ℝ) :
    toCorner κ (v, r) = (toCol κ ℂ v, toCol Unit ℝ fun _ : Unit ↦ r) := rfl

end New

end
