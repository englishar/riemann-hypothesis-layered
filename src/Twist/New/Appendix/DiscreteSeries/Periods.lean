module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
public import Strip.New.Appendix.DiscreteSeries.Localization
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.New.Appendix.DiscreteSeries.GaussianShape
public import Twist.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Strip.New.Appendix.DiscreteSeries.Periods

/-! # `Strip.New.Appendix.DiscreteSeries.Periods`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Appendix.DiscreteSeries.Periods`, split out of it in the layered
refactor (stage 3). See `Strip.New.Appendix.DiscreteSeries.Periods` for the overview. -/

@[expose] public section

section LaplaceMethod

open Matrix Fintype Complex Real MeasureTheory ComplexConjugate New.HCParam

namespace New.DiscreteSeries

/-- The embedding `a ↦ diag(a, 1)` of unitary groups is proper. -/
@[fun_prop]
theorem isProperMap_inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {ε : n → ℤˣ} {η : m → ℤˣ} : IsProperMap (U.inl ε η) :=
  isProperMap_sum (j := MonoidHom.inl (USign ε) (USign η)) isProperMap_id continuous_const

end New.DiscreteSeries

end LaplaceMethod
