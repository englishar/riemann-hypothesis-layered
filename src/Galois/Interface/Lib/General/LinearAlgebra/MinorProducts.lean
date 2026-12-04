module

import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.OstrowskiTaussky
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
public import Strip.Lib.DiscreteSeries.FlenstedJensen.Defs
import Strip.Lib.General.Analysis.HolomorphicIntegrals
public import Strip.Lib.General.LinearAlgebra.MinorProducts

/-! # `Strip.Lib.General.LinearAlgebra.MinorProducts`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.LinearAlgebra.MinorProducts`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.LinearAlgebra.MinorProducts` for the overview. -/

@[expose] public section

namespace New

open Matrix Finset Complex ComplexConjugate Norms.L2Operator DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n]
  {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p : n → Prop} {c : ℤ} {d : n → ℂ} [DecidablePred p]

/-! ### The functions `New.weightMinors w` -/

/-- For invertible `x` and `c ≥ 0`, the weight that is `c` on `p` and `0` elsewhere gives the
`c`-th power of the principal minor on `p`. -/
theorem DiscreteSeries.weightMinors_ite_eq_zpow (hx : x.det ≠ 0) (hc : 0 ≤ c) :
    weightMinors (fun i : n ↦ if p i then c else 0) x = principalMinor x p ^ c := by
  simpa [weightMinors_const hx] using weightMinors_add_ite (w := fun _ ↦ 0) hx hc (by simp)

end New
