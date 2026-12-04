module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Data.Finset.Basic
public import Strip.Lib.DiscreteSeries.Haar.CayleyChart
public import Strip.Lib.DiscreteSeries.FlenstedJensen.Defs

/-! # `Strip.Lib.DiscreteSeries.FlenstedJensen.Defs`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.DiscreteSeries.FlenstedJensen.Defs`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.DiscreteSeries.FlenstedJensen.Defs` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

namespace New

open Matrix Norms.L2Operator

variable {n Φ : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (o w : n → ℤ) (b : Matrix n n ℂ)
  [Fintype Φ] (u : Φ → n → ℤ)

/-- The order o has distinct values and puts every index of sign +1 before every index of sign
−1. -/
def IsPosFirstOrder : Prop := o.Injective ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j

/-- The condition on signs ε, integer vector w and natural number γ that w_i + γ ≤ w_j whenever
ε_i = +1 and ε_j = −1. -/
def HasHolGap (γ : ℕ) : Prop := ∀ i j : n, ε i = 1 → ε j = -1 → w i + γ ≤ w j

/-- For signs ε, weight w and matrix b, the quotient m_{w+c}(b)/m_c(b) of products of
principal minors m = `New.weightMinors`, where c_i = 2∑|w_j| if ε_i = +1 and c_i = 0 otherwise. -/
def holMinors : ℂ :=
  letI c (i : n) := if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  weightMinors (fun i ↦ w i + c i) b / weightMinors c b

/-- For weights u_τ and a tuple h in U(diag ε)^Φ, the product over τ of the quotients of minors
`New.holMinors` of weight u_τ at h_τ. -/
def holMinorsPi (h : Φ → USign ε) : ℂ := ∏ τ : Φ, holMinors ε (u τ) (h τ)

end New

end
