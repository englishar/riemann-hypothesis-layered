module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.GLn.SchurModule.TensorModel
import Strip.Lib.GLn.SchurModule.SchurMatrix
import Strip.Lib.General.Analysis.HolomorphicIntegrals
import Strip.Lib.General.Groups.CongruenceSubgroups
public import Strip.Lib.GLn.SchurModule.WeylKernel

/-! # `Strip.Lib.GLn.SchurModule.WeylKernel`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.GLn.SchurModule.WeylKernel`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.GLn.SchurModule.WeylKernel` for the overview. -/

@[expose] public section

/-!
## Positivity and a bound for the hook number

* `New.hookNumber_pos`, `New.hookNumber_le`: the hook number is positive, and at most
  `(L ^ L) ^ 3` when the diagrams have at most `L` boxes in total.
-/

section Hook

open MvPolynomial Finset Matrix Finsupp Nat RingHom

namespace New

variable {Φ : Type} [Fintype Φ] {κ : Φ → ℕ → ℕ} {N : Φ → ℕ} {L : ℕ}

/-- The hook number `hookNumber κ N` is nonzero. -/
@[simp]
lemma hookNumber_ne_zero : hookNumber κ N ≠ 0 := hookNumber_pos.ne'

end New

end Hook
