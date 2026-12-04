module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Rat.Cast.OfScientific
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
public import Twist.Lib.GLn.SchurModule.WeylKernel
public import Strip.New.OneLift.HeckeValues.CharacterLift
public import Twist.New.OneLift.ComparisonOperator.ExchangeData
public import Twist.Lib.General.LinearAlgebra.MatrixPolynomials
public import Strip.New.Determinant.Exchange.MatchingPartners
public import Twist.Lib.Adelic.Hecke.ClassSums
public import Twist.Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Twist.Lib.Weil.Unramified.SplitHecke
public import Twist.Lib.General.LinearAlgebra.Eigenvalues
public import Twist.Lib.Adelic.Hecke.Basic
public import Twist.New.UpperBound.Kernels.ThetaLiftGauge
public import Twist.New.UpperBound.Kernels.JetConjugatesAndBounds
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.General.LinearAlgebra.MatrixNormBounds
import Twist.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Twist.Lib.Weil.Lift
import Twist.New.Determinant.Twist.FitTwists
import Strip.New.UpperBound.Size.Estimates
public import Twist.New.UpperBound.Objects.LiftChains

/-! # `Galois.Interface.New.OneLift.ComparisonOperator.FirstFactors`: `Twist` part

The `Twist`-layer declarations of `Galois.Interface.New.OneLift.ComparisonOperator.FirstFactors`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.New.OneLift.ComparisonOperator.FirstFactors` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Integrality and size of the first factors

Each value of Υ is a double class sum of products of three theta kernels of definite pairs, to which
`New.Rows.exists_ne_zero_isModKernelScale` applies; the third is evaluated on the polynomial
coordinates `New.Data.stackedDetProdCoords`, whose degree and denominator come from
`New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`.

`New.weylGauge κ e h y ≤ 1` says that `y` is `p`-integral for the lattice at `h`, read through the
embedding `ιₚ : ℂ → ℂ_[p]` given by the instance `[PadicPlace p]`.
-/

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar} (j : D.LiftIndex)

/-- With `M = D.M`, the integer `ϑ.normQ * M ^ c` lies in the ideal of the modulus
`D.twistModulus ϑ c`: the `c`-th power of the product of the chosen places (the places
`D.chosenPlace` of the data) times the product of the places in `ϑ.Q`. -/
lemma normQ_mul_M_pow_mem_modulus {c : ℕ} :
    ↑(ϑ.normQ * D.M ^ c) ∈ (D.twistModulus ϑ c).ideal := by
  -- `D.M` lies in the product `(D.piM)` of the chosen places, and each norm `w.q` in `w`.
  have hM_mem : ↑D.M ∈ ∏ i, (D.chosenPlace i).asIdeal := by
    rw [← span_piM D, mem_span_singleton]
    exact Dvd.intro _ D.piM_mul_star
  rw [TameChar.normQ, ← ϑ.Q.prod_coe_sort FinPlace.q, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  exact mul_mem_mul_rev (pow_mem_pow hM_mem c) (prod_mem_prod fun w _ ↦ absNorm_mem w.val.asIdeal)

end New.Data

end
