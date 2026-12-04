module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.LinearAlgebra.Matrix.Triangular
public import Strip.Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
import Strip.Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Strip.Lib.General.Analysis.HolomorphicIntegrals
import Strip.Lib.General.Analysis.MeanValueAndTaylor
import Strip.Lib.General.LinearAlgebra.PolarDecomposition
public import Strip.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import all Strip.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension

/-! # `Strip.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for the overview. -/

@[expose] public section

/-!
## Holomorphic functions of weight u: coefficients of highest vectors and circle means

The extension of coefficients and the circle mean both use a local factorisation `y = a * b` near
`1` with `b` triangular, which the inverse function theorem gives (`New.exists_borel_chart`).
-/

namespace New

open Matrix Finset Complex Topology Circle Filter DiscreteSeries MeasureTheory Metric
  ComplexConjugate Norms.L2Operator ContinuousLinearMap U

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] (ε ε' : n → ℤˣ) (o : n → ℤ)

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A function `F` that is holomorphic of weight `u` (with no block condition) transforms by the
character `u` under right translation by `diagTorus ε t = diag t`, for `t` with `|t i| = 1`. -/
theorem IsHolOfWeight.apply_mul_diagTorus {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) (h : Φ → USign ε) (t : n → Circle) :
    F (h * fun _ : Φ ↦ diagTorus ε t) = (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * F h := by
  -- Evaluate the extension `F'` at `h * diagTorus ε t` in two ways: with `b = diagTorus ε t` and
  -- with `b = 1`.
  obtain ⟨F', hF'⟩ := hF
  let z (τ : Φ) : Matrix n n ℂ := h τ * diagTorus ε t
  have h_borel : IsBorelMatrix o (diagTorus ε t : Matrix n n ℂ) :=
    ⟨blockTriangular_diagonal _, by
      change (diagonal fun i : n ↦ (t i : ℂ)).det ≠ 0
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ Circle.coe_ne_zero (t i)⟩
  have as_triangular : F' z = (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * F h := by
    have h_eq := (hF' h (fun _ ↦ diagTorus ε t) (fun _ ↦ h_borel)
      (fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩)).right
    refine h_eq.trans (congrArg (· * F h) (Finset.prod_congr rfl fun τ _ ↦ ?_))
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [show (diagTorus ε t : Matrix n n ℂ) i i = t i from diagonal_apply_eq _ i]
  have as_unitary : F' z = F (h * fun _ ↦ diagTorus ε t) := by
    have h_eq := (hF' (fun τ ↦ h τ * diagTorus ε t) 1 (fun _ ↦ isBorelMatrix_one)
      (fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩)).right
    simpa only [z, Subgroup.coe_mul, Units.val_mul, Pi.mul_def, Pi.one_apply, Matrix.mul_one,
      diagChar_one, prod_const_one, one_mul] using h_eq
  rw [← as_unitary, as_triangular]

end New
