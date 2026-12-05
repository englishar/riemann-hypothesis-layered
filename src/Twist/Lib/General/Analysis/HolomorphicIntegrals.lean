module

import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.WeaklyHolomorphic
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import TauCeti.Analysis.MvPolynomial.Jacobian
public import Comparison.Lib.Speed
import Strip.Lib.General.Groups.CongruenceSubgroups
import Strip.Lib.General.Measure.HaarNormalisation
import Mathlib.NumberTheory.Padics.RingHoms
public import Strip.Lib.General.Analysis.HolomorphicIntegrals

/-! # `Strip.Lib.General.Analysis.HolomorphicIntegrals`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.General.Analysis.HolomorphicIntegrals`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Analysis.HolomorphicIntegrals` for the overview. -/

@[expose] public section

/-!
## Submodules as complex normed spaces

A submodule of a complex normed space is a normed space over ℂ, for the seminormed group structure
that comes from its normed group structure.
-/

noncomputable instance instNormedSpaceComplexSubtypeMemSubmodule_lib {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Submodule ℂ E) :
    @NormedSpace ℂ V _ NormedAddCommGroup.toSeminormedAddCommGroup := V.normedSpace
