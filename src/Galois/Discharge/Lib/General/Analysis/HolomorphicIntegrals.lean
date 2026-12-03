module

import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.WeaklyHolomorphic
import TauCeti.Analysis.Matrix.HuaIntegral
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import TauCeti.Analysis.MvPolynomial.Jacobian
public import Strip.Lib.Speed
import Strip.Lib.General.Groups.CongruenceSubgroups
import Strip.Lib.General.Measure.HaarNormalisation
import Galois.Discharge.Lib.General.Topology
public import Twist.Lib.General.Analysis.HolomorphicIntegrals

/-! # `Strip.Lib.General.Analysis.HolomorphicIntegrals`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.Analysis.HolomorphicIntegrals`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Analysis.HolomorphicIntegrals` for the overview. -/

@[expose] public section

/-! ## The Schwarz lemma, holomorphic parameter integrals, Mellin integrals -/

section HolomorphicIntegral

open Complex MeasureTheory Metric Module Set

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- A map differentiable at zero agrees with its derivative if it commutes with scaling
by a scalar of norm greater than one. -/
lemma New.eq_fderiv_of_smul {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (P : V → W) (hP : DifferentiableAt 𝕜 P 0) {a : 𝕜} (ha : 1 < ‖a‖)
    (h_scale : ∀ x, P (a • x) = a • P x) (w : V) : P w = fderiv 𝕜 P 0 w := by
  have ha₀ : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha)
  have ha₁ : a ≠ 1 := by
    intro h
    simp [h] at ha
  have h_zero : P 0 = 0 := by
    have h : (a - 1) • P 0 = 0 := by
      rw [sub_smul, one_smul, ← h_scale, smul_zero, sub_self]
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha₁)
  have h_inverse (x : V) : a • P (a⁻¹ • x) = P x := by
    rw [← h_scale, smul_inv_smul₀ ha₀]
  -- The difference quotients along the shrinking vectors `(a ^ n)⁻¹ • w` all equal `P w`.
  have quotient_eq (n : ℕ) : a ^ n • (P (0 + (a ^ n)⁻¹ • w) - P 0) = P w := by
    rw [zero_add, h_zero, sub_zero]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_inv_rev, mul_smul, mul_smul, h_inverse, ih]
  have h_norm : Filter.Tendsto (fun n : ℕ ↦ ‖a ^ n‖) .atTop .atTop := by
    simpa only [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt ha
  exact tendsto_const_nhds_iff.1 ((hP.hasFDerivAt.lim w h_norm).congr quotient_eq)

end HolomorphicIntegral
