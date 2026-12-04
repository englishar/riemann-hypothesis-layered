module

public import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.Huber.Normed
public import Strip.Lib.ClassField.Places.ValuationSubrings
public import Mathlib.LinearAlgebra.Matrix.Module
public import Strip.Lib.General.Algebra.AbsIntegrallyClosed
public import TauCeti.Analysis.Normed.Ring.Ultra
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.Topology.Algebra.UniformMulAction
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
import TauCeti.NumberTheory.Padics.Cardinality
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.WittVector.Cyclotomic
import Strip.Lib.ClassField.Places.DecompositionCompletion
public import Strip.Lib.General.NumberTheory.PadicLimitsValuation
public import Galois.Interface.Lib.General.NumberTheory.CoefficientRings

/-! # `Strip.Lib.General.NumberTheory.PadicLimitsValuation`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.NumberTheory.PadicLimitsValuation`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.NumberTheory.PadicLimitsValuation` for the overview. -/

@[expose] public section

namespace New

section Valuation

open IsDiscreteValuationRing Real ENNReal NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- For `x`, `y` in ℚ̄_ℓ with `‖y‖ ≤ 1` and a real `c ≥ 0`, the inequality v(x) ≤ c + v(y) means
`ℓ ^ (-c) * ‖y‖ ≤ ‖x‖`, where v = `ellVal` is the normalised valuation. -/
lemma ellVal_le_add_iff (hy : ‖y‖ ≤ 1) :
    ellVal x ≤ c + ellVal y ↔ ℓ ^ (-c.toReal) * ‖y‖ ≤ ‖x‖ := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  -- the cases `y = 0` and `x = 0` are immediate
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  obtain rfl | hx_ne := eq_or_ne x 0
  · simpa [ellVal, hy_ne] using (by positivity : 0 < (ℓ : ℝ) ^ (-c.toReal) * ‖y‖)
  -- away from `0`, take logarithms in base `ℓ`
  have hy_log : 0 ≤ -logb ℓ ‖y‖ := neg_nonneg.2 (logb_nonpos hℓ hy_pos.le hy)
  have h_val : ellVal x ≤ c + ellVal y ↔ -logb ℓ ‖x‖ ≤ c.toReal + -logb ℓ ‖y‖ := by
    simp [ellVal, hx_ne, hy_ne, ofReal_le_iff_le_toReal, toReal_add, toReal_ofReal hy_log]
  rw [h_val, ← le_div_iff₀ hy_pos, ← le_logb_iff_rpow_le hℓ (by positivity),
    logb_div (by simpa) hy_pos.ne']
  grind

/-- For `c ≥ 0`, the inequality v(x) ≤ c means `ℓ ^ (-c) ≤ ‖x‖`, where v = `ellVal`. -/
lemma ellVal_le_iff : ellVal x ≤ c ↔ ℓ ^ (-c.toReal) ≤ ‖x‖ := by
  simpa [ellVal] using ellVal_le_add_iff norm_one.le

/-- An upper bound `c` for the normalised valuation of `x` gives the lower bound
`exp (-(c * log ℓ))` for its norm. -/
lemma exp_neg_mul_log_le_norm_of_ellVal_le (h : ellVal x ≤ c) :
    exp (-(c * log ℓ)) ≤ ‖x‖ := by
  calc exp (-(c * log ℓ)) = (ℓ : ℝ) ^ (-(c : ℝ)) := by
        simp [rpow_def_of_pos, NeZero.pos, mul_comm]
    _ ≤ ‖x‖ := ellVal_le_iff.1 h

namespace CoeffRing

/-! ### Coefficient rings: units, lengths, roots of unity and finite quotients -/

variable (O) in
/-- A chosen uniformiser of the discrete valuation ring `O`. -/
protected noncomputable def uniformizer : ↑O := (exists_irreducible O).choose

/-- Normalised length: the additive map sending n to n·v(ϖ) and ∞ to ∞, where ϖ is the chosen
uniformiser `O.uniformizer` and v(ℓ) = 1. -/
noncomputable def normLength : ℕ∞ →+ ℝ≥0∞ :=
  AddMonoidHom.ENatMap
    { toFun n := n * (-logb ℓ ‖O.uniformizer.val‖).toNNReal
      map_zero' := by simp
      map_add' := by simp [add_mul] }

/-- The normalised length of `∞` is `∞`. -/
lemma normLength_top : O.normLength ⊤ = ∞ := rfl

/-- A coefficient ring is an ℓ-adic integer ring; its quotients by nonzero ideals are finite, as
these ideals are open and the ring is compact. -/
noncomputable instance instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars : PadicIntegerRing O ℓ where
  finiteQuotient hI := AddSubgroup.quotient_finite_of_isOpen _ (isOpen_iff.mpr hI)

end CoeffRing

end Valuation

end New
