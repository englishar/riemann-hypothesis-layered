module

public import Strip.Lib.General.Algebra.AbsIntegrallyClosed
public import Galois.Interface.Lib.General.Algebra.AdicCompletion
public import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.RootsOfUnity.Ultrametric
public import Strip.Lib.ClassField.Places.GaloisDefs
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.Topology.Algebra.UniformMulAction
public import TauCeti.Topology.MetricSpace.IsometricSMul
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Algebra.Nonarchimedean.Completion
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
public import Strip.Lib.ClassField.Local.PadicClosure
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs
public import Comparison.Lib.General.Algebra.AdicCompletion

/-! # `Galois.Proof.Lib.PadicHodge.PeriodRings.AxTheorem`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.PadicHodge.PeriodRings.AxTheorem`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.PadicHodge.PeriodRings.AxTheorem` for the overview. -/

@[expose] public section

noncomputable section

section CpIntegers

open Ideal WittVector Metric Perfection PadicComplex RingHom Valuation Valued ValuationRing

namespace New

/-! ### The Galois group of `ℚ_p` and its action on `ℂ_p` -/

/-- The ring of integers `valRingCp p` of `ℂ_p` (its elements of norm at most `1`) as a type, for
the prime `p` fixed by the class `ThePrime p`. -/
abbrev OC {p : ℕ} [ThePrime p] : Type := ↥(valRingCp p)

variable {p : ℕ} [Fact p.Prime] (g : Gp p)

open UniformSpace.Completion Variety IsLocalization

/-! The isometric, jointly continuous action of `Gp p` on `ℚ̄_p` and `ℂ_p` by ring automorphisms is
Tau Ceti's (`TauCeti.NumberTheory.Padics.Complex.GaloisAction`). -/

instance instUniformContinuousConstSMulPadicIntPadicAlgCl_lib : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
  ⟨fun a ↦ uniformContinuous_const_smul a.val⟩

variable {p : ℕ} [ThePrime p] (g : Gp p) (x : OC)

instance instMulSemiringActionGpOC : MulSemiringAction (Gp p) OC := (IsInvariantSubring.mk (by simp)).toMulSemiringAction

@[simp]
lemma OC.coe_smul : (g • x).val = g • x := rfl

/-- The p-adic cyclotomic character of the absolute Galois group of Q_p, obtained from its
action on the algebraic closure of Q_p. -/
abbrev cyclotomicGp : Gp p →* ℤ_[p]ˣ := cyclotomicChar (Γ := Gp p) (PadicAlgCl p) p

/-- `p` is not a unit in `O_C`, as `‖p‖ < 1`. -/
instance instFactNotIsUnitOCCast : Fact ¬IsUnit (p : OC) :=
  ⟨by simpa [isUnit_iff_dvd_one, valRingCp.dvd_iff_norm_le] using PadicComplex.norm_p_lt_one p⟩

end New

end CpIntegers

end
