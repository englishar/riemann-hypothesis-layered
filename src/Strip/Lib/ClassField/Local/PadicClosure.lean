module

public import Strip.Lib.ClassField.Places.GaloisDefs
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.Topology.MetricSpace.IsometricSMul

/-! # `Galois.Discharge.Lib.PadicHodge.PeriodRings.AxTheorem`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.PadicHodge.PeriodRings.AxTheorem`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.PadicHodge.PeriodRings.AxTheorem` for the overview. -/

@[expose] public section

noncomputable section

section CpIntegers

namespace New

/-! ### The Galois group of `ℚ_p` and its action on `ℂ_p` -/

/-- The absolute Galois group G_p = Gal(Q̄_p over Q_p). -/
abbrev Gp (p : ℕ) [Fact p.Prime] : Type := Gal(PadicAlgCl p/ℚ_[p])

/-- The valuation ring of ℚ̄_p. -/
abbrev intQpBar (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (PadicAlgCl.valued p).v.valuationSubring

variable {p : ℕ} [Fact p.Prime] (g : Gp p)

open Valued

/-- The valuation of the valuation ring `intQpBar p` of `ℚ̄_p` orders elements as the norm does. -/
lemma Selmer.valuation_intQpBar_le_iff (x y : PadicAlgCl p) :
    intQpBar p x ≤ intQpBar p y ↔ ‖x‖ ≤ ‖y‖ :=
  v.isEquiv_valuation_valuationSubring.symm x y

@[simp]
lemma Selmer.valuation_intQpBar_lt_one_iff {z : PadicAlgCl p} : intQpBar p z < 1 ↔ ‖z‖ < 1 := by
  simpa using (valuation_intQpBar_le_iff 1 z).not

/-! The isometric, jointly continuous action of `Gp p` on `ℚ̄_p` and `ℂ_p` by ring automorphisms is
Tau Ceti's (`TauCeti.NumberTheory.Padics.Complex.GaloisAction`). -/

/-- The absolute Galois group of `ℚ_p` stabilises the valuation ring of `ℚ̄_p`. -/
lemma mem_decompGroup_intQpBar (g : Gp p) : g ∈ decompGroup (Gp p) (intQpBar p) :=
  mem_decompGroup_iff.mpr fun x ↦ by simp [← nndist_zero_right, ← nndist_smul g x]

end New

end CpIntegers

end
