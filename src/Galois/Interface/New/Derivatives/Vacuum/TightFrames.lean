module

import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.NumberTheory.Padics.Complex.Basic
public import Strip.New.Derivatives.Field.WeilData
public import Strip.Lib.General.Algebra.IntegralPowerSeries
public import Strip.Lib.Weil.Construction.ThetaDictionary
import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Strip.Lib.CM.ChowlaSelberg
import Strip.Lib.CM.Integrality.TorsionValues
import Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues
import Strip.Lib.Weil.Construction.FourierInversion
public import Strip.New.Derivatives.Vacuum.TightFrames

/-! # `Strip.New.Derivatives.Vacuum.TightFrames`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.Derivatives.Vacuum.TightFrames`, split out of it in the layered
refactor (stage 3). See `Strip.New.Derivatives.Vacuum.TightFrames` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The lattice `𝔞₀` and the powers of `ζ`

The ideal `𝔞₀ conj 𝔞₀` is the inverse different of `E / K`. In comments `α` is the idele of `𝔞₀`,
and `P'(ζ)` is `relDifferentGen`, the value at `ζ` of the derivative of the `q₁`-th cyclotomic
polynomial, which generates the different.
-/

section TightFrameExists

open Finset ComplexConjugate NumberField

namespace New

namespace Parameters

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- For `y` in `𝔞₀` (that is, `α⁻¹ y` is an integral adele) the coefficients
`periodFactor * conj (τ y)` of the linear form `z ↦ periodFactor * y† z` are integral at the
`p`-adic place `ιₚ` of `ℂ`. -/
lemma norm_periodFactor_mul_conj_le_one {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s))
    (τ : P.Φ s) : ‖ιₚ (P.periodFactor s * conj (Φ τ y))‖ ≤ 1 := by
  -- The left side is the absolute value of `α⁻¹ y` at the place of `weightEmbedding ιₚ τ`.
  simpa [finiteImage_id_eq_inv_alpha_mul, norm_iota_periodFactor τ, starRingEnd_apply y] using
    norm_adeleExtension_le_one (weightEmbedding ιₚ τ) hy

end Parameters

end New

end TightFrameExists

end
