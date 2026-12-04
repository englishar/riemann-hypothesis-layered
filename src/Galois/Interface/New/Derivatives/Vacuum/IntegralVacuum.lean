module

import Mathlib.Tactic.PNatToNat
public import Strip.New.Derivatives.Vacuum.TightFrames
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.CM.FiniteLattices
import Strip.Lib.Weil.Construction.CanonicalTheta
import Strip.Lib.Weil.Construction.FourierInversion
public import Strip.New.Derivatives.Vacuum.IntegralVacuum

/-! # `Strip.New.Derivatives.Vacuum.IntegralVacuum`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.Derivatives.Vacuum.IntegralVacuum`, split out of it in the layered
refactor (stage 3). See `Strip.New.Derivatives.Vacuum.IntegralVacuum` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Parameters

/-!
## Integrality, bounds and nonvanishing of the values of θ°

The point `New.finVec x` has finite part a fixed multiple of `x` and archimedean part zero.

`Gal(ℂ/K)` is the group of automorphisms of `ℂ` over `K = ℚ(√-d)`.
-/

section IntegralVacuum

open Fintype Space

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {V : Space (P.E s) n ε} [V.IsStd]

/-- All conjugates `σ (intVacuum V (finVec x))` under automorphisms `σ` of `ℂ` of the values at
`finVec x` of the integral vacuum of the standard space `V` of rank `card n` have modulus at most
`exp (C q₁²) ^ card n`. Here `q₁ = P.q₁ s` and `C = vacuumBoundConst` is the constant of the case of
rank one. -/
lemma norm_ringEquiv_intVacuum_le {x : n → 𝔸f (P.E s)} (σ : ℂ ≃+* ℂ) :
    ‖σ (intVacuum V (finVec x))‖ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card n := by
  obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
  exact (hσ' _).trans_le (norm_gal_intVacuum_le σ')

/-- For a standard space `V`, there is a finite adelic vector `x` such that the integral vacuum
`intVacuum V` is nonzero at the point `finVec x`. -/
lemma exists_intVacuum_ne_zero : ∃ x : n → 𝔸f (P.E s), intVacuum V (finVec x) ≠ 0 := by
  -- Otherwise the vacuum vanishes at all points `finVec x`, and `norm_dataInner_self_le` with
  -- `M = 0` contradicts its norm being `1`.
  by_contra! h_zero
  have h_le : ‖V.dataInner V.vacElem V.vacElem‖ ≤ 0 ^ 2 :=
    norm_dataInner_self_le fun x ↦ by simpa [intVacuum] using h_zero x
  norm_num [V.dataInner_vacElem_vacElem] at h_le

end IntegralVacuum

end New.Parameters

end
