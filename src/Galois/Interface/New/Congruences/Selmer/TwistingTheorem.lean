module

import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.Rat.Cast.OfScientific
public import Galois.Interface.New.Congruences.FirstOrder.EvenClasses
public import Mathlib.Algebra.Group.Action.Sum
public import Strip.Lib.ClassField.LocalDuality.KummerFiniteness
public import Galois.Interface.New.Congruences.GaloisRepresentations.SelmerHypotheses
public import Galois.Interface.New.Determinant.Twist.FitTwists
import Strip.Lib.ClassField.Global.NormTheorems
import TauCeti.NumberTheory.Padics.RingHoms
import Galois.Interface.New.Congruences.GaloisRepresentations.AttachedRepresentations
import Galois.Interface.New.Congruences.Selmer.ClassSums
public import Galois.Interface.New.Derivatives.Field.ChosenPlaces

/-! # `Galois.Proof.New.Congruences.Selmer.TwistingTheorem`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.Selmer.TwistingTheorem`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.Selmer.TwistingTheorem` for the overview. -/

@[expose] public section

namespace New.Selmer

open Filter Real

open scoped NNReal ENNReal

section Lemmas

open Matrix Module Finsupp Finset CoeffRing Subalgebra RingHom

variable {ℓ : ℕ} [ThePrime ℓ]

/-- If the image of a complex number `x` under `ιℓ : ℂ ≃ ℚ̄_ℓ` has `ℓ`-adic valuation at most `c`,
then the image of `x⁻¹` has norm at most `ℓ ^ c`. -/
lemma norm_inv_le_exp_of_ellVal_le {ι : PadicIso ℓ} {x : ℂ} {c : ℝ≥0}
    (h_val : ellVal (ιℓ x : PadicAlgCl ℓ) ≤ c) :
    ‖(ιℓ x⁻¹ : PadicAlgCl ℓ)‖ ≤ exp (c * log ℓ) := by
  have h_norm := exp_neg_mul_log_le_norm_of_ellVal_le h_val
  rw [exp_neg] at h_norm
  rw [map_inv₀, norm_inv]
  exact inv_le_of_inv_le₀ (exp_pos _) h_norm

end Lemmas

end New.Selmer
