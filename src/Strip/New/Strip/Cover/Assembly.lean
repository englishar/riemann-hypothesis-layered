module

public import Strip.New.Strip.Cover.KernelPieces
public import Strip.New.Strip.Cover.Ledger
public import Strip.New.Strip.Cover.SliceCor

set_option autoImplicit false

/-! # The final assembly of the cover theorem

* `ClassWeights.toSepLiftClasses`: the weights, the lifts and the separation of one
  slice are a `SepLiftClasses` (capture from `ClassLift.tube` and `ClassWeights.supp`);
* `reducedCost_le_ledger`: one class costs `≤ SepBound · (LiftBound(B) · 𝔇 · TubeMassBound)^{1/2}`
  (`ClassSep.cost_le`, `ClassLift.const_le`, `ClassLift.tubeMass_le`);
* `classData_of_packages`: with the kernel partition `ψ ≡ 1` and `ledger_fits` the
  sum over pieces and classes fits `pairingBoundSq₃`;
* the empty slice: no classes (`emptyClasses`);
* `coverTheoremVol_of_packages`: `CoverTheoremVol` from the per-slice packages
  (`CoverPackagesHypothesis`), the slice base from `exists_sliceBase_of_slice`;
* the 3/4 theorems with `MhatLeKSq` discharged (`mhat_le_k_sq`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ProbabilityTheory Measure

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.AvgC

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Λ : ℝ}

/-- The mass constant of `flSchurConstants` is `ofReal massConst`. -/
lemma flSchurConstants_𝔇_eq
    (Λhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → C(D.shape.G₁, ℝ) →
      D.shape.EntryIndex → ℝ) (N : ∀ (P : Parameters) (_ : Data P), ℝ → ℝ)
    (ψ : C(D.shape.G₁, ℝ)) (R : ℝ) :
    (flSchurConstants Λhat N).𝔇 P D v ψ R = ENNReal.ofReal (massConst D v) := by
  have hdeg : 0 < (D.filling.besselSystem v).deg := (D.filling.besselSystem v).deg_pos
  simp only [flSchurConstants, massConst]
  rw [ENNReal.ofReal_mul (div_nonneg (by positivity) hdeg.le), ENNReal.ofReal_natCast]

lemma NclassBound_nonneg (hT : 1 ≤ T D γ) : 0 ≤ NclassBound D γ := by
  have hρ : (0 : ℝ) ≤ ρ D := le_trans zero_le_one (one_le_pow₀ D.filling.one_le_b)
  have hN := Nhat_nonneg D
  unfold NclassBound
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ _))
    (pow_nonneg (by positivity) _)

lemma SepBound_nonneg (hT : 1 ≤ T D γ) : 0 ≤ SepBound D γ := by
  have hρ : (0 : ℝ) ≤ ρ D := le_trans zero_le_one (one_le_pow₀ D.filling.one_le_b)
  have hN := Nhat_nonneg D
  unfold SepBound
  exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ _))
    (pow_nonneg (by linarith) _)

lemma Λstar_nonneg : 0 ≤ Λstar P D v γ := by unfold Λstar; positivity

/-- `m̂ ≤ k²` at `strip34` (`mhat_le_k_sq`). -/
theorem mhatLeKSq : MhatLeKSq := fun P D hD ↦ mhat_le_k_sq P D hD

end New.Strip34.Cover
