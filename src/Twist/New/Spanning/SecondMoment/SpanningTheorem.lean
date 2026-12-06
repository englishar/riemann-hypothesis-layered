module

import Mathlib.Data.Rat.Cast.OfScientific
public import Strip.New.Spanning.Unfolding.Moments
public import Strip.New.Spanning.Unfolding.SeriesPeriod
import Strip.Lib.DiscreteSeries.Character.FormalDegree
import Twist.New.Determinant.AuxiliaryForms.RegularParameters
import Strip.New.Spanning.MainTerm.BadTypes
import Twist.New.Spanning.Multiplicities.EqualMultiplicities
public import Strip.New.Spanning.SecondMoment.SpanningTheorem
public import Twist.New.UpperBound.Objects.Rows
public import Twist.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
public import Twist.New.Spanning.SecondMoment.FewTranslates
public import Twist.New.Spanning.Unfolding.Moments
public import Twist.New.Spanning.Bessel.FillingData

/-! # `Strip.New.Spanning.SecondMoment.SpanningTheorem`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.SecondMoment.SpanningTheorem`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.SecondMoment.SpanningTheorem` for the overview. -/

@[expose] public section

namespace New.Data

variable {P : Parameters} (D : Data P)
  [D.profile.IsFullScale]

/-! ## The dimension of the target -/

section TargetDimension

/-- The forms of principal level on the definite space `D.spaceW D.m`, where the level is free, have
dimension `#Ḡ · deg · mass_r`, where `Ḡ = D.chosenGL`, `deg = D.filling.besselDegree` and
`mass_r = mass D.E D.r`. -/
lemma finrank_principalForms_spaceW :
    (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ) =
      Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
  -- These are algebraic forms of a free level, so their dimension is the class number times the
  -- dimension of the weight `(κ, e)`, which is the product of the compact formal degrees.
  obtain ⟨κ, e, h_wt⟩ := Exchange.exists_isHCParam_of_hasGap D.hasGap_signsY_paramW
  -- both degrees are given by Weyl's dimension formula
  have h_deg : ∏ v, (toHCParam 1 (D.paramW v)).formalDegree = D.filling.besselDegree := by
    simp [Filling.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq,
      Orbital.harish_chandra_degree_and_orbital, h_wt.hasGap]
  have h_free (g : Gf D.E D.RowIndex) :
      classAut (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl D.nat_le_of_hasLogBound g
  -- the level has index `Nat.card D.chosenGL` in the maximal one, whose class sum is the mass
  have h_classes :
      classSum (stdSpace D.E D.RowIndex).embFin.range D.chosenLevel 1 =
        (Nat.card D.chosenGL * mass D.E D.r : ℝ) := by
    rw [classSum_one_of_le levelOf_le_stdLevel, relIndex_levelOf, classSum_stdRatPoints_eq_mass,
      Subgroup.index_bot, card_rowIndex]
  calc (Module.finrank ℂ (D.principalForms (D.spaceW D.m)) : ℝ)
      = Module.finrank ℂ (levelSpace (algFormRep (n := D.RowIndex) κ e) D.chosenLevel) :=
        mod_cast (Space.algFormEquiv _ h_wt _).finrank_eq.symm
    _ = _ := by
      rw [finrank_levelSpace_smoothFormRep h_free, Nat.cast_mul, card_classes_eq_classSum h_free,
        h_classes, Module.finrank_pi, ← h_wt.prod_formalDegree, h_deg, mul_right_comm]

/-- **Dimension of the target.** For admissible data `D`, the dimension `D.targetDim` of the space
of good forms on `Y₀` is at most `#Ḡ · deg · mass_r`. -/
theorem targetDim_le_card_mul_besselDegree_mul_mass :
    D.targetDim ≤ Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r := by
  -- The target has the dimension of the good forms on `D.spaceW D.m`, which are among the forms
  -- of principal level there.
  calc (D.targetDim : ℝ)
      = Module.finrank ℂ (D.goodForms (D.spaceW D.m)) :=
        mod_cast D.targetDim_eq_finrank_goodForms_spaceW ⟨D.m, D.nat_le_of_hasLogBound, le_rfl⟩
    _ ≤ Module.finrank ℂ (D.principalForms (D.spaceW D.m)) := mod_cast Submodule.finrank_le _
    _ = Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r :=
      D.finrank_principalForms_spaceW

end TargetDimension

/-! ## One translate of the Poincaré map -/

section Spreading

open Module Submodule Filling Fintype

/-- **Second moment.** For the scaled Poincaré map `P = D.scaledPoincare`, the sum over `s` in
`Ḡ = D.chosenGL` of the squared Hilbert–Schmidt norm `hilbertSchmidtNorm` of `P* s P` is at most
`1 + 9 b⁻⁴` times `D.filling.mainSecondMoment = D_X² / (deg · mass_r)`, where `D_X` is the dimension
of the source. -/
theorem sum_hilbertSchmidtNorm_scaledPoincare_sq_le [Fintype D.chosenGL] [Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)] [D.profile.IsFullScale] :
    ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      (1 + 9 / D.b ^ 4) * D.filling.mainSecondMoment := by
  -- The bound holds for the group with the chosen places sorted by primes; uncurry the index.
  refine le_of_eq_of_le (Eq.symm ?_)
    (D.hasAmplitudeBlocks_scaledPoincare.sum_hilbertSchmidtNorm_sq_le D.inner_levelRepresentation)
  refine Finset.sum_equiv (κ := D.chosenGL) (Equiv.piCurry _).symm (by simp) fun s _ ↦ ?_
  rw [levelRepresentation_apply]
  -- `congr` compares only the two group elements; a plain `rfl` unfolds the representation.
  congr 4

/-- The second moment with the bound for the dimension of the target: `D.targetDim` times the sum
over `s` in `D.chosenGL` of `‖L* s L‖²` is at most
`#D.chosenGL (1 + 9 / D.b ^ 4) D.filling.sourceDim²`. Here `L = D.scaledPoincare` is the Poincaré
map times `D.poincareScale`, and `L*` is its adjoint. `‖·‖` is the Hilbert–Schmidt norm, `D.b` is
the scale `b` of the data, and `D.filling.sourceDim` is the dimension of the source. -/
lemma targetDim_mul_sum_hilbertSchmidtNorm_sq_le [Fintype D.chosenGL] [Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)] [D.profile.IsFullScale] :
    D.targetDim * ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ D.principalRep (D.spaceY 0) s ∘ₗ
          D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 9 / D.b ^ 4) * D.filling.sourceDim ^ 2) := by
  -- The factor `deg · mass_r` in the bound for the dimension cancels the denominator of
  -- `mainSecondMoment = D_X² / (deg · mass_r)`.
  have h_deg : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have h_mass : 0 < mass D.E D.r := mass_pos D.E D.r
  calc _ ≤ (Nat.card D.chosenGL * D.filling.besselDegree * mass D.E D.r) *
        ((1 + 9 / D.b ^ 4) * D.filling.mainSecondMoment) :=
      mul_le_mul D.targetDim_le_card_mul_besselDegree_mul_mass
        D.sum_hilbertSchmidtNorm_scaledPoincare_sq_le (by positivity) (by positivity)
    _ = _ := by
      rw [mainSecondMoment, Shape.r, card_rowIndex, Nat.card_eq_fintype_card]
      field

/-- The target is not zero, as the almost isometry `e₀ P` from the source has a range of positive
dimension. -/
lemma finrank_targetForms_ne_zero : finrank ℂ D.targetForms ≠ 0 :=
  (D.isNearIsometry_e₀_comp_scaledPoincare.finrank_range_pos D.lt_of_hasLogBound).ne'

/-- **One translate.** For `s` in the finite group `Ḡ = D.chosenGL`, the map `D.goodPoincare s` is
`#Ḡ · e₀ s Π`: the unscaled Poincaré map `Π = D.poincare` from the source forms `D.SourceForm` to
the forms on `Y₀`, then the translation by `s`, then the projector `e₀ = D.e₀` onto the target
forms. These maps spread (`TauCeti.IsSpread`): for every space `F` of target forms, with share `α`
of the dimension of the target, the preimage of `F` under one of them has dimension at most
`(1 + α + 3 ε₀) / 2 · D_X`, where `ε₀ = b⁻² / 8`. Here `b = D.b` is the weight at the places
`D.bPlaces`, and `D_X` is the dimension of `D.SourceForm`. -/
theorem isSpread_goodPoincare [Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)] [D.profile.IsFullScale] :
    TauCeti.IsSpread D.goodPoincare (3 / 2 * (8 * D.b ^ 2)⁻¹) := by
  let : Fintype D.chosenGL := .ofFinite D.chosenGL
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  have h_unitary (s : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute (ρ.asAlgebraHom D.e₀) (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  -- Relax the two different error bounds to the common tolerance `ε₀ = b⁻² / 8`.
  -- Near-isometry controls the preimage dimension; the second moment controls the mean.
  have h_isom : IsNearIsometry (ρ.asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) (8 * D.b ^ 2)⁻¹ :=
    D.isNearIsometry_e₀_comp_scaledPoincare.mono D.le_of_hasLogBound
  have h_moment : finrank ℂ (ρ.asAlgebraHom D.e₀).range *
      ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + (8 * D.b ^ 2)⁻¹) *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ^ 2) := by
    have h_error : 9 / D.b ^ 4 ≤ (8 * D.b ^ 2)⁻¹ := D.le_of_hasLogBound
    grw [finrank_source_eq_sourceDim, ← h_error]
    exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le
  -- Apply the abstract spreading theorem to the scaled map, then transport its conclusion.
  -- Neither the coordinates nor the nonzero factors change the dimension of a preimage.
  refine TauCeti.isSpread_iff.2 fun F ↦ ?_
  obtain ⟨s, hs⟩ := TauCeti.isSpread_iff.1 (isSpread_of_second_moment h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm (by positivity) h_isom h_moment) F
  refine ⟨s, ?_⟩
  rwa [D.comap_scaledPoincare_eq_comap_goodPoincare s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq,
    ← D.sourceFormCoords.finrank_eq] at hs

end Spreading

end New.Data
