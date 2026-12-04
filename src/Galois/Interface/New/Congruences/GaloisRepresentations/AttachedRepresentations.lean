module

import Mathlib.Algebra.Azumaya.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Galois.Interface.New.Congruences.GaloisRepresentations.SelmerHypotheses
public import Galois.Interface.New.Determinant.Twist.FitTwists
import Twist.Lib.Shimura.HeckeTower.HeckeData
import Galois.Interface.New.OneLift.HeckeValues.TwistedRatio
public import Galois.Interface.Lib.LocalGL.Green.TauFunctions
public import Galois.Interface.Lib.LocalGL.Shintani.LiftingGreenCharacters
public import Galois.Interface.New.Derivatives.Field.ChosenPlaces
public import Galois.Interface.New.UpperBound.Objects.LabelsAndIndexTypes

/-! # `Galois.Proof.New.Congruences.GaloisRepresentations.AttachedRepresentations`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.GaloisRepresentations.AttachedRepresentations`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.GaloisRepresentations.AttachedRepresentations` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Selmer

/-!
## Lift settings for the descent pairs and for the lift from U(1)

* `New.Selmer.isLiftSetting_descentPair`: the good tuples of labels form a lift setting with the
  descent pair of index `j`.
* `New.Selmer.isLiftSetting_mainPair`, `New.Selmer.trivialLift_mem_range_typeProjection`: for a main
  pair, the constant label `X - 1` forms a lift setting for the lift from `U(1)`. The form
  `trivialLift`, a multiple of the theta lift of the constant function `1`, lies in the range of the
  corresponding idempotent.
-/

section AptInstances

open Polynomial Fintype Finset

/-- If a unit `y` is not a root of `q`, then `1` is not a root of `q` with its roots multiplied by
`y⁻¹`. -/
lemma not_isRoot_one_scaleRoots_inv {K : Type*} [Field K] {q : K[X]} {y : Kˣ}
    (hy : ¬q.IsRoot y.val) : ¬(q.scaleRoots (y⁻¹).val).IsRoot 1 := by
  rw [IsRoot.def, ← y.inv_mul, scaleRoots_eval_mul]
  simpa using hy

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) (ϑ : D.Twist)

/-- Let `j` be a lift index, `1 ≤ j ≤ D.m`, and `ϑ` a twist. Let `c` be a good family of polynomials
over the residue fields at the chosen places: each is a label of degree `D.r` (monic, squarefree,
nonzero at `0`) that vanishes at no `q₂`-th root of unity of its field, `q₂ = P.q₂ D.towerExp`, and
over each of `p₀`, `p₁` one of them is primitive. The `j`-th descent pair with the labels `c` is a
lift setting for `ϑ`. -/
theorem isLiftSetting_descentPair (j : D.LiftIndex)
    {c : ∀ x : Σ i : Fin 2, D.ChosenPlace i, (ResField (D.chosenPlace x))[X]}
    (hc : c ∈ D.goodTupleFamilies) : IsLiftSetting (D.descentPair ϑ j) c ϑ := by
  classical
  -- Over each of the two primes, the labels form a good tuple.
  have h_good (i : Fin 2) :
      (∀ w : D.ChosenPlace i, IsAllowedPolynomial (P.q₂ D.towerExp) (card D.RowIndex) (c ⟨i, w⟩)) ∧
      ∃ w : D.ChosenPlace i, IsPrimitivePolynomial (card D.RowIndex) (c ⟨i, w⟩) :=
    mem_goodTuples.1 (mem_piFinset.1 (mem_map_equiv.1 hc) i)
  refine
    { toLevelPlaces_eq := rfl
      exists_tamePart_eq_chiMLocal_zpow_mul := ⟨j, j.property, rfl⟩
      odd := by simp [D.card_rowIndex, D.r_odd, D.t_odd, DescentPair.rankDiff]
      rank_le := by simp [D.card_rowIndex, DescentPair.rankDiff]
      isLabel w := ((h_good w.1).1 w.2).isLabel
      exists_primitive_or_one i := ?_
      not_isRoot_scaledTypePoly w := ?_ }
  · obtain ⟨w, hw⟩ := (h_good i).2
    exact ⟨⟨i, w⟩, w.property.2, .inl ⟨D.card_rowIndex, hw⟩⟩
  · -- `1` is a root of the scaled type polynomial exactly when `x`, the unit naming the character
    -- at `w`, is a root of `c w`; it is a root of unity of order dividing `P.q₂ D.towerExp`, so it
    -- is not.
    have hϑ_one : ϑ.tamePart ((D.levelPlaces ϑ).chosenPlace w) = 1 :=
      ϑ.toTameChar.tamePart_eq_one_of_isChosen (D.isChosen_levelPlaces_chosenPlace ϑ w)
    set v : FinPlace D.E := (D.descentPair ϑ j).chosenPlace w
    set x : (ResField v)ˣ := charName (faithfulChar (ResField v)) ((D.descentPair ϑ j).tamePart v)
    have h_not_root : ¬(c w).IsRoot x.val :=
      ((h_good w.1).1 w.2).not_isRoot
        (charName_pow_eq_one (k := ResField v) (D.chiMLocal_zpow_mul_pow_eq_one _ hϑ_one))
    change ¬((c w).scaleRoots
      (charName (faithfulChar (ResField v)) ((D.descentPair ϑ j).tamePart v)⁻¹).val).IsRoot 1
    rw [map_inv]
    exact not_isRoot_one_scaleRoots_inv h_not_root

variable {D} {p : D.CriticalPair} {j : ℕ}

/-- Let `p = (ν, z)` be a main pair for `j` (`New.Data.CriticalPair.IsMainPair`): `D.m < z ≤ D.r`,
`1 ≤ j ≤ D.m`, the character `ν` of `U(1)` has tame part `D.chiMLocal ^ j`, and its weight `-c`
satisfies `w_j + D.r - D.t ≤ c ≤ w_j` with `w_j = D.liftWeight j`. Let `ϑ` be a twist. The descent
pair of `p.lValueData hp.hasLiftRank ϑ`, the data for the lift of `ν ϑ` from `U(1)` to `U(2 z)`, has
a space `W` of rank one. With every label equal to `X - 1` it is a lift setting for `ϑ`
(`New.Selmer.IsLiftSetting`). -/
theorem isLiftSetting_mainPair (hp : p.IsMainPair j) :
    IsLiftSetting (p.lValueData hp.hasLiftRank ϑ).descentPair
      (fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦ X - 1) ϑ := by
  have h_fit : p.HasLiftRank (Data.RankOneIndex p.z) := hp.hasLiftRank
  have hz : p.z ∈ Set.Ioc D.m D.r := hp.z_mem
  -- The rank `card Unit` of `W` is `1` and the difference `rankDiff` is `2 z - 1`; both are odd.
  refine
    { toLevelPlaces_eq := rfl
      exists_tamePart_eq_chiMLocal_zpow_mul := ⟨j, hp.j_mem,
        show p.tamePart * ϑ.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart by rw [hp.tamePart_eq]⟩
      odd := by grind [card_unique]
      rank_le := by grind [card_unique]
      -- `map_one` is kept out of `simp` because it would undo the rewriting of `1` as `C 1`.
      isLabel i := by simp [IsLabel, ← C_1, Monic, -map_one, separable_X_sub_C.squarefree]
      exists_primitive_or_one k := ⟨⟨k, D.chosenEquiv k 1⟩, (D.chosenEquiv k 1).property.2, by simp⟩
      not_isRoot_scaledTypePoly i := ?_ }
  -- The scaled type polynomial has the root `1` only if the tame part of `ν` is trivial at the
  -- place, and a main pair is ramified.
  have h_ram (w : FinPlace D.E) : p.tamePart w ≠ 1 ↔ D.IsChosen w := hp.isRamified w
  simp [MulEquiv.map_eq_one_iff, scaledTypePoly, ← C_1, -map_one, isChosen_chosenPlace, h_ram,
    sub_eq_zero]

/-- Let `p = (ν, z)` be a main pair for `j`: `D.m < z ≤ D.r`, `1 ≤ j ≤ D.m`, the character `ν` of
`U(1)` has tame part `D.chiMLocal ^ j`, and its weight `-c` satisfies `w_j + D.r - D.t ≤ c ≤ w_j`
with `w_j = D.liftWeight j`. Let `ϑ` be a twist and `Y = p.lValueData hp.hasLiftRank ϑ` the data for
the lift of `ν ϑ` from `U(1)` to `U(2 z)`. Then the form `Y.trivialLift`, a multiple of the theta
lift of the constant function `1`, lies in the range of the idempotent `typeProjection` of the
descent pair of `Y` with every label equal to `X - 1`. -/
theorem trivialLift_mem_range_typeProjection (hp : p.IsMainPair j) :
    (p.lValueData hp.hasLiftRank ϑ).trivialLift ∈
      (typeProjection (p.lValueData hp.hasLiftRank ϑ).descentPair
        fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦ X - 1).range := by
  classical
  set Y := p.lValueData hp.hasLiftRank ϑ
  -- The label `X - 1` belongs to the trivial character of `GL₁`.
  have h_label (w : FinPlace D.E) (g : GL Unit (ResField w)) :
      (labelChar (faithfulChar (ResField w))
          (X - C (charName (faithfulChar (ResField w)) 1).val)).evalGL g = 1 := by
    rw [labelChar_X_sub_C]
    -- On `GL₁` the rank `1` part of a function is the function itself.
    exact (ite_eq_left (by simp)).trans ((evalGL_detChar 1 g).trans (MulChar.one_apply_coe g.det))
  have h_isLabel (i : Y.descentPair.ChosenIndex) :
      IsLabel (card Unit) (X - 1 : (ResField (Y.descentPair.chosenPlace i))[X]) :=
    (isLiftSetting_mainPair ϑ hp).isLabel i
  refine ⟨Y.trivialLift, ?_⟩
  -- The idempotent is the mean over the group, which fixes `Y.trivialLift`.
  change typeProjection Y.descentPair (fun _ ↦ X - 1) Y.trivialLift = Y.trivialLift
  simp_all [Representation.asAlgebraHom_eq_sum, tupleIdem, labelIdem, Y.formAction_trivialLift,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, prod_ne_zero_iff]

end AptInstances

end New.Selmer

end
