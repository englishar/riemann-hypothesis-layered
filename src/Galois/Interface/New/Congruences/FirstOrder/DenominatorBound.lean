module

import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.Analysis.Normed.Ring.CompactMonoid
public import Galois.Interface.New.Congruences.FirstOrder.TraceRelations
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import TauCeti.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Transfer
import Mathlib.Algebra.Group.Action.Sum
import Strip.Lib.ClassField.LocalDuality.KummerFiniteness
import Galois.Interface.New.Congruences.GaloisRepresentations.AttachedRepresentations
import Strip.New.Reduction.Data.Sizes

/-! # `Galois.Proof.New.Congruences.FirstOrder.DenominatorBound`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.FirstOrder.DenominatorBound`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.FirstOrder.DenominatorBound` for the overview. -/

@[expose] public section

namespace New.Selmer

open Polynomial Fintype Module Filter Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero PadicInt Units

/-- A lift generator of `Z`: a form in `Z`, in the range of an apt projection inside the image of
`E`, that lifts a system with a main summand whose twist by `ϑ.invAvatar` has a Selmer group with
divisible coefficients of length at most `sel` (`HasDivisibleSelmerLengthLe`). -/
structure IsLiftGenerator {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    (ϑ : D.Twist) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) (y : O.FormV) : Prop where
  /-- The form lies in `Z`. -/
  mem : y ∈ Z
  /-- The form is in the range of `typeProjection O c` for a type `c` in lift setting, inside the
  image of `E`. -/
  exists_type : ∃ c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X],
    y ∈ (typeProjection O c).range ∧ IsLiftSetting O c ϑ ∧
    (typeProjection O c).range ≤ (O.groupAlgAction E).range
  /-- The form lifts a system with a main summand `R` for a pair `V` with
  `O.u1Char = V.u1Char * ϑ.toAutChar`, and the Selmer group with divisible coefficients of the
  twisted main summand has length at most `sel`. -/
  exists_hasLiftHeckePolynomial : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z ∧
    ∃ (R : GalRep ℓ D.E r) (V : DescentPair D.E r n),
      IsMainSummand V z R ∧ O.u1Char = V.u1Char * ϑ.toAutChar ∧
      ∃ γ : AbsGal D, HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ sel

end New.Selmer
