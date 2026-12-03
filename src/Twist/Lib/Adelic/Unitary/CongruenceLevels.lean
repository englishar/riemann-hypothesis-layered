module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import Strip.Lib.Adelic.Unitary.Defs
public import Strip.Lib.General.LinearAlgebra.IntegralLattices
import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Strip.Lib.Adelic.Unitary.CongruenceLevels

/-! # `Strip.Lib.Adelic.Unitary.CongruenceLevels`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Unitary.CongruenceLevels`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Unitary.CongruenceLevels` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Action on vectors of a level through lifts

* `New.liftResidue`: a chosen lift of an element of the product, supported at the `w i` and their
  conjugates.
* `New.apply_liftResidue_eq`: on vectors of level `levelOf w H` and character `χ` composed with
  reduction, all lifts act alike.
-/

section FiniteGroupAction

variable {n ι A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  [NumberField.IsCMField E] {w : ι → FinPlace E} [CommRing A] [AddCommGroup W] [Module A W]
  {π : Representation A (Gf E n) W} {H : Subgroup (∀ i : ι, GL n (ResField (w i)))} {χ : H →* A}

variable [Finite ι] [IsConjApart w] (s : ∀ i : ι, GL n (ResField (w i)))

attribute [local grind] New.liftResidue

/-- The chosen lift `liftResidue s` is supported at the places `w i` and their conjugates. -/
lemma liftResidue_mem_supportedOn : (liftResidue s).val ∈ Gf.supportedOn n (Set.range w) :=
  (exists_reduceFamily_eq s).choose_spec.1

end FiniteGroupAction

end New

end
