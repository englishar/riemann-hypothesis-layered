module

import TauCeti.RingTheory.Valuation.Discrete.UnitPart
public import Strip.Lib.ClassField.Global.CMSplittingCharacters
import Galois.Glue.Lib.ClassField.Global.ExistenceTheorem
public import Strip.Lib.General.NumberTheory.FrobeniusOrbits
import Galois.Glue.Lib.General.NumberTheory.SUnitsAndClassNumber
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Galois.Glue.Lib.ClassField.Global.ArtinMap
public import Galois.Glue.Lib.ClassField.Places.Ideles
public import Galois.Glue.Lib.General.Groups.ProfiniteCharacters

/-! # `Galois.Discharge.New.Congruences.Selmer.AuxiliaryPrimes`: `Galois.Glue` part

The `Galois.Glue`-layer declarations of `Galois.Discharge.New.Congruences.Selmer.AuxiliaryPrimes`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.New.Congruences.Selmer.AuxiliaryPrimes` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Auxiliary prime data and auxiliary sets of primes
-/

namespace New

/-- A finite set `I` of places is auxiliary for `S` if every place of `I` has prime norm, neither it
nor its conjugate lies in `S`, and its conjugate lies outside `I`. -/
@[grind]
def IsAuxiliary {E : Type*} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (S I : Finset (FinPlace E)) : Prop :=
  ∀ v ∈ I, v ∉ S ∧ v.q.Prime ∧ star v ∉ I ∧ star v ∉ S

end New

end
