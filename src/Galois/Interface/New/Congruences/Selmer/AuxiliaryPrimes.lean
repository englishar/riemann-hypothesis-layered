module

import TauCeti.RingTheory.Valuation.Discrete.UnitPart
public import Strip.Lib.ClassField.Global.CMSplittingCharacters
import Galois.Interface.Lib.ClassField.Global.ExistenceTheorem
public import Strip.Lib.General.NumberTheory.FrobeniusOrbits
import Galois.Interface.Lib.General.NumberTheory.SUnitsAndClassNumber
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Galois.Interface.Lib.ClassField.Global.ArtinMap
public import Galois.Interface.Lib.ClassField.Places.Ideles
public import Galois.Interface.Lib.General.Groups.ProfiniteCharacters

/-! # `Galois.Proof.New.Congruences.Selmer.AuxiliaryPrimes`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.Selmer.AuxiliaryPrimes`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.Selmer.AuxiliaryPrimes` for the overview. -/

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
