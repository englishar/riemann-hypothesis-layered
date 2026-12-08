module

import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TauCeti.NumberTheory.Padics.Cardinality
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Cyclotomic
public import Strip.Lib.General.NumberTheory.PadicLimitsValuation
public import Strip.Lib.General.LinearAlgebra.MatrixPolynomials
public import Galois.Interface.New.OneLift.TestedForms
public import Strip.New.UpperBound.Objects.Rows
public import Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Mathlib.Algebra.CharP.Subring
import Strip.Lib.ClassField.HeckeL.ContinuationAtOne
import Strip.Lib.General.NumberTheory.FrobeniusOrbits
public import Galois.Interface.Lib.ClassField.Avatar.HeckeBaseChange
public import Galois.Interface.Lib.ClassField.Local.ArtinMap
public import Galois.Interface.Lib.GaloisRep.Main.AttachedRepresentations
public import Galois.Interface.Lib.GaloisRep.Main.DivisibleSelmerModules
public import Galois.Interface.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
public import Galois.Interface.Lib.General.NumberTheory.PadicLimitsValuation
public import Galois.Interface.New.UpperBound.Objects.AuxiliaryPair
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs
public import Galois.Interface.Lib.General.LinearAlgebra.MatrixPolynomials
public import Galois.Interface.Lib.GaloisRep.Main.Defs

/-!
# Conjugate self-dual representations of a level: vocabulary

The predicates on `ℓ`-adic Galois representations that the boundary statement for attached
representations (box 1 of the Galois re-cut, `Galois.Derivation.Boundary`) needs, split out of
`Galois.Interface.New.Congruences.GaloisRepresentations.SelmerHypotheses` so that it can be stated
without a `Congruences` module.

* `New.Selmer.AbsGal`, `New.Selmer.placesAboveM`, `New.Selmer.badPlaces`: the absolute Galois group
  of the field of the data, and its places above `p₀ p₁` and above `ℓ p₀ p₁ N`.
* `New.Selmer.IsConjSelfDual`: continuity, a non-degenerate trace form and conjugate self-duality on
  traces, `R^c ≅ R^∨(1 − t)`.
* `New.Selmer.IsConjSelfDualOfLevel`: `IsConjSelfDual` and the local conditions at the places off a
  set `S` or above `ℓ p₀ p₁`.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open Matrix.GeneralLinearGroup Polynomial Units GaloisRep AlgHeckeChar WeilData AutChar.HasWeight

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

/-- `D.E` is a `New.CMFieldWithRoot5040`. Its embedding in `Ω` factors through the cyclotomic field
of conductor `D.cyclotomicConductor`. -/
noncomputable instance instCMFieldWithRoot5040E : CMFieldWithRoot5040 D.E :=
  {((cycloField _).val.comp P.toCycloField).toAlgebra with}

lemma _root_.New.Data.algebraMap_mem_cycloField (x : D.E) :
    algebraMap D.E Ω x ∈ cycloField D.cyclotomicConductor :=
  Subtype.prop (P.toCycloField x)

/-! ### The Galois group and the bad places -/

/-- The absolute Galois group of the field E of the data D: automorphisms of an algebraic
closure of E fixing E. -/
abbrev AbsGal : Type := Gal(Ω/D.E)

/-- The set of finite places of E above one of the two primes p₀, p₁ of the data. -/
def placesAboveM : Set (FinPlace D.E) :=
  {v : FinPlace D.E | ∃ i : Fin 2, ↑(D.levelPrime i) ∈ v.asIdeal}

/-- The finite set of places of E dividing `ℓ p₀ p₁ N`, with `N` the level of the data; these are
the bad places. -/
noncomputable def badPlaces : Finset (FinPlace D.E) :=
  (finite_natCast_mem (K := D.E) (ℓ * (D.M * D.N))).toFinset

variable {D ℓ}

/-- A chosen place (`New.Data.IsChosen`) lies above `p₀` or `p₁`. -/
lemma _root_.New.Data.IsChosen.mem_placesAboveM {v : FinPlace D.E} (hv : D.IsChosen v) :
    v ∈ placesAboveM D :=
  let ⟨i, _, h_above⟩ := D.isChosen_iff.1 hv
  ⟨i, h_above⟩

variable [PadicIso ℓ]

/-! ### Avatars and the cyclotomic character -/

/-- The ℓ-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute
Galois group of E with values in ℚ̄_ℓ. Here ι is the isomorphism of ℂ with ℚ̄_ℓ that the instance
`New.PadicIso ℓ` fixes. -/
noncomputable def _root_.New.Data.TameChar.invAvatar (ϑ : D.TameChar) : AbsGal D →* PadicAlgCl ℓ :=
  (coeHom (PadicAlgCl ℓ)).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar

end New.Selmer

namespace New.Selmer

open Fintype GaloisRep Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (S : Set (FinPlace D.E)) (R : GalRep ℓ D.E n)

/-- `R` is continuous, has non-degenerate trace form, and is conjugate self-dual up to twist,
`R^c ≅ R^∨(1 − t)`. Self-duality is stated on traces: `tr R(g^c) = cyc(g)^{1−t} tr R(g⁻¹)` for all
`g`, where `t = 0` is read as `t = 1`. -/
structure IsConjSelfDual : Prop where
  /-- `R` is continuous. -/
  continuous : Continuous R
  /-- The trace form on the span of the image of `R` is non-degenerate. -/
  nondeg : IsTraceNondeg R
  /-- Conjugate self-duality on traces: `tr R(g^c) = cyc(g)^{1 - t} tr R(g⁻¹)`, where
  `cyclotomicInv` is the inverse of the cyclotomic character `cyc`; `t = 0` is read as `t = 1`. -/
  trace_conj (g : Gal(Ω/D.E)) :
      (R (conjGal g)).val.trace = cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ (t - 1) * (R g⁻¹).val.trace

variable (D)

/-- A conjugate self-dual representation of level `S`: `R` satisfies `IsConjSelfDual`, and three
local conditions hold at every place `v` that is outside `S` or divides `ℓ p₀ p₁`. -/
structure IsConjSelfDualOfLevel : Prop extends IsConjSelfDual t R where
  /-- At every place `v` off `S` or above `ℓ p₀ p₁`, and every `A` over `v`: `R` is trivial on
  inertia near `1` (potentially crystalline above `ℓ`), has jumps `J` (`HasJumpsAt R A J`, read
  through the isomorphism fixed by the instance `New.PadicIso ℓ`), and is unramified (crystalline
  above `ℓ`) if `v` is prime to `p₀ p₁`. -/
  local_conditions : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D), ∀ ⦃A : ClosurePlace⦄,
    IsPlaceOver A v →
    IsFiniteTypeAt R A ∧ HasJumpsAt R A J ∧ (v ∉ placesAboveM D → GaloisRep.IsGoodAt R A)

end New.Selmer

end
