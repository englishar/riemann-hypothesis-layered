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
public import Galois.Interface.New.Congruences.LocalLoss.Basic
public import Galois.Interface.New.UpperBound.Objects.AuxiliaryPair
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs
public import Galois.Interface.Lib.General.LinearAlgebra.MatrixPolynomials
public import Galois.Interface.Lib.GaloisRep.Main.Defs

/-! # `Galois.Proof.New.Congruences.GaloisRepresentations.SelmerHypotheses`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.GaloisRepresentations.SelmerHypotheses`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.GaloisRepresentations.SelmerHypotheses` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Bad places and ℓ-adic avatars of characters of U(1)

For the data `D`, an embedding of `D.E` in `ℚ̄` (`New.Ω`) is fixed.

* `New.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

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

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

/-- The tame part of a tame character `ϑ` is trivial at every chosen place
(`New.Data.IsChosen`). -/
lemma New.Data.TameChar.tamePart_eq_one_of_isChosen {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    {v : FinPlace D.E} (hv : D.IsChosen v) : ϑ.tamePart v = 1 := by
  refine ϑ.tamePart_eq_one v fun hQ ↦ ?_
  -- The places of the modulus `ϑ.Q` are not chosen.
  obtain ⟨-, h_not_chosen, -⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl hQ)
  exact h_not_chosen hv

/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`. -/
lemma New.Data.isChosen_levelPlaces_chosenPlace {P : Parameters} (D : Data P) (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) := by
  obtain ⟨k, w, hw, -⟩ := i
  exact hw

/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`, the tame part of `ϑ` is trivial there, and it lies above `p₀` or `p₁`. -/
lemma New.Selmer.isChosen_chosenPlace {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) :
    D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) ∧
    ϑ.tamePart ((D.levelPlaces ϑ).chosenPlace i) = 1 ∧
    (D.levelPlaces ϑ).chosenPlace i ∈ placesAboveM D :=
  have h_chosen : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) :=
    D.isChosen_levelPlaces_chosenPlace ϑ i
  ⟨h_chosen, ϑ.tamePart_eq_one_of_isChosen h_chosen, h_chosen.mem_placesAboveM⟩

namespace New.Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds

* `New.Selmer.twistError`: the number `e'_ℓ` of the twisting theorem.

`New.CoeffRing ℓ` are the rings of integers of finite Galois extensions of `ℚ_ℓ`, and
`∀ᶠ O in .atTop` means for all large ones; `New.ellVal` and `New.CoeffRing.normLength` are
normalised so that `ℓ` counts one.
-/

section RowColumnDefs

open Fintype GaloisRep Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ]
  {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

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

variable (ℓ D) in
/-- The negligible number `e'_ℓ = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)` that bounds the
Selmer groups, the ramification and the valuations of the `L`-values of a good twist. The integer
`New.Data.chosenGroupOrder` is the order of the product of `GL (D.r * D.t)` over the residue fields
at the chosen places. -/
noncomputable def twistError : NNReal :=
  (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder + (1 / 2) ^ ℓ

section SelmerLength

variable (γ : AbsGal D)

/-- `u` and `ψ'` are models over `O` of `R` and `ψ`, and on the twisted lattice `ψ' u` the element
`γ` is a scalar `ζ'` with `ζ' - 1` a unit. -/
structure IsTwistedLattice {O : CoeffRing ℓ} (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O)
    (ζ' : ↑O) : Prop where
  /-- `u` is a lattice in `R`. -/
  isLatticeIn : IsLatticeIn R u
  /-- `ψ'` is `ψ`. -/
  twist_eq (g : AbsGal D) : ψ' g = ψ g
  /-- `γ` acts on the twisted lattice by the scalar `ζ'`. -/
  apply_eq_smul : twistRep (.id O) ψ' u γ = ζ' • 1
  /-- `ζ' - 1` is a unit. -/
  isUnit_sub_one : IsUnit (ζ' - 1)
  /-- `γ` lies in an inertia group above a place that does not divide `ℓ`. -/
  mem_inertiaAbove : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ

end SelmerLength

/-- The length of the Selmer group of a lattice `ρ` with coefficients in `Frac(O) / O`: the
continuous cocycles that are unramified off `ℓ p₀ p₁`, `Q` and `Q̄`, lie in `H¹_f` above `ℓ` and
vanish at `γ`. -/
noncomputable def crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing ℓ}
    (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (γ : AbsGal D) : ℕ∞ :=
  divisibleSelmerLength ρ (placesDividing D.E ℓ ∪ placesAboveM D ∪ .conjClosure Q)
    (crysRelations ρ ∪ {Finsupp.single γ 1})

/-- Over all large coefficient rings `O` there are models `u` and `ψ'` of `R` and `ψ` such that `γ`
acts on the twisted lattice `ψ' u` by a scalar `ζ'` (see `IsTwistedLattice`) and the
Selmer group of `ψ' u` with coefficients in `Frac(O) / O` has length at most `sel`, normalised by
`len O / ℓ = 1`. -/
def HasDivisibleSelmerLengthLe {n : Type} [Fintype n] [DecidableEq n]
    (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E n) (Q : Finset (FinPlace D.E)) (γ : AbsGal D)
    (sel : ENNReal) : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ u ψ' ζ' ∧
      O.normLength (crystallineSelmerLength (twistRep (.id O) ψ' u) Q γ) ≤ sel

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

/-- A main summand: a conjugate self-dual representation of empty level whose jumps satisfy
`IsMainSummandWeights`, with four more conditions. At the places above `p₀ p₁` prime to `ℓ`, a power
prime to the place kills the image of inertia and two determinants have bounded valuation. The image
of a lattice spans all matrices, and it contains a scalar with prescribed cyclotomic character. Some
inertia element acts by a scalar of large order modulo the maximal ideal. -/
structure IsMainSummandLike : Prop extends IsConjSelfDualOfLevel D t J ∅ R,
  IsMainSummandWeights D (card n) t J where
  /-- At every `A` over a place `v ∣ p₀ p₁` prime to `ℓ`, there are an inertia element `γ` and an
  integer `N` prime to `v` such that `R` is trivial on the `N`-th powers of inertia, and
  `det (R γ - 1)` and `det (R (γ^c)⁻¹ - 1)` have valuation at most `card n` times that of
  `D.chosenGroupOrder`. If `v` is a chosen place, `γ` is the tame generator `hA.tameGenerator`. -/
  inertia_above_M : ∀ v ∈ placesAboveM D \ placesDividing D.E ℓ,
    ∀ ⦃A : ClosurePlace⦄ (hA : IsPlaceOver A v), ∃ (γ : inertiaGroup Gal(Ω/D.E) A) (N : ℕ),
    (D.IsChosen v → γ = hA.tameGenerator) ∧
    A.valuation N.cast = 1 ∧
    (∀ s ∈ inertiaGroup Gal(Ω/D.E) A, R (s ^ N) = 1) ∧
    ellVal ((R γ).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder ∧
    ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder
  /-- For all large coefficient rings `O`, the image of every lattice `u` in `R` spans all matrices
  over `O`. -/
  span_eq_top : ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O,
    IsLatticeIn R u → Submodule.span O (Set.range u) = ⊤
  /-- For all large coefficient rings `O` and every lattice `u` in `R` over `O`, some `g` with
  cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
  exists_scalar_cyclotomicChar : ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
    ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
      (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1
  /-- Some inertia element at a place above `p₀` or `p₁` and prime to `ℓ` acts by a scalar `y` such
  that `y ^ (ℓ ^ a * j) - 1` is a unit for all `a` and `1 ≤ j ≤ 4 * card n + 2`. -/
  exists_scalar_inertia :
      ∃ γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ), ∃ y : PadicAlgCl ℓ,
        (R γ).val = y • 1 ∧ ∀ a : ℕ, ∀ j ∈ Icc 1 (4 * card n + 2), ‖y ^ (ℓ ^ a * j) - 1‖ = 1

end RowColumnDefs

section AptTupleDefs

open Polynomial Fintype Set GaloisRep AlgHeckeChar AutChar

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ] {r n : Type}
  {m : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The normalising character -/

/-- The ℓ-adic avatar of the algebraic Hecke character built from the inverse of the character
`O.charW`, with weight `-card r`. Here `card r` is the dimension of the space `W` of `O`. It
normalises the representations attached to forms on `V`, which has dimension `card n`. -/
abbrev normalizingAvatar (O : DescentPair D.E r n) : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ :=
  ((HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0).avatar

variable (O : DescentPair D.E r n) (k : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E m)

/-- The normalised representation: R twisted by the character `New.Selmer.normalizingAvatar`. -/
abbrev normalizedRep (R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)) : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ) :=
  twistByChar (m := n) (normalizingAvatar O) R

/-! ### Scaled type polynomials -/

/-- The label c_i with its roots multiplied by the element of the residue field that names
(`New.charName`) the character `(O.tamePart w)⁻¹`, where `w = O.chosenPlace i`. -/
def scaledTypePoly (i : O.ChosenIndex) : (ResField (O.chosenPlace i))[X] :=
  (c i).scaleRoots
    (charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹).val

/-- The descent pair `O` with the labels `c` is a lift setting for the twist `ϑ`. Conditions on the
pair: its places are `D.levelPlaces ϑ`. Its character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart`
with `1 ≤ j ≤ D.m`. The numbers `card r` and `O.rankDiff` are odd, with `card r ≤ D.r` and
`O.rankDiff ≤ D.t`. Conditions on the labels: each `c i` is a label of degree `card r`. Its scaled
type polynomial (`New.Selmer.scaledTypePoly`) does not have `1` as a root. Over each prime
`D.levelPrime k`, one of the labels is primitive with `card r = D.r`, or is `X - 1` with
`card r = 1`. -/
structure IsLiftSetting (ϑ : D.Twist) where
  /-- The places of `O` are those of `D.levelPlaces ϑ`. -/
  toLevelPlaces_eq : O.toLevelPlaces = D.levelPlaces ϑ
  /-- The character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart` for some `1 ≤ j ≤ D.m`. -/
  exists_tamePart_eq_chiMLocal_zpow_mul : ∃ j ∈ Icc 1 D.m,
    O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart
  /-- The rank `card r` and the number `O.rankDiff` are odd. -/
  odd : Odd (card r) ∧ Odd O.rankDiff
  /-- `card r ≤ D.r` and `O.rankDiff ≤ D.t`. -/
  rank_le : card r ≤ D.r ∧ O.rankDiff ≤ D.t
  /-- Each `c i` is a label of degree `card r`. -/
  isLabel (i : O.ChosenIndex) : IsLabel (card r) (c i)
  /-- Over each prime `D.levelPrime k` there is a place `O.chosenPlace i` where either
  `card r = D.r` and `c i` is a primitive polynomial (`IsPrimitivePolynomial`), or `card r = 1` and
  `c i = X - 1`. -/
  exists_primitive_or_one (k : Fin 2) : ∃ i : O.ChosenIndex,
    ↑(D.levelPrime k) ∈ (O.chosenPlace i).asIdeal ∧
    (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i) ∨ card r = 1 ∧ c i = X - 1)
  /-- The scaled type polynomial `New.Selmer.scaledTypePoly O c i` does not have `1` as a root. -/
  not_isRoot_scaledTypePoly (i : O.ChosenIndex) : ¬(scaledTypePoly O c i).IsRoot 1

open scoped Classical in
/-- The endomorphism of the space of forms given by the action of the group-algebra idempotent
attached to the tuple of labels c. -/
abbrev typeProjection : Module.End ℂ O.FormV := O.groupAlgAction (tupleIdem r c)

/-- The trace of `u` is `ψ · tr R + ∑_{e < t} cyc⁻¹ ^ e`: on traces, `u` is the sum of the twist
`ψ R` and the first `t` powers of the inverse cyclotomic character. -/
def HasLiftTrace (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E m) (t : ℕ)
    (u : GalRep ℓ D.E n) : Prop :=
  ∀ g : AbsGal D, (u g).val.trace =
    ψ g * (R g).val.trace + ∑ e ∈ Finset.range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e

/-- `R` is a main summand (`IsMainSummandLike`), and it serves all twists of `O`: if the character
of a descent pair `V` is `O.u1Char` twisted by `ϑ` and the eigenform `y` for `V` lifts the system of
Hecke eigenvalues `z`, then on traces the normalised representation attached to `y` is the sum of
`ψ R` and the first `V.rankDiff` powers of the inverse cyclotomic character (`HasLiftTrace`), with
`ψ` the avatar of `ϑ⁻¹`. -/
def IsMainSummand (z : FinPlace D.E → ℕ → ℂ) (R : GalRep ℓ D.E r) : Prop :=
  -- (a) `R` is a main summand for some jumps `τ`
  (∃ τ : (D.E →+* ℂ) → Multiset ℤ, IsMainSummandLike D O.rankDiff τ R) ∧
  -- (b) the trace identity, for all data `V` whose character is `O.u1Char` twisted by `ϑ`
  ∀ {ϑ : D.TameChar} {V : DescentPair D.E r n} {y : V.FormV} {H : FinPlace D.E → ℂ[X]}
    {S : GalRep ℓ D.E n},
    V.u1Char = O.u1Char * ϑ.toAutChar → V.HasLiftHeckePolynomial y z → IsEigenform y H →
      Attached H S → HasLiftTrace ϑ.invAvatar R V.rankDiff (normalizedRep V S)

end AptTupleDefs

/-!
## Lift settings, label idempotents, and split places off the level

Small facts used with a descent pair `O` (`New.DescentPair`) and a tuple `c` of polynomials over the
residue fields at the places `O.chosenPlace i`. Only `New.Selmer.IsLiftSetting.card_le` and
`New.Selmer.IsLiftSetting.isChosen_chosenPlace` assume that the tuple is a lift setting for a twist
(`New.Selmer.IsLiftSetting`). The other facts hold for any tuple `c`.

* `New.Selmer.IsLiftSetting.isSymmetric_typeProjection`,
  `New.Selmer.IsLiftSetting.typeProjection_eq_self_of_mem_range`,
  `New.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`: the idempotent
  `typeProjection O c` is self-adjoint and fixes its range. Its range is stable under the Hecke
  polynomials `O.heckePolyOnForms` off the level.
-/

section AptTuples

open Fintype GaloisRep Gf Module.End LinearMap

variable {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

/-- Infinitely many places of `E` are split and are, with their conjugates, outside the places of
the descent pair `O`. -/
lemma frequently_isSplit_notMem_places (O : DescentPair D.E r n) :
    ∃ᶠ w : FinPlace D.E in Filter.cofinite, w.IsSplit ∧ w ∉ O.places.conjClosure := by
  classical
  -- Places of prime norm are split and infinite in number; finitely many lie in
  -- `O.places.conjClosure`.
  exact frequently_prime_q.mp (O.places.toFinite.conjClosure.eventually_cofinite_notMem.mono
    fun w hw hq ↦ ⟨isSplit_of_q_prime hq, hw⟩)

end AptTuples

end New.Selmer

end
