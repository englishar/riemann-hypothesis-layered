module

public import Twist.Lib.LocalGL.Iwahori.ParahoricStructure
public import Galois.Interface.Lib.ClassField.HeckeCharacter.Basic
public import Strip.Lib.General.Algebra.BezoutFlat
public import Galois.Interface.New.Congruences.FirstOrder.EvenClasses
public import Galois.Interface.New.Congruences.FirstOrder.DenominatorBound
public import Galois.Interface.New.UpperBound.Objects.LiftChains
public import Galois.Interface.New.Congruences.Selmer.TwistingTheorem

/-!
# The Galois input of the proof, as one structure

`New.GaloisInput` lists the five facts from the theory of Galois representations, Galois cohomology
and class field theory that the proof of `riemannHypothesis` uses. They enter at exactly one point,
`New.exists_isRegularFamily_of_galoisInput` (the existence of regular families of twists, Theorem C's
input), and the rest of the proof uses no Galois representations and no Galois cohomology. It does
use class field theory (the `Strip` layer has a `ClassField` library), which is a different theory
from the five facts below.

* `attached` (G1): every Hecke eigensystem of good forms on the rank-`r` space `W_m` has an `ℓ`-adic
  Galois representation that is a *main summand* for each descent pair of the trivial twist: the
  representations attached to the theta lifts of the system have, up to normalisation, the trace of
  the (twisted) main summand plus a string of characters `O(-e)`, and the main summand satisfies the
  global and local conditions `IsMainSummandLike` (conjugate self-duality, Hodge–Tate jumps, finite
  type at every place, control of inertia at the chosen places, big image). This packages the
  existence of attached Galois representations for definite unitary groups and local–global
  compatibility (spherical, tame/parahoric).
* `attached_mainPair` (G2): the same for the rank-one lifts of main pairs, with the trivial
  eigensystem: the rank-one representation is a main summand (Galois characters of Hecke
  characters, local–global compatibility of class field theory).
* `twisting` (G1, G2, G3): the anticyclotomic twisting theorem. For finitely many main-summand-like
  representations there is an `m`-fold twist `τ` such that every power `τ ^ j` has small auxiliary
  ramification, every twisted representation has a crystalline Selmer group (divisible
  coefficients, killed at an inertial element) of normalised length at most `twistError ℓ D`, and
  the ratios of `L`-values of ramified pairs have valuation at most `twistError ℓ D` (this last
  clause is G3, `HasSmallRatios`). Inside: Chebotarev, Greenberg–Wiles, Poitou–Tate reciprocity,
  class field theory, and a Galois-free root count.
* `ribet` (G1, G2): Ribet's method. If the space `Z` is spanned by lift generators whose main
  summands have short twisted Selmer groups, the projection to `Z` has denominator at most
  `clearingBound D ℓ` per dimension and per unit of rank (`DenominatorLe`). Inside: attached
  representations and pseudo-representations of the Hecke algebra, local–global compatibility at
  Taylor–Wiles places, a Fitting-ideal bound, local duality and integral `p`-adic Hodge theory for
  the local loss.
* `oddClasses` (constant of G1, G2): the odd class groups of abelian CM fields with Tate-twisted
  coefficients have length at most `v(X)` for one integer `0 < X ≤ 2 ^ (4 (N + t + 3) ^ 27) h_E`. The
  constant `clearingBound` is defined with this `X` (`Selmer.oddClassBound`, by
  `Classical.epsilon`), and the budget needs its size.

`New.galoisInput` (in `Galois.Proof.New.Interface.Galois.Discharge`) proves all five from the library.
-/

@[expose] public section

open New Selmer Submodule Data GaloisRep

namespace New

/-- **The Galois input.** Five statements, each the exact form in which the proof of `riemannHypothesis`
uses the theory of Galois representations. See the module docstring. -/
structure GaloisInput : Prop where
  /-- **G1. Attached representations, rank `r`.** -/
  attached : ∀ {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ)
    {p : FinPlace D.E × ℕ → ℂ},
    D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) p ≠ ⊥ →
      ∀ j : D.LiftIndex, ∃ T : GalRep ℓ D.E D.RowIndex,
        IsMainSummand (D.descentPair TameChar.one j) (fun (w : FinPlace D.E) (i : ℕ) ↦ p (w, i)) T
  /-- **G2. Attached representations, rank one (main pairs).** -/
  attached_mainPair : ∀ {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] {ι : PadicIso ℓ}
    (p : {p : D.CriticalPair × D.LiftIndex // p.1.IsMainPair p.2}),
    ∃ T : GalRep ℓ D.E Unit,
      IsMainSummand (p.val.1.lValueData p.prop.hasLiftRank (1 : D.Twist)).descentPair 1 T
  /-- **The twisting theorem** (Selmer bound for G1, G2; small ratios G3). -/
  twisting : ∀ {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ] (ι : PadicIso ℓ) {I : Type}
    [Finite I] {r : I → Type} [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)]
    {R : ∀ i : I, GalRep ℓ D.E (r i)},
    (∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R i)) →
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ξ : D.Twist := τ.powTwist j
      IsAuxTwist (badPlaces D ℓ) ξ.Q ξ.invAvatar (twistError ℓ D) ∧
      (∀ i : I, ∃ γ : AbsGal D,
        HasDivisibleSelmerLengthLe ξ.invAvatar (R i) ξ.Q γ (twistError ℓ D)) ∧
      ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ellVal (ι.ιℓ (p.ratio ξ s)) ≤ twistError ℓ D
  /-- **Ribet's method**: short twisted Selmer groups of main summands bound projection
  denominators (G1, G2). -/
  ribet : ∀ {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ) (ϑ : D.Twist),
    IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D) →
    ∀ {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
      {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV},
      Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y} →
        DenominatorLe ι.ιℓ O E Z (clearingBound D ℓ * Real.log ℓ)
  /-- **Odd class groups** of abelian CM fields with Tate-twisted coefficients are uniformly
  bounded (the constant inside `clearingBound`). -/
  oddClasses : ∀ (N t : ℕ) [NeZero N] (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] [Algebra E Ω],
    (∀ x : E, algebraMap E Ω x ∈ cycloField N) → ∃ X : ℕ, OddClassSpec N t E X

end New
