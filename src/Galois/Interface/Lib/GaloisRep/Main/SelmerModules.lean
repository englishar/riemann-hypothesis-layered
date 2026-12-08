module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Strip.Lib.ClassField.Local.ArtinMap
import Strip.Lib.Adelic.Adeles.LocalFactors
public import Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether -- shake: keep (needed public by an exposed definition)
public import Galois.Interface.Lib.ClassField.Local.ArtinMap
public import Galois.Interface.Lib.ClassField.Global.AlbertBrauerHasseNoether
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs
public import Galois.Interface.Lib.General.Algebra.FittingIdealsAndLengths

/-!
# Selmer modules, Tate twists, components of cocycles and places above a prime

`E` is a CM field and `Ω ⊇ E` is an algebraic closure of `ℚ`. The class `New.CMFieldWithRoot5040`
bundles these hypotheses on `E` with a primitive root of unity of order `5040`. Linear conditions on
functions `Gal(Ω/E) → n → B` are sets of relations, and `New.obeying R B` is the module of functions
that obey all of `R`. Over `ℚ` we define modules of cocycles for the inverses of characters
`Υ = cyc ^ e * ψ`, into which Selmer groups over cyclotomic fields decompose, and we prove basic
facts on places of `Ω` above a rational prime for use with Gauss sums.

## Main definitions and results

* `New.IsFromU1`: Galois characters that come from idele class characters through `x ↦ x / x̄`.
* `New.selmerModule`: locally constant cocycles, unramified outside `S`, that obey the relations
  `L`.
* `New.Selmer.tateTwist`, `New.Selmer.shaOdd`: the Tate twist `Λ(-e)` and a module of cocycles that
  for `e ≠ 0` describes the odd part of `Ш¹`.
* `New.cyclotomicPowDirichlet l e ψ`: the character of `Gal(Ω/ℚ)` with values in `Oˣ` that is the
  `e`-th power of the `l`-adic cyclotomic character times the Dirichlet character `ψ` modulo `N`.
  The latter is read through the action on `N`-th roots of unity.
* `New.OddPart.component l e ψ ν`: the component for `Υ = cyc ^ e * ψ`, with values in `O / l ^ ν`.

Notions from other files:
* `New.cyclotomicChar`, `New.cyclotomicCharIn Λ`: the `ℓ`-adic cyclotomic character `cyc`, with
  values in `ℤ_[ℓ]ˣ` and in `Λˣ`.
* `New.cycloGalGroup`: The subgroup of Gal(ℚ̄/ℚ) fixing all N-th roots of unity: the absolute Galois
  group of ℚ(ζ_N).
* `New.IsPlaceOver`: The valuation subring A of Ω lies over the prime w of E: an integer of E is in
  the maximal ideal of A exactly when it lies in w.
* `Set.conjClosure`: The set S ∪ S̄ of the finite places in S and their complex conjugates.

## Relation to the literature

Known; see `Galois.Proof.Lib.Cyclotomic.OddSha`, `Strip.Lib.ClassField.Global.CMSplittingCharacters`,
`Galois.Proof.Lib.Cyclotomic.Kolyvagin.ReciprocityComponentBounds`,
`Lib.ClassField.GaloisCohomology.KummerCyclicClasses` and `Strip.Lib.ClassField.Places.LocalFields` for
sources.
-/

@[expose] public section

noncomputable section

/-!
## Selmer modules, Tate twists and the odd part of Ш

* `New.cmConj`, `New.conjGal`: a chosen complex conjugation `c` and the map `g ↦ c g c`.
-/

namespace New

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C : Type*} [CommMonoid C]

/-- `E` is a CM number field with an embedding into the algebraic closure `Ω` of `ℚ`, and it
contains a primitive root of unity of order `7! = 5040` (`HasEnoughRootsOfUnity E 5040`). -/
class CMFieldWithRoot5040 (E : Type*) [Field E] extends EmbeddedNumberField E,
  NumberField.IsCMField E, HasEnoughRootsOfUnity E 5040

/-! ### Places and complex conjugation -/

/-- A chosen complex conjugation `c` in Gal(Ω/ℚ). -/
def cmConj : Gal(Ω/ℚ) := (exists_isComplexConj Gal(Ω/ℚ) Rat.isReal_infinitePlace).choose

/-- Here `Ω` is the fixed algebraic closure of ℚ into which `E` is embedded, and `cmConj` is the
chosen element of Gal(Ω/ℚ). The lemma says `cmConj` is a complex conjugation: for some embedding
`j : Ω → ℂ`, `j (cmConj x)` is the complex conjugate of `j x` for all `x`. -/
lemma isComplexConj_cmConj : IsComplexConj cmConj :=
  (exists_isComplexConj Gal(Ω/ℚ) Rat.isReal_infinitePlace).choose_spec

/-- For a natural number N, the set of finite places of E whose prime ideal contains N. -/
def placesDividing (N : ℕ) : Set (FinPlace E) := {v : FinPlace E | ↑N ∈ v.asIdeal}

variable {E} {G O O' n : Type _} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Monoid G]

/-- The chosen complex conjugation `cmConj` of `Ω` is an involution. -/
@[simp]
lemma cmConj_cmConj (x : Ω) : cmConj (cmConj x) = x := by
  rw [← AlgEquiv.mul_apply, isComplexConj_cmConj.mul_self, AlgEquiv.one_apply]

/-- On the CM field `E ⊆ Ω`, the chosen complex conjugation `cmConj` of `Ω` restricts to the complex
conjugation `star` of `E`. -/
@[simp]
lemma cmConj_algebraMap (x : E) : cmConj (algebraMap E Ω x) = algebraMap E Ω (star x) := by
  -- Compare both sides under a complex embedding `j` that turns `cmConj` into complex conjugation.
  obtain ⟨j, hj⟩ : ∃ j : Ω →+* ℂ, ∀ y : Ω, j (cmConj y) = star (j y) := isComplexConj_cmConj
  have h_star : j (algebraMap E Ω (star x)) = star (j (algebraMap E Ω x)) :=
    map_star_complex (j.comp (algebraMap E Ω)) x
  exact j.injective (by rw [hj, h_star])

/-- The endomorphism `g ↦ c g c` of `Gal(Ω/E)`, where `c` is the chosen complex conjugation
`New.cmConj`. -/
def conjGal : Gal(Ω/E) →* Gal(Ω/E) :=
  MonoidHom.mk'
    (fun g ↦
      { cmConj * g.restrictScalars ℚ * cmConj with
        map_smul' := fun r a ↦ by simp [Algebra.smul_def] })
    (by aesop)

/-! ### Characters that come from the norm-one torus -/

/-- The Galois character `χ` comes from the norm-one torus: `χ(Art x) = η(x / x̄)` for an idele
class character `η` of modulus `I` that is trivial on the local components at `S ∪ S̄`. Here `S`
and `I` are sets of finite places of `E`, `S ∪ S̄` is `Set.conjClosure S`, `x̄` is `star x` and
`Art` is the Artin map `New.artinMap`. -/
structure IsFromU1 (S I : Set (FinPlace E)) (χ : Gal(Ω/E) →* C) where
  /-- `χ` is locally constant. -/
  isLocallyConstant : IsLocallyConstant χ
  /-- `χ(Art x) = η(x / x̄)` for a character `η` of the finite ideles that is trivial on `Eˣ` and on
  the ideles that are units off `S ∪ S̄` and `≡ 1` at the places of `I` off `S ∪ S̄`. -/
  exists_ideleChar : ∃ η : (𝔸f E)ˣ →* C,
    (∀ x : Eˣ, η (principalIdele x) = 1) ∧
    (∀ a ∈ idelesUnitOff (Set.conjClosure S),
      (∀ w ∈ I \ S.conjClosure, Valued.v ((ideleAt w a).val - 1) < 1) → η a = 1) ∧
    ∀ (x : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) x = g → χ g = η (x / star x)

/-! ### Twists and Selmer modules -/

/-- Given a ring map e:O→O', a character ψ:G→O' and a matrix representation ρ over O, the
representation g ↦ ψ(g)·e(ρ(g)) over O'. -/
def twistRep (e : O →+* O') (ψ : G →* O') (ρ : G →* Matrix n n O) : G →* Matrix n n O' :=
  smulMonoidHom.comp (ψ.prod (e.mapMatrix.toMonoidHom.comp ρ))

variable (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]

/-- The O-submodule of functions from a topological space G to an O-module B consisting of the
locally constant functions. -/
def locConst [TopologicalSpace G] : Submodule O (G → B) where
  carrier := {f | IsLocallyConstant f}
  add_mem' hf hg := hf.add hg
  zero_mem' := IsLocallyConstant.const 0
  smul_mem' c _ hf := hf.comp fun b ↦ c • b

/-- The Selmer module: locally constant cocycles for ρ with values in B^n, unramified outside S
(zero on the inertia groups above the other places) and obeying the relations L. -/
def selmerModule : Submodule O (Gal(Ω/E) → n → B) :=
  obeying (cocycleRelations ρ ∪ (fun g ↦ Finsupp.single g 1) '' inertiaAbove Sᶜ ∪ L) B ⊓
    locConst (n → B)

end New

namespace New.Selmer

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] (Λ : Type) [CommRing Λ] [Algebra ℤ_[ℓ] Λ] (e ν : ℕ)

/-! ### Tate twists and the odd part of Ш -/

/-- The inverse of the ℓ-adic cyclotomic character of Gal(Ω/E), with values in the ℤ_ℓ-algebra
Λ. -/
def cyclotomicInv : Gal(Ω/E) →* Λ :=
  (Units.coeHom Λ).comp (cyclotomicCharIn (Γ := Gal(Ω/E)) Λ Ω ℓ)⁻¹

/-- The rank-one representation `Λ(-e)`: the `e`-th power of the inverse cyclotomic character
`cyclotomicInv`, written as `1 × 1` matrices (indexed by `Unit`). -/
def tateTwist : Gal(Ω/E) →* Matrix Unit Unit Λ :=
  (Matrix.scalar Unit).toMonoidHom.comp (cyclotomicInv ℓ E Λ ^ e)

/-- The elements of `Gal(Ω/E)` on which the local condition above `ℓ` is imposed. For `e = 0` they
form the union of the inertia groups at the places `A` of `Ω` above `ℓ`. For `e ≠ 0` they are the
elements of the decomposition groups at these places with trivial cyclotomic character. -/
def shaLocalSet : Set Gal(Ω/E) :=
  {g : Gal(Ω/E) | ∃ A : ClosurePlace, A.valuation ℓ < 1 ∧
    if e = 0 then g ∈ inertiaGroup Gal(Ω/E) A
    else g ∈ decompGroup Gal(Ω/E) A ∧ cyclotomicChar Ω ℓ g = 1}

/-- The module that for `e ≠ 0` describes the odd part of `Ш¹(E, Λ/ℓ^ν(-e))`: the functions `z` on
`Gal(Ω/E)` (with values vectors of length one) such that `z` vanishes on `shaLocalSet ℓ E e`, `z`
is odd under `conjGal` if `e ≠ 0`, and `z` is a continuous cocycle for `Λ(-e)` unramified outside
`ℓ`. For `e = 0` these are the continuous homomorphisms that are unramified everywhere. -/
def shaOdd : Submodule Λ (Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : Λ)) where
  carrier := {z : Gal(Ω/E) → Unit → QuotSpan ((ℓ : Λ) ^ ν) | (∀ g ∈ shaLocalSet ℓ E e, z g = 0) ∧
    (e ≠ 0 → ∀ g : Gal(Ω/E), z (conjGal g) = -z g) ∧
    z ∈ selmerModule (tateTwist ℓ E Λ e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : Λ))}
  add_mem' := by
    rintro z z' ⟨hz_local, hz_odd, hz_sel⟩ ⟨hz'_local, hz'_odd, hz'_sel⟩
    exact ⟨fun g hg ↦ by simp [hz_local g hg, hz'_local g hg],
      fun he g ↦ by simp [hz_odd he g, hz'_odd he g, add_comm], add_mem hz_sel hz'_sel⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ neg_zero.symm, zero_mem _⟩
  smul_mem' := by
    rintro c z ⟨hz_local, hz_odd, hz_sel⟩
    exact ⟨fun g hg ↦ by simp [hz_local g hg], fun he g ↦ by simp [hz_odd he g],
      Submodule.smul_mem _ c hz_sel⟩

end New.Selmer

end
