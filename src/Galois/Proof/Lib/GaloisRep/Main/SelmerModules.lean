module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Galois.Proof.Lib.General.Algebra.FittingIdealsAndLengths
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
import Strip.Lib.Adelic.Adeles.LocalFactors
public import Strip.Lib.ClassField.Global.AlbertBrauerHasseNoether
public import Galois.Proof.Lib.ClassField.Cohomology.KummerCyclicClasses
public import Galois.Interface.Lib.ClassField.Local.ArtinMap
public import Galois.Proof.Lib.ClassField.Places.DecompositionCompletion
public import Galois.Interface.Lib.GaloisRep.Main.SelmerModules
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs

/-! # `Galois.Interface.Lib.GaloisRep.Main.SelmerModules`: `Galois.Proof` part

The `Galois.Proof`-layer declarations of `Galois.Interface.Lib.GaloisRep.Main.SelmerModules`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.Lib.GaloisRep.Main.SelmerModules` for the overview. -/

@[expose] public section

noncomputable section

namespace New

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {C : Type*} [CommMonoid C]

/-! ### Places and complex conjugation -/

/-- Only finitely many places of `E` divide the prime `ℓ`. -/
instance instFintypeElemFinPlacePlacesDividing : Fintype (placesDividing E ℓ) := (finite_natCast_mem ℓ).fintype

end New

namespace New.Selmer

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] (Λ : Type) [CommRing Λ] [Algebra ℤ_[ℓ] Λ] (e ν : ℕ)

/-! ### Tate twists and the odd part of Ш -/

/-- `z` lies in `shaOdd ℓ E Λ e ν` exactly when `z` vanishes on `shaLocalSet ℓ E e`, `z` is odd
under `conjGal` if `e ≠ 0`, and `z` lies in the Selmer module of `Λ(-e)` unramified outside the
places above `ℓ`, with no further relations. Here `shaLocalSet` holds the local elements above `ℓ`,
`conjGal g = c g c` for complex conjugation `c`, and `QuotSpan a` is the quotient by `a`. -/
lemma mem_shaOdd {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] {Λ : Type} [CommRing Λ] [Algebra ℤ_[ℓ] Λ] {e ν : ℕ}
    {z : Gal(Ω/E) → Unit → QuotSpan (ℓ ^ ν : Λ)} :
    z ∈ shaOdd ℓ E Λ e ν ↔
      (∀ g ∈ shaLocalSet ℓ E e, z g = 0) ∧
      (e ≠ 0 → ∀ g : Gal(Ω/E), z (conjGal g) = -z g) ∧
      z ∈ selmerModule (tateTwist ℓ E Λ e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ ν : Λ)) :=
  Iff.rfl

end New.Selmer

namespace New.OddPart

/-!
## Locally constant cocycles and the components for `Υ = cyc ^ e * ψ`

* `New.OddPart.inertiaOff N l T`: inertia over `ℚ(μ_N)` at the places above neither `l` nor a prime
  of `T`.
-/

section

variable {O : Type*} [CommRing O] {N : ℕ} (l e : ℕ) [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  (ψ : DirichletCharacter O N)

/-- The character Υ = cyc^e·ψ of Gal(ℚ̄/ℚ) with values in O^×, for a prime `l`, a `ℤ_l`-algebra `O`
and a Dirichlet character `ψ` modulo `N` with values in `O`: cyc is the l-adic cyclotomic
character, and ψ is read through the action on N-th roots of unity. -/
def _root_.New.cyclotomicPowDirichlet : Gal(Ω/ℚ) →* Oˣ :=
  cyclotomicCharIn (Γ := Gal(Ω/ℚ)) O Ω l ^ e * ψ.toUnitHom.comp (cyclotomicCharMod Ω N)

/-- The O-module of locally constant maps x : Gal(Ω/ℚ) → B with x(gh) = x(g) + χ(g)x(h) (cocycles
for the character χ) that vanish on the set s. -/
def vanishingCocycles (χ : Gal(Ω/ℚ) →* Oˣ) (B : Type*) [AddCommGroup B] [Module O B]
    (s : Set Gal(Ω/ℚ)) : Submodule O (Gal(Ω/ℚ) → B) :=
  locConst B ⊓
    { carrier := {x : Gal(Ω/ℚ) → B |
        (∀ g h : Gal(Ω/ℚ), x (g * h) = x g + (χ g).val • x h) ∧ ∀ g ∈ s, x g = 0}
      add_mem' := by simp_all [add_add_add_comm]
      zero_mem' := by simp
      smul_mem' := by simp_all [smul_comm (χ _).val] }

/-- The elements of Gal(Ω/ℚ(μ_N)) lying in the inertia group of some place above neither l nor
any prime of T. -/
def inertiaOff (N l : ℕ) [NeZero N] (T : Finset Nat.Primes) : Set Gal(Ω/ℚ) :=
  {g : Gal(Ω/ℚ) | ∃ A : ClosurePlace,
    (g ∈ cycloGalGroup N ∧ A.valuation l = 1 ∧ g ∈ inertiaGroup Gal(Ω/ℚ) A) ∧
    ∀ r ∈ T, ¬A.valuation (r : Ω) < 1}

/-- The component attached to the character `Υ = cyc ^ e * ψ` (`New.cyclotomicPowDirichlet l e ψ`).
It consists of the locally constant cocycles for `Υ⁻¹` on the absolute Galois group of `ℚ`, with
values in `O / l ^ ν`. They vanish at `New.cmConj` and at the elements of `New.cycloGalGroup N` that
lie in an inertia group at a place prime to `l` or in `New.Selmer.shaLocalSet l ℚ 1`. -/
abbrev component (ν : ℕ) : Submodule O (Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)) :=
  vanishingCocycles (cyclotomicPowDirichlet l e ψ)⁻¹ (QuotSpan (l ^ ν : O))
    (insert cmConj
      (cycloGalGroup N ∩ (inertiaAbove (placesDividing ℚ l)ᶜ ∪ Selmer.shaLocalSet l ℚ 1)))

end

/-!
## Places of ℚ̄ above a rational prime

Places are valuation subrings `B`, and `B.valuation q < 1` says that `B` lies above `q`.
-/

section LocalBasics

/-- The action of `Gal(Ω/ℚ)` on `Ω^×`, written additively. -/
noncomputable abbrev galUnitsRep : Representation ℤ Gal(Ω/ℚ) (DiscreteUnits Ω) := unitsRep

/-- The principal units of the valuation subring B of ℚ̄ (elements congruent to 1 modulo its
maximal ideal), as a subgroup of ℚ̄^× written additively. -/
noncomputable def principalUnits (B : ClosurePlace) : AddSubgroup (DiscreteUnits Ω) :=
  B.principalUnitGroup.toAddSubgroup

/-- Let `B` be a place of `Ω` above the prime `q`, that is, `q` is not a unit at `B`. Then `B` lies
over a finite place `v` of `ℚ` (`IsPlaceOver B v`) of norm `v.q = q`, and `q`, written
`DiscreteUnits.ofNeZero q _` in the additive group `Ωˣ`, has order one at `B`, for the order
`ordRat ℚ B` normalised on `ℚ`. -/
lemma exists_isPlaceOver_prime {q : ℕ} {B : ClosurePlace} [Fact q.Prime]
    (hq_nonunit : B.valuation (q : Ω) < 1) :
    ∃ v : FinPlace ℚ,
      IsPlaceOver B v ∧ v.q = q ∧ ordRat ℚ B (DiscreteUnits.ofNeZero q NeZero.out) = 1 := by
  obtain ⟨v, ⟨hv_norm, -⟩, hv_unif, hv_over⟩ := exists_rat_place_of_prime (Fact.out : q.Prime)
  refine ⟨v, hv_over B hq_nonunit, hv_norm, ?_⟩
  -- On `ℚ` the order is minus the logarithm of the `v`-adic valuation, which is `exp (-1)` at `q`.
  have h_ofBase : DiscreteUnits.ofNeZero (q : Ω) NeZero.out =
      DiscreteUnits.ofBase Gal(Ω/ℚ) Ω (Additive.ofMul (Units.mk0 (q : ℚ) NeZero.out)) :=
    Additive.toMul.injective (Units.ext (by simp))
  rw [h_ofBase, (hv_over B hq_nonunit).ordRat_ofBase, Units.val_mk0, hv_unif, WithZero.log_exp]
  norm_num

/-- Let `B` be a place of `Ω` above the prime `q` (`q` is not a unit at `B`), and let
`q ≡ 1` mod `m`. Then the decomposition group of `B` in `Gal(Ω/ℚ)` fixes the `m`-th roots of unity:
it lies in `cycloGalGroup m`, the kernel of the cyclotomic character modulo `m`. -/
lemma decompGroup_le_cycloGalGroup {q m : ℕ} [NeZero m] {B : ClosurePlace} [Fact q.Prime]
    (hq_nonunit : B.valuation (q : Ω) < 1) (hq_modEq : q ≡ 1 [MOD m]) :
    decompGroup Gal(Ω/ℚ) B ≤ cycloGalGroup m := by
  -- The decomposition group is generated topologically by inertia and a Frobenius; the open
  -- subgroup `cycloGalGroup m` contains both, since `m` is a unit at `B` and `q ≡ 1` mod `m`.
  obtain ⟨v, hB_over, rfl, -⟩ := exists_isPlaceOver_prime hq_nonunit
  have hm_unit : B.valuation (m : Ω) = 1 :=
    Nat.Coprime.valuation_eq_one (hq_modEq.gcd_eq.trans (Nat.gcd_one_left m)) hq_nonunit
  obtain ⟨frob, hfrob⟩ : ∃ frob : Gal(Ω/ℚ), IsFrob B v.q frob := hB_over.exists_isFrob Gal(Ω/ℚ)
  have h_inertia_le : inertiaGroup Gal(Ω/ℚ) B ≤ cycloGalGroup m :=
    fun σ hσ ↦ cyclotomicCharMod_eq_one_of_mem_inertiaGroup hσ hm_unit
  exact hB_over.decompGroup_le hfrob Fact.out h_inertia_le
    ((hfrob.mem_ker_cyclotomicCharMod_iff hm_unit).mpr hq_modEq)

end LocalBasics

end New.OddPart

end
