module

public import Strip.Lib.ClassField.Global.CMSplittingCharacters
public import Galois.Interface.Lib.ClassField.Global.ArtinMap
public import Galois.Interface.Lib.ClassField.Places.Ideles
public import Galois.Interface.Lib.General.Groups.ProfiniteCharacters
public import Strip.Lib.General.NumberTheory.FrobeniusOrbits
public import Galois.Interface.Lib.General.NumberTheory.PadicLimitsValuation
public import Galois.Interface.New.Congruences.Selmer.AuxiliaryPrimes
public import Galois.Interface.Lib.GaloisRep.Main.SelmerModules

/-! # `Galois.Proof.New.Congruences.FirstOrder.EvenClasses`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.New.Congruences.FirstOrder.EvenClasses`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.New.Congruences.FirstOrder.EvenClasses` for the overview. -/

@[expose] public section

namespace New.Selmer

open PadicInt

variable {ℓ : ℕ} [ThePrime ℓ] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

/-- The `τ j` are tame generators at the places `w j` of `E`, with auxiliary elements `φ j`: each
`w j` is a finite place not above `ℓ`, `φ j` fixes the `ℓ ^ ν`-th roots of unity, and `τ j` is the
chosen generator of tame inertia at some place of the algebraic closure `Ω` over `w j`. -/
def IsTameGeneratorFamily (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) : Prop :=
  ∀ j : J,
    w j ∉ placesDividing E ℓ ∧
    cyclotomicCharMod Ω (ℓ ^ ν) (φ j) = 1 ∧
    ∃ A : ValuationSubring Ω, ∃ h : IsPlaceOver A (w j), h.tameGenerator = τ j

/-- The set of places `Q` is auxiliary for `S` (`New.IsAuxiliary`: its places have prime norm, they
and their conjugates are off `S`, and their conjugates are off `Q`), no place of `Q` lies above `ℓ`,
and `ψ` is anticyclotomic of modulus `Q` (`New.IsFromU1`: it comes from the norm-one torus).
Moreover, for some choice of tame generators `σ P` at places over the `P` in `Q`, the sum of the
`ℓ`-adic valuations of `ψ (σ P) - 1` is at most `c`. -/
def IsAuxTwist (S : Finset (FinPlace E)) (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl ℓ)
    (c : ENNReal) :
    Prop :=
  IsAuxiliary S Q ∧
  IsFromU1 (placesDividing E ℓ) Q ψ ∧
  ∃ σ : Q → Gal(Ω/E), IsTameGeneratorFamily 0 ((↑) : Q → _) σ 1 ∧ ∑ k : Q, ellVal (ψ (σ k) - 1) ≤ c

end New.Selmer
