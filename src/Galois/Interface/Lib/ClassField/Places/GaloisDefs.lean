module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.Valuation.ValuationSubring
public import Comparison.Lib.Speed
public import Strip.Lib.ClassField.Places.GaloisDefs

/-! # `Strip.Lib.ClassField.Places.GaloisDefs`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Places.GaloisDefs`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Places.GaloisDefs` for the overview. -/

@[expose] public section

noncomputable section

open NumberField Pointwise MulAction Units MulSemiringAction ValuationSubring SetLike

namespace New

variable (O : Type*) {Γ : Type*} {K Ω : outParam Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]
  {A : ValuationSubring Ω} {q : ℕ} {σ τ g : Γ}
  {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω']
  {φ : Γ' → Γ} {j : Ω →+* Ω'} {A' : ValuationSubring Ω'} {q' : ℕ}

/-! ### The calculus of Frobenius elements -/

variable (Ω)

/-- The `l`-adic cyclotomic character Γ → ℤ_l^× of a group Γ acting on the field Ω by ring
automorphisms. -/
def cyclotomicChar : Γ →* ℤ_[l]ˣ := (cyclotomicCharacter Ω l).comp (toRingAut Γ Ω)

/-- The `l`-adic cyclotomic character of Γ composed with ℤ_l^× → O^×, for a commutative
ℤ_l-algebra O. -/
abbrev cyclotomicCharIn : Γ →* Oˣ := (map (algebraMap ℤ_[l] O).toMonoidHom).comp
  (cyclotomicChar (Γ := Γ) Ω l)

end New

end
