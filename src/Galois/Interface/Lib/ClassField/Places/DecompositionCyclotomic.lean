module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.RingTheory.RootsOfUnity.Basic
public import Strip.Lib.ClassField.Places.ProfiniteGalois
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
public import Strip.Lib.ClassField.Places.DecompositionCyclotomic

/-! # `Strip.Lib.ClassField.Places.DecompositionCyclotomic`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Places.DecompositionCyclotomic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Places.DecompositionCyclotomic` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Function NeZero ZMod HasEnoughRootsOfUnity PadicInt Units rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

variable (l)

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

/-- Let `Γ`, `Γ'` act on algebraically closed fields `Ω`, `Ω'` of characteristic `0`, let `g ∈ Γ`,
`g' ∈ Γ'` and let `N` be a non-zero natural number. If the ring homomorphism `j : Ω → Ω'`
intertwines `g` and `g'` (`h_comm`), the characters modulo `N` agree at `g` and `g'`. -/
lemma cyclotomicCharMod_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicCharMod Ω N g = cyclotomicCharMod Ω' N g' := by
  -- If `ζ` is an `N`-th root of unity then so is `j ζ`, and `j (g • ζ) = g' • j ζ` is `j ζ` raised
  -- to the exponent given by `g'`.
  have h_val_eq : (cyclotomicCharMod Ω N g : ZMod N) =
      (cyclotomicCharMod Ω' N g' : ZMod N).val := by
    refine cyclotomicCharMod_eq_iff.mpr fun ζ hζ ↦ j.injective ?_
    have hζ' : j ζ ^ N = 1 := by rw [← map_pow, hζ, map_one]
    rw [h_comm, smul_eq_pow_cyclotomicCharMod (N := N) g' hζ', map_pow]
  exact ext (h_val_eq.trans (ZMod.natCast_zmod_val _))

variable [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

open IntermediateField Subgroup MonoidHom IsCyclotomicExtension

variable (Ω N)

/-! ### Roots of unity and the cyclotomic field -/

/-- The value of `rootPowHom Ω N` at `1` is a primitive `N`-th root of unity. -/
lemma isPrimitiveRoot_rootPowHom_one : IsPrimitiveRoot ((rootPowHom Ω N).val 1).toMul N := by
  obtain ⟨h_inj, -⟩ := (rootPowHom Ω N).property
  exact IsPrimitiveRoot.iff_orderOf.mpr ((addOrderOf_injective _ h_inj 1).trans (by simp))

end New

end
