module

import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Strip.Lib.Adelic.Adeles.Basic
public import Galois.Discharge.Lib.General.Algebra.AdicCompletion
public import Galois.Discharge.Lib.General.Topology
public import Strip.Lib.ClassField.Cohomology.ContinuousCocycles
import Strip.Lib.ClassField.Places.ProfiniteGalois
public import Galois.Glue.Lib.ClassField.Places.ValuationSubrings

/-! # `Strip.Lib.ClassField.Places.ValuationSubrings`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Places.ValuationSubrings`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Places.ValuationSubrings` for the overview. -/

@[expose] public section

noncomputable section

section Places

open New NumberField IsDedekindDomain.HeightOneSpectrum Pointwise Ideal Cohomology WithZero
  Valuation Nat IsScalarTower RingOfIntegers IsLocalRing Algebra IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

namespace New

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

/-! ### Properties of a valuation subring over a prime -/

/-- An element `g` of `Γ` whose action commutes with `K` carries a place over `v` to a place over
`v`. -/
lemma smul (h : IsPlaceOver A v) [SMulCommClass Γ K Ω] (g : Γ) : IsPlaceOver (g • A) v :=
  fun x ↦ by simpa using (smul_apply_smul_lt_one_iff g).trans (h x)

end IsPlaceOver

variable [NumberField K] [NumberField L]

variable (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

variable [Algebra.IsAlgebraic K Ω] in
/-- For `Ω / K` algebraic, a valuation subring `A` whose valuation is not `1` at some nonzero `x`
lies over a prime of `K`. -/
lemma exists_isPlaceOver_of_val_ne_one {x : Ω} (hx : x ≠ 0) (hx_val : A x ≠ 1) :
    ∃ v : FinPlace K, IsPlaceOver A v := by
  -- The place is the centre of `A`, once that prime is known to be nonzero.
  refine ⟨{ asIdeal := centerPrime K A, isPrime := inferInstance, ne_bot := fun h_cen ↦ ?_ },
    .of_le_centerPrime le_rfl⟩
  -- If the centre is zero, every nonzero integer is a unit of `A`; a valuation trivial on `𝓞 K`
  -- is `1` on nonzero algebraic elements.
  have h_trivial : A.valuation.IsTrivialOn (𝓞 K) := ⟨fun y hy ↦ by
    have hy_unit : IsUnit (⟨algebraMap K Ω y, algebraMap_ringOfIntegers_mem A y⟩ : A) :=
      by_contra fun hy_cen ↦ hy (h_cen.le hy_cen)
    exact (A.valuation_eq_one_iff _).mp hy_unit⟩
  exact transcendental_of_ne_one (𝓞 K) x hx hx_val (IsAlgebraic.isAlgebraic x)

end New

end Places

section PadicEmbedding

open NumberField Valued NormedField Valuation ComplexConjugate IntermediateField Module
  IsDenseInducing NNReal

namespace New

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)

/-! ### The prime induced by an embedding -/

/-- The prime of `E` above `p` induced by the complex embedding `σ` followed by the isomorphism
`ιℓ` from `ℂ` to the algebraic closure of `ℚ_p` that `[PadicIso p]` fixes. -/
abbrev inducedPrime [PadicIso p] (σ : E →+* ℂ) : FinPlace E := placeOfEmb (ιℓ.toRingHom.comp σ)

end New

end PadicEmbedding

end
