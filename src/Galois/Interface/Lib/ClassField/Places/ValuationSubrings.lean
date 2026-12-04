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
public import Galois.Interface.Lib.General.Algebra.AdicCompletion
public import Strip.Lib.ClassField.Cohomology.ContinuousCocycles
import Strip.Lib.ClassField.Places.ProfiniteGalois
public import Strip.Lib.ClassField.Places.ValuationSubrings

/-! # `Strip.Lib.ClassField.Places.ValuationSubrings`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Places.ValuationSubrings`, split out of it in the layered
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

/-- When `A` lies over `v`, `A n = 1` holds for a natural number `n` if and
only if `(n : 𝓞 K) ∉ v.asIdeal`. -/
lemma valuation_natCast_eq_one_iff (h : IsPlaceOver A v) {n : ℕ} : A n = 1 ↔ ↑n ∉ v.asIdeal := by
  simp [← h n, le_antisymm_iff]

end IsPlaceOver

end New

end Places

end
