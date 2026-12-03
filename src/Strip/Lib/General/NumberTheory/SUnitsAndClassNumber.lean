module

import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
import TauCeti.NumberTheory.NumberField.Units.SUnit.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.House
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField

/-! # `Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.General.NumberTheory.SUnitsAndClassNumber` for the overview. -/

@[expose] public section

open NumberField

/-! ## Principal powers of ideals of a ring of integers -/

/-- For every ideal `I` of the ring of integers of a number field, some power `I ^ n` with
`n ≠ 0` is principal. -/
lemma New.exists_ideal_pow_eq_span_singleton {F : Type*} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) : ∃ n ≠ (0 : ℕ), ∃ y : 𝓞 F, I ^ n = Ideal.span {y} :=
  ⟨Nat.card (ClassGroup (𝓞 F)), Nat.card_pos.ne',
    I.isPrincipal_pow_natCard_classGroup.principal⟩

/-!
## The ring of integers of an imaginary quadratic field in ℂ

The ring `New.quadInt d` (the integers of K = ℚ(√−d), inside ℂ) contains
ω = `New.quadGen d` = (1 + i√d)/2 and is stable under complex conjugation; ω + ω̄ = 1. For
membership in `quadInt d`, d is assumed to be a prime ≡ 7 mod 8 (`New.PrimeSevenModEight`).
-/

namespace New

lemma conj_quadGen {d : ℕ} : starRingEnd ℂ (quadGen d) = 1 - quadGen d := by
  simp [quadGen, map_ofNat]
  ring

variable {d : ℕ} [PrimeSevenModEight d]

/-- For a prime d ≡ 7 mod 8, ω = (1 + i√d)/2 lies in the image of the ring of integers of ℚ(√−d)
in ℂ: it is the image of the algebraic integer `New.QuadField.betaK d` of ℚ(√−d). -/
lemma CMLattice.quadGen_mem_quadInt : quadGen d ∈ quadInt d := ⟨QuadField.betaK d, rfl⟩

/-- For a prime d ≡ 7 mod 8 (`PrimeSevenModEight d`), the image `quadInt d` in ℂ of the ring of
integers of ℚ(√−d) is stable under complex conjugation. -/
lemma conj_mem_quadInt {x : ℂ} (hx : x ∈ quadInt d) : starRingEnd ℂ x ∈ quadInt d := by
  obtain ⟨a, rfl⟩ := hx
  -- the embedding into ℂ takes `star` to complex conjugation
  exact ⟨star a, by aesop⟩

end New

/-! ## Nonzero algebraic integers are large at some infinite place -/

/-- Let `x` be an algebraic integer in a number field `E`, each infinite place `v` of which comes
with a chosen complex embedding `Φ v` inducing it (`PlaceEmbedding E`). If `‖Φ v x‖ < 1` for every
infinite place `v`, then `x = 0`. -/
lemma New.eq_zero_of_forall_norm_lt_one {E : Type*} [Field E] [NumberField E] [PlaceEmbedding E]
    {x : E} (hx_int : IsIntegral ℤ x) (h_small : ∀ v : InfinitePlace E, ‖Φ v x‖ < 1) : x = 0 := by
  have h_embedding (σ : E →+* ℂ) : ‖σ x‖ < 1 := by
    simpa only [PlaceEmbedding.norm_mk_eq σ x] using h_small (.mk σ)
  have h_house : house x < 1 := by simpa [house, pi_norm_lt_iff] using h_embedding
  exact by_contra fun hx ↦ (one_le_house_of_isIntegral hx_int hx).not_gt h_house
