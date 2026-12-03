module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Algebra.Star.Unitary
public import Strip.Lib.ClassField.Places.Ideles
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import Strip.Lib.General.Groups.ProfiniteCharacters
import Strip.Lib.General.Descent.UnitaryGroups
public import Galois.Glue.Lib.ClassField.HeckeCharacter.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! # `Strip.Lib.ClassField.HeckeCharacter.Basic`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.HeckeCharacter.Basic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.HeckeCharacter.Basic` for the overview. -/

@[expose] public section

noncomputable section

section CharacterExistence

open NumberField Units QuotientGroup Unitary Subgroup Circle CStarRing Function

namespace New

variable {E : Type*} [Field E] [CMType E] {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  (u : unitary (𝔸 E)) {S : Finset (FinPlace E)} {μ ν : AutChar E} {e e' : InfinitePlace E → ℤ}

namespace AutChar

/-! ### Existence and finiteness -/

/-- Let `μ` have weight `e` and tame part `ψ`, and let `u` in `U(1)(𝔸)` have archimedean part 1.
There are `n > 0` and `γ` in `E` with `γ γ̄ = 1` such that (a) `uⁿ γ` is a unit at every finite
place, and (b) `μ(u)ⁿ = ∏_v Φ_v(γ)^{e v}`, with `Φ` the CM type. -/
lemma HasWeight.exists_pow_eq_prod (h : μ.HasWeight e ψ) (hu : (u : 𝔸 E).fst = 1) :
    ∃ n : ℕ, n > 0 ∧ ∃ γ : unitary E,
      -- (a)
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        Valued.v (((u : 𝔸 E).snd ^ n * ((γ : E) : 𝔸f E)) w) = 1) ∧
      -- (b)
      (μ.val u : ℂ) ^ n = ∏ v : InfinitePlace E, Φ v (γ : E) ^ e v := by
  -- Let n be the order of the class group of the level `T` of ψ; then uⁿ = g z with g rational
  -- and z integral and 1 modulo `T`. Take γ = g⁻¹, so that z = uⁿγ.
  set T : Finset (FinPlace E) := h.finite_ramification.toFinset
  let H : Subgroup (unitary (𝔸 E)) := rationalU1 ⊔ integralU1 T
  obtain ⟨g, hg, z, hz, hgz⟩ : ∃ g ∈ rationalU1, ∃ z ∈ integralU1 T, g * z = u ^ H.index :=
    mem_sup.mp (pow_index_mem H u)
  obtain ⟨γ, hγ⟩ := exists_unitary_of_mem_rationalU1 (inv_mem hg)
  have hz_eq : z = g⁻¹ * u ^ H.index := eq_inv_mul_of_mul_eq hgz
  refine ⟨H.index, Nat.pos_of_ne_zero index_ne_zero_of_finite, γ, fun w ↦ ?_, ?_⟩
  · -- z is integral with nonzero reduction at w.
    have hz_int : (z : 𝔸 E).snd ∈ Ô E := snd_mem_Ô_of_mem_integralU1 hz
    have h_val : Valued.v ((z : 𝔸 E).snd w) = 1 := (mem_Ô.mp hz_int w).eq_of_not_lt fun h_lt ↦
      (isUnit_reduceAt_unitary z hz_int w).ne_zero (reduceAt_eq_zero.mpr h_lt)
    have hz_snd : (z : 𝔸 E).snd = (u : 𝔸 E).snd ^ H.index * ((γ : E) : 𝔸f E) := by
      simp [hz_eq, ← hγ, mul_comm]
    rwa [hz_snd] at h_val
  · -- μ(z) is the archimedean monomial, μ(g) = 1, and z and γ have the same archimedean part.
    have h_arch : (μ.val z : ℂ) = ∏ v, (z : 𝔸 E).fst v ^ e v :=
      eq_of_mem_integralU1 (fun w hw ↦ by simpa [T] using hw) h.apply_eq z hz
    have hμ_g : μ.val g = 1 := μ.property _ hg
    have hμ_z : (μ.val z : ℂ) = (μ.val u : ℂ) ^ H.index := by simp [hz_eq, hμ_g]
    have hz_fst (v : InfinitePlace E) : (z : 𝔸 E).fst v = Φ v (γ : E) := by
      simp [hz_eq, ← hγ, hu]
    simp only [← hμ_z, h_arch, hz_fst]

end AutChar

end New

end CharacterExistence

end
