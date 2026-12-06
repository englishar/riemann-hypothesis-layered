module

public import Strip.Lib.DiscreteSeries.Character.FormalDegree
public import Strip.New.Strip.KZMultiplicity
public import Strip.New.Strip.Prelude

set_option autoImplicit false

/-!
# (CH): Harish-Chandra's character formula as a multiplicity series

For a parameter `l` of gap `500 N³ + 10 N⁵` and a straightening `s`, `ν` of exponents
(`New.Orbital.IsStraightening`), put `t_l(γ) = s(γ) · m_l(ν γ)`, with
`m_l(μ) = finrank (l.kHighestSpace μ)` the dimension of the `K`-highest vectors of weight `μ` in
`M(l) = U(𝔤) c_λ` (Lemma M). Then, coefficientwise,

  **(CH)** `D₀^{N'} · alt_ε(x^{κ_l}) = D₀^{N'+1} · t_l`,

with `D₀ = (-l).rootProd Ne`, `N' = 4 N²`, `κ_l = numeratorExponent l`
(`New.Orbital.coeff_pow_mul_alternant_eq_multSeries`).

The proof: `exists_laurent_orbital_integral_coeff` (MultiplicityOrbitalIntegral) gives an orbital
Laurent polynomial `P` with `P = D₀^{N'+1} · (s · m)` coefficientwise, where `m γ = deg ∫ R_{ν γ}`;
`formalDegree_mul_kTypeNormSq_and_eq_of_isOrbitalLaurent` (FormalDegree) identifies `P` with
`D₀^{N'} · alt_ε(x^{κ_l})`; and `exists_kType_multiplicity_eq_finrank` identifies `m γ` with the
dimension of the `K`-highest space.
-/

@[expose] public section

noncomputable section

namespace New.Orbital

open Fintype AddMonoidAlgebra MeasureTheory
open scoped ComplexConjugate

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- `t_l(γ) = s(γ) · m_l(ν γ)`, the multiplicity series of `l` for the straightening `s`, `ν`. -/
def multSeries (l : HCParam ε) (s : (n → ℤ) → ℤ) (ν : (n → ℤ) → n → ℤ) (γ : n → ℤ) : ℂ :=
  s γ * Module.finrank ℂ (l.kHighestSpace (ν γ))

/-- **(CH)**: `D₀^{N'} · alt_ε(x^{κ_l})` has coefficient `∑_β (D₀^{N'+1})_β · t_l(γ - β)` at `γ`. -/
theorem coeff_pow_mul_alternant_eq_multSeries [Nonempty n] {l : HCParam ε}
    (hg : l.HasLargeGap (10 * card n ^ 5)) {s : (n → ℤ) → ℤ} {ν : (n → ℤ) → n → ℤ}
    (hs : IsStraightening l s ν) (γ : n → ℤ) :
    ((-l).rootProd Ne ^ (4 * card n ^ 2) * alternant ε (numeratorExponent l)).coeff γ =
      ((-l).rootProd Ne ^ (4 * card n ^ 2 + 1)).coeff.sum
        fun (β : n → ℤ) (c : ℂ) ↦ c * multSeries l s ν (-β + γ) := by
  obtain ⟨P, m, hP, hcoeff, hm⟩ := exists_laurent_orbital_integral_coeff l hg hs
  obtain ⟨-, rfl⟩ := formalDegree_mul_kTypeNormSq_and_eq_of_isOrbitalLaurent hg hP
  have hmult (μ : n → ℤ) : m μ = Module.finrank ℂ (l.kHighestSpace (ν μ)) := by
    have := hg
    obtain ⟨-, h, -, -⟩ := exists_kType_multiplicity_eq_finrank (A := 10 * card n ^ 5)
      (hs.isKDominant μ)
    exact_mod_cast (hm μ).symm.trans h
  rw [hcoeff γ]
  simp only [multSeries, hmult]

end New.Orbital
