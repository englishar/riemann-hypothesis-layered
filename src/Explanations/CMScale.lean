import Strip.New.Derivatives.Vacuum.IntegralVacuum

/-!
# What the strip reads from the Chowla–Selberg formula

This file is not part of the proof: nothing in the proof imports it. It backs one remark of `ABC.md`
(Principle U, "Weaker than the textbook"): the strip uses the formula of Chowla and Selberg
(`New.CMLattice.chowla_selberg`) only in a one-sided form.

The formula enters through the number `chowlaSelbergUnit` (`TightFrames.lean`) and its two
properties:
* it is a unit at every `p`-adic place (`New.Parameters.norm_iota_chowlaSelbergUnit`);
* for every automorphism `σ` of `ℂ` over `K`, the area of the conjugate lattice times
  `‖σ chowlaSelbergUnit‖²` is one and the same number (`area_mul_norm_chowlaSelbergUnit_sq`).

From the second, every conjugate scale `σ periodFactor / Ω * areaScale` has squared norm exactly
`Ω⁻¹ = (bigOmega P s)⁻¹` (`New.Parameters.norm_gal_periodFactor_div_mul_areaScale_sq`). The strip
reads that equality only as `≤` (`New.Parameters.IsJetConjugation.norm_scale_sq_le`, used in
`norm_jet_translate_le`). It reads the first property through `norm_iota_periodFactor_eq_one`,
which keeps the jet scale `p`-integral at primes not dividing `q₁`, so the divisibility of the theta
series at non-split primes passes to the scaled jets (`exists_hasNormalForm_jetSeries`,
`Divisibility.lean`). After that, `bigOmega` itself is used only through the bounds `0 < Ω ≤ 1`
and `b²⁰ ≤ M / Ω ≤ b²³` (`Sizes.lean`); its exact value `exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`
serves only to prove them.

## Main result

* `New.Parameters.cmScale_strip_input`: the two facts above, in the one-sided form the strip reads.

## Scope

* The Galois layer reads the equality, not just `≤`: the sizes of Hecke L-value ratios
  (`New.Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul`) are computed through the same
  scale, raised to the jet degree. So the same CM size enters both halves of the proof.
* This is a statement of what is used, checked by reading the uses named above; it does not show
  that a one-sided input would suffice for the whole proof.
-/

namespace New.Parameters

/-- **What the strip reads from Chowla–Selberg.** The number `chowlaSelbergUnit` is a unit at every
`p`-adic place, and for every automorphism `σ` of `ℂ` over `K` and every period `Ω` of the
conjugate lattice, the conjugate scale `σ periodFactor / Ω * areaScale` has squared norm at most
`(bigOmega P s)⁻¹`. -/
theorem cmScale_strip_input (P : Parameters) (s : ℕ) :
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ P.chowlaSelbergUnit‖ = 1) ∧
    ∀ (σ : Gal(ℂ/K P)) (Ω : ℂˣ),
      (P.cmCurve.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √P.d / 2 →
      ‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2 ≤ (P.bigOmega s)⁻¹ :=
  ⟨fun p _ _ ↦ P.norm_iota_chowlaSelbergUnit p,
    fun _ _ h_area ↦ (P.norm_gal_periodFactor_div_mul_areaScale_sq s h_area).le⟩

end New.Parameters
