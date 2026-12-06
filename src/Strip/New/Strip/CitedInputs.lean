module

public import Strip.New.Strip.KZWiring

set_option autoImplicit false

/-!
# The cited inputs of the 3/4 route: Theorem J⁰ (Jackson) and rapid decay

Two classical inputs are not formalised. They are carried as **named hypotheses** with explicit
constants, and everything downstream of them is proved.

* **Theorem J⁰** (`JacksonTheoremJ`), with inputs I1–I3 (`JacksonI1`, `JacksonI2`, `JacksonI3`):
  as in the literature (Jackson approximation on the group), with the following constants: Gevrey prefactor `108` (not `4`), `A_J = 108·A_D + 2`
  (not `4·A_D + 2`), `bulkScale = 108·20992·n⁸·√ϱ·H_F = 2267136·n⁸·√ϱ·H_F` (not `83968·…`).
  From it, `JacksonCutApprox` for the bulk and the outer pieces is a theorem
  (`jacksonCutApprox_bulk`, `jacksonCutApprox_outer`), so piece condition (P3) of `κ⋆_KZ`
  follows from the citation (`jacksonPiece_bulk`, `jacksonPiece_outer`).
* **Rapid decay** (`RapidDecay 𝔰 C D`, `RapidDecayCitation A`): the cited decay estimate,
  with the constant corrected (log C = O(r² log r), recorded as `log C ≤ A·r²·log r`).
  Literature: Herz's majorisation principle (1970); Harish-Chandra's bound for `Ξ`;
  Cowling–Haagerup–Howe (1988); Jolissaint (1990); Chatterji–Pittet–Saloff-Coste (2007).
  From it, `RemainderConstHypothesis (rdN A)` is a theorem (`remainderConstHypothesis_rd`), and
  `log (rdN A … R) = A r² log r + (2n² + n)·log(1 + log R)`: no power of `1/x_v`
  (`log_rdN_eq`).

`CitedInputs` bundles both; `Hypotheses.of_cited` restates the 3/4 bundle as
`CitedInputs` + the geometric slice-mass input. Satisfiability audit at the end.
-/

@[expose] public section

noncomputable section

namespace New.Strip34

open MeasureTheory Matrix

/-! ### Constants of Theorem J⁰ -/

/-! ### I1–I3 -/

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- **I2** (Proposition 4.1), in the form the assembly uses: `Bulk` is
measurable and carries at most the full mass `|I|` of `W`. -/
def JacksonI2 (X : BesselSystem 𝔰 b f) (Bulk : Set 𝔰.G₁) : Prop :=
  MeasurableSet Bulk ∧
    ∫⁻ y in Bulk, ‖X.besselFn .full y‖ₑ ^ 2 ∂besselQuotMeasure ≤ Fintype.card X.Index

/-- **I3** (Theorem 5.4): the weighted tail off `Bulk` is at most `c·|I|`. -/
def JacksonI3 (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ)) (Bulk : Set 𝔰.G₁) (p : EntryPoly 𝔰)
    (c : ℝ) : Prop :=
  ∫⁻ y in Bulkᶜ, ‖X.pieceFn ψ y - p.eval y • X.besselFn .full y‖ₑ ^ 2 ∂besselQuotMeasure ≤
    ENNReal.ofReal c * Fintype.card X.Index

/-- **The split estimate** behind Theorem J⁰ (Theorem 6.1, last step): a pointwise
bound `a` on `Bulk`, the `Bulk` mass bound and a tail `c` off `Bulk` give
`∫ ‖ψW − pW‖² ≤ ((a² + c)^{1/2} + δ)² |I|`. -/
theorem jacksonCutApprox_of_split {X : BesselSystem 𝔰 b f} {ψ : C(𝔰.G₁, ℝ)} {Bulk : Set 𝔰.G₁}
    {p : EntryPoly 𝔰} {t : ℕ} {a c : ℝ} (_ha : 0 ≤ a) (hc : 0 ≤ c) (hp : p.IsLeftInvariant)
    (hdeg : p.degree < t) (hbd : ∀ y ∈ Bulk, ‖(ψ y : ℂ) - p.eval y‖ ≤ a)
    (h2 : JacksonI2 X Bulk) (h3 : JacksonI3 X ψ Bulk p c) :
    JacksonCutApprox X ψ t (Real.sqrt (a ^ 2 + c)) := by
  obtain ⟨hB, hmass⟩ := h2
  intro δ hδ
  refine ⟨p, hp, hdeg, ?_⟩
  have hpt : ∀ y ∈ Bulk, ‖X.pieceFn ψ y - p.eval y • X.besselFn .full y‖ₑ ^ 2 ≤
      ENNReal.ofReal (a ^ 2) * ‖X.besselFn .full y‖ₑ ^ 2 := by
    intro y hy
    rw [BesselSystem.pieceFn_apply, ← sub_smul, eNorm_smul, mul_pow]
    gcongr
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbd y hy) 2)
  have hbulk : ∫⁻ y in Bulk, ‖X.pieceFn ψ y - p.eval y • X.besselFn .full y‖ₑ ^ 2
      ∂besselQuotMeasure ≤ ENNReal.ofReal (a ^ 2) * Fintype.card X.Index := by
    refine (setLIntegral_mono' hB hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
  rw [← lintegral_add_compl _ hB]
  refine (add_le_add hbulk h3).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) hc]
  gcongr
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + c by positivity)
  nlinarith [Real.sqrt_nonneg (a ^ 2 + c)]

/-! ### Theorem J⁰ as a named Prop -/

/-! ### Rapid decay -/

/-! ### The bundle of cited inputs -/

/-! ### Satisfiability audit -/

end New.Strip34
