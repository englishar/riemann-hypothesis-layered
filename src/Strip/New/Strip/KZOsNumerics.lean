module

public import Strip.New.Strip.KZPieriDual

set_option autoImplicit false

/-!
# The numerical input of Theorem OS ("Dimension" and "Casimir")

For `U = M(l)` (the module `l.dsAction` on `l.DsModule`), with `l` of gap `500N³ + 10N⁵ + 2`,
`μ` K-dominant and `|μ - Λ(l)|_∞ ≤ 1`:

* `New.KZ.finrank_hiSpace_stdTensor_dsModule`: `dim (V ⊗ M(l))[μ-hi] = ∑_{c ∈ Reg⁺} m_{l+2e_c}(μ)`
  (KP with COH⁺);
* `New.KZ.trace_casimirHi_dsModule`: `tr(Ω | (V ⊗ M(l))[μ-hi]) = ∑_{c ∈ Reg⁺} κ(l+2e_c) m_{l+2e_c}(μ)`
  (CT with COH⁺, TR⁺ and `κ(l) - N + 2κ_c + 2 = κ(l+2e_c)`);
* the same for `V* ⊗ M(l)` with `Reg⁻` and `l - 2e_c`
  (`New.KZ.finrank_hiSpace_dualTensor_dsModule`, `New.KZ.trace_casimirHiDual_dsModule`).

Here `m_{l'}(μ) = finrank (l'.kHighestSpace μ)` (Lemma M).
-/

@[expose] public section

noncomputable section

namespace New.KZ

open Finset Module New.Orbital

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} [Nonempty n] {l : HCParam ε}

/-- `Ω = κ(l)` on `M(l)`. -/
lemma dsAction_casimirK_one {h : ℕ} (hl : l.HasGap h) (v : l.DsModule) :
    l.dsAction.casimirK 1 v = (l.casimirValue : ℂ) • v :=
  haveI := hl
  GlModule.casimirK_generatedModule casimir_dsCoeffSmooth v

variable (hg : l.HasGap (gapThreshold n (10 * Fintype.card n ^ 5) + 2)) {μ : n → ℤ}
  (hμ : IsKDominant ε (-l) μ) (hwin : ∀ i, |μ i - l.lowestKType i| ≤ 1)

include hg in
lemma hasLargeGap_of_coh : l.HasLargeGap (10 * Fintype.card n ^ 5 + 2) := hg

include hg in
lemma finite_kHighestSpace_of_coh (ν : n → ℤ) : Module.Finite ℂ (l.kHighestSpace ν) :=
  haveI := hasLargeGap_of_coh hg
  HCParam.HasLargeGap.finite_kHighestSpace ν

include hg in
lemma finite_hiSpace_dsAction (ν : n → ℤ) : Module.Finite ℂ (hiSpace l.dsAction l ν) :=
  finite_kHighestSpace_of_coh hg ν

open Classical in
include hg in
/-- The `j`-sum over all `j` equals the sum over the `j` with `ν j` dominant. -/
lemma sum_finrank_eq_sum_dominant (ν : n → n → ℤ) (g : n → ℂ) :
    ∑ j, (finrank ℂ (hiSpace l.dsAction l (ν j)) : ℂ) * g j =
      ∑ j with IsKDominant ε (-l) (ν j), (finrank ℂ (l.kHighestSpace (ν j)) : ℂ) * g j := by
  haveI := hasLargeGap_of_coh hg
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [hiSpace_eq_bot_of_not_isKDominant
      (hasLargeGap_of_coh hg).isUnitaryCasimirGe h, finrank_bot]; simp

open Classical in
include hg in
lemma sum_finrank_eq_sum_dominant' (ν : n → n → ℤ) :
    ∑ j, finrank ℂ (hiSpace l.dsAction l (ν j)) =
      ∑ j with IsKDominant ε (-l) (ν j), finrank ℂ (l.kHighestSpace (ν j)) := by
  have := sum_finrank_eq_sum_dominant hg ν (fun _ ↦ 1)
  simp only [mul_one] at this
  exact_mod_cast this

include hg hμ hwin in
/-- **OS, dimension input**: `dim (V ⊗ M(l))[μ-hi] = ∑_{c ∈ Reg⁺} m_{l+2e_c}(μ)`. -/
theorem finrank_hiSpace_stdTensor_dsModule :
    finrank ℂ (hiSpace (stdTensor l.dsAction) l μ) =
      ∑ c ∈ regSet l, finrank ℂ ((shift l c).kHighestSpace μ) := by
  haveI := finite_hiSpace_dsAction hg
  rw [finrank_hiSpace_stdTensor hg.injective hμ, ← sum_mult_sub_single hg hμ hwin]
  exact sum_finrank_eq_sum_dominant' hg (fun j ↦ μ - Pi.single j 1)

include hg hμ hwin in
/-- **OS, Casimir input**: `tr(Ω | (V ⊗ M(l))[μ-hi]) = ∑_{c ∈ Reg⁺} κ(l+2e_c) m_{l+2e_c}(μ)`. -/
theorem trace_casimirHi_dsModule :
    haveI := finite_hiSpace_dsAction hg
    LinearMap.trace ℂ _ (casimirHi l.dsAction l μ) =
      ∑ c ∈ regSet l, ((shift l c).casimirValue : ℂ) * finrank ℂ ((shift l c).kHighestSpace μ) := by
  haveI := finite_hiSpace_dsAction hg
  rw [trace_casimirHi' hg.injective hμ (dsAction_casimirK_one hg)]
  have hdom := sum_finrank_eq_sum_dominant hg (fun j ↦ μ - Pi.single j 1)
    (fun j ↦ (l.casimirValue : ℂ) - Fintype.card n +
      2 * ((((μ + l.lowerCount Eq) j : ℤ) : ℂ) + oppCount ε j))
  try simp only at hdom
  rw [hdom]
  have hlin : ∀ (S : Finset n) (x : n → ℂ) (f : n → ℕ),
      ∑ j ∈ S, (f j : ℂ) * ((l.casimirValue : ℂ) - Fintype.card n + 2 * x j) =
        ((l.casimirValue : ℂ) - Fintype.card n) * ((∑ j ∈ S, f j : ℕ) : ℂ) +
          2 * ∑ j ∈ S, x j * f j := by
    intro S x f
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, sum_mult_sub_single hg hμ hwin, sum_mult_sub_single_mul hg hμ hwin, Nat.cast_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [casimirValue_shift hg (sameOrder_shift hg (mem_regSet.1 hc))]
  push_cast
  ring

include hg hμ hwin in
/-- **OS\*, dimension input**: `dim (V* ⊗ M(l))[μ-hi] = ∑_{c ∈ Reg⁻} m_{l-2e_c}(μ)`. -/
theorem finrank_hiSpace_dualTensor_dsModule :
    finrank ℂ (hiSpace (dualTensor l.dsAction) l μ) =
      ∑ c ∈ regSetNeg l, finrank ℂ ((shiftNeg l c).kHighestSpace μ) := by
  haveI := finite_hiSpace_dsAction hg
  rw [finrank_hiSpace_dualTensor hg.injective hμ, ← sum_mult_add_single hg hμ hwin]
  exact sum_finrank_eq_sum_dominant' hg (fun j ↦ μ + Pi.single j 1)

include hg hμ hwin in
/-- **OS\*, Casimir input**: `tr(Ω | (V* ⊗ M(l))[μ-hi]) = ∑_{c ∈ Reg⁻} κ(l-2e_c) m_{l-2e_c}(μ)`. -/
theorem trace_casimirHiDual_dsModule :
    haveI := finite_hiSpace_dsAction hg
    LinearMap.trace ℂ _ (casimirHiDual l.dsAction l μ) =
      ∑ c ∈ regSetNeg l, ((shiftNeg l c).casimirValue : ℂ) *
        finrank ℂ ((shiftNeg l c).kHighestSpace μ) := by
  haveI := finite_hiSpace_dsAction hg
  rw [trace_casimirHiDual hg.injective hμ (dsAction_casimirK_one hg)]
  have hdom := sum_finrank_eq_sum_dominant hg (fun j ↦ μ + Pi.single j 1)
    (fun j ↦ (l.casimirValue : ℂ) + Fintype.card n - 2 - 2 * (((μ j + l.lowerCount Eq j : ℤ)) : ℂ))
  try simp only at hdom
  rw [hdom]
  have hlin : ∀ (S : Finset n) (x : n → ℂ) (f : n → ℕ),
      ∑ j ∈ S, (f j : ℂ) * ((l.casimirValue : ℂ) + Fintype.card n - 2 - 2 * x j) =
        ((l.casimirValue : ℂ) + Fintype.card n - 2) * ((∑ j ∈ S, f j : ℕ) : ℂ) -
          2 * ∑ j ∈ S, x j * f j := by
    intro S x f
    rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, sum_mult_add_single hg hμ hwin]
  have hx : ∀ j, (((μ j + l.lowerCount Eq j : ℤ)) : ℂ) = (((μ + l.lowerCount Eq) j : ℤ) : ℂ) :=
    fun j ↦ rfl
  simp only [hx]
  rw [sum_mult_add_single_mul hg hμ hwin, Nat.cast_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [casimirValue_shiftNeg hg (sameOrder_shiftNeg hg (mem_regSetNeg.1 hc))]
  push_cast
  ring

end New.KZ
