module

public import Strip.New.Strip.Cover.SepCore

set_option autoImplicit false

/-! # The cover: integrating a separation over a parameter

The separation theorem separates a class `χ_{Λ,σ}` by `Ξ = {j} × 𝔸′ × 𝖴⁰ × (terms)`, and the box
class integrates over `Λ ∈ B_k`. The parameters `Λ` and the node `j` are not separated variables:
the kernel is an integral (or sum) over them of kernels that are separated with a common `Ξ`.

* `SepPresentation.integral`: if `G x z = ∫_θ ∫_ξ p θ ξ x · q θ ξ z dλ dν` with `Q θ ξ` an
  `L²`-ratio majorant of `q θ ξ`, then `G` is presented by `Ξ' = Θ × Ξ`, `λ' = ν ⊗ λ`, with cost
  `≤ ∫_θ supCost m λ (p θ) (Q θ) dν`.
* `supCost_prod`: that cost identity (Tonelli).
* `SepPresentation.integral_cost_le`: the cost is `≤ ν(univ) · B` when each `θ` costs `≤ B`;
  for `Θ = Fin N` with counting measure this is the node sum.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal

namespace New.Strip34.Cover

section Param

variable {X Y Θ Ξ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ]
  [MeasurableSpace Ξ]

/-- **The cost over a product parameter** (Tonelli): `supCost` for `ν ⊗ λ` is the `ν`-integral of the
`λ`-costs. -/
theorem supCost_prod (m : Measure X) [SFinite m] (ν : Measure Θ) [SFinite ν] (lam : Measure Ξ)
    [SFinite lam] {p : Θ → Ξ → X → ℂ} (hp : Measurable fun w : (Θ × Ξ) × X ↦ p w.1.1 w.1.2 w.2)
    {Q : Θ → Ξ → ℝ≥0∞} (hQ : Measurable fun w : Θ × Ξ ↦ Q w.1 w.2) :
    supCost m (ν.prod lam) (fun w x ↦ p w.1 w.2 x) (fun w ↦ Q w.1 w.2) =
      ∫⁻ θ, supCost m lam (p θ) (Q θ) ∂ν := by
  unfold supCost
  have hp' : Measurable ↿(fun (w : Θ × Ξ) (x : X) ↦ p w.1 w.2 x) := hp
  exact lintegral_prod _ ((measurable_l2 m hp').mul hQ).aemeasurable

/-- **A presentation integrated over a parameter** (`Λ ∈ B_k` and the nodes `j`).
The `θ`-family is separated with a common `Ξ`; the result has `Ξ' = Θ × Ξ`, `λ' = ν ⊗ λ`. -/
def SepPresentation.integral (m : Measure X) [SFinite m] (n : Measure Y) {G : X → Y → ℂ}
    {S : Set Y} {bound : ℝ≥0∞} (ν : Measure Θ) [SigmaFinite ν] (lam : Measure Ξ)
    [SigmaFinite lam] (p : Θ → Ξ → X → ℂ) (q : Θ → Ξ → Y → ℂ) (Q : Θ → Ξ → ℝ≥0∞)
    (hp : Measurable fun w : (Θ × Ξ) × X ↦ p w.1.1 w.1.2 w.2)
    (hq : Measurable fun w : (Θ × Ξ) × Y ↦ q w.1.1 w.1.2 w.2)
    (hQ : Measurable fun w : Θ × Ξ ↦ Q w.1 w.2)
    (hqb : ∃ C, ∀ θ ξ z, ‖q θ ξ z‖ ≤ C)
    (hint : ∀ᵐ x ∂m, Integrable (fun w : Θ × Ξ ↦ p w.1 w.2 x) (ν.prod lam))
    (hsep : ∀ᵐ x ∂m, ∀ z ∈ S, G x z = ∫ θ, ∫ ξ, p θ ξ x * q θ ξ z ∂lam ∂ν)
    (hql2 : ∀ θ ξ, ∫⁻ y, ‖q θ ξ y‖ₑ ^ 2 ∂n ≤ Q θ ξ ^ 2 * n Set.univ)
    (hcost : ∫⁻ θ, supCost m lam (p θ) (Q θ) ∂ν ≤ bound) :
    SepPresentation m n G S bound where
  Ξ := Θ × Ξ
  lam := ν.prod lam
  p w x := p w.1 w.2 x
  q w z := q w.1 w.2 z
  Q w := Q w.1 w.2
  measurable_p := hp
  measurable_q := hq
  measurable_Q := hQ
  bounded_q := by
    obtain ⟨C, hC⟩ := hqb
    exact ⟨C, fun w z ↦ hC w.1 w.2 z⟩
  integrable_p := hint
  sep := (hint.and hsep).mono fun x hx z hz ↦ by
    obtain ⟨C, hC⟩ := hqb
    rw [hx.2 z hz]
    have hqm : AEStronglyMeasurable (fun w : Θ × Ξ ↦ q w.1 w.2 z) (ν.prod lam) :=
      (hq.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hi : Integrable (fun w : Θ × Ξ ↦ p w.1 w.2 x * q w.1 w.2 z) (ν.prod lam) :=
      hx.1.mul_bdd hqm (Filter.Eventually.of_forall fun w ↦ hC w.1 w.2 z)
    exact (integral_prod _ hi).symm
  q_l2 w := hql2 w.1 w.2
  cost_le := by
    rw [supCost_prod m ν lam hp hQ]
    exact hcost

end Param

end New.Strip34.Cover
