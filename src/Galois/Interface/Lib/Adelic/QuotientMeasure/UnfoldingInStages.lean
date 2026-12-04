module

import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
public import Strip.Lib.Adelic.QuotientMeasure.Basic
public import Strip.Lib.Adelic.QuotientMeasure.UnfoldingInStages
import all Strip.Lib.Adelic.QuotientMeasure.UnfoldingInStages

/-! # `Strip.Lib.Adelic.QuotientMeasure.UnfoldingInStages`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.QuotientMeasure.UnfoldingInStages`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.QuotientMeasure.UnfoldingInStages` for the overview. -/

@[expose] public section

/-! ## Pushing forward quotient measures and unfolding in stages -/

section UnfoldingInStages

open MeasureTheory Measure Topology MulAction Function ProbabilityTheory

variable {G H V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Γ : Subgroup G} [DiscreteTopology Γ]
  (Λ : Subgroup H) [DiscreteTopology Λ]
  (μ : Measure G) [IsHaarMeasure μ]
  (ν : Measure H) [IsHaarMeasure ν]

variable [ν.IsMulRightInvariant]

/-- Integration in stages. Let `i : H → G` be a closed embedding, `Λ` a discrete subgroup of the
unimodular group `H`, and `F` measurable, left `i(Λ)`-invariant and integrable on `i(Λ) \ G`. Then
(a) the integral of `a ↦ F (i a * g)` over `Λ \ H` is integrable in `g` on `i(H) \ G` and (b) its
integral there is the integral of `F` over `i(Λ) \ G`. -/
lemma New.integral_quotMeasure_eq_integral_cosetMeasure [T2Space H] {i : H →* G}
    (hi : IsClosedEmbedding i) {F : G → V} (hF : Measurable F) (hF_inv : (Λ.map i).FixesLeft F)
    (hF_int : Integrable F ((Λ.map i).quotMeasure μ)) :
    Integrable (fun g : G ↦ ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν) (cosetMeasure μ ν i) ∧
    ∫ g : G, F g ∂(Λ.map i).quotMeasure μ =
      ∫ g : G, ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν ∂cosetMeasure μ ν i := by
  have : DiscreteTopology (Λ.map i) := (hi.isEmbedding.homeomorphImage Λ).discreteTopology
  obtain ⟨h_sfinite, h_unfold⟩ := cosetMeasure_unfold μ ν hi
  exact integral_quotMeasure_stages Λ ν (T := fun g : G ↦ g) hi.injective h_unfold (hΓ := rfl) hF
    hF_inv hF_int

namespace New

section ZeroIntegral

variable {i : H →* G} (hi : IsClosedEmbedding i)

include hi

/-- Let `i : H → G` be a closed embedding of a unimodular group and `ρ ≥ 0` a continuous function
on `G`, invariant under left translation by `i(H)` and integrable for the quotient measure
`New.cosetMeasure` on `i(H) \ G`. If its integral is zero, then `ρ = 0`. -/
lemma eq_zero_of_integral_cosetMeasure_eq_zero {ρ : G → ℝ} (hρ_cont : Continuous ρ)
    (hρ_nonneg : 0 ≤ ρ) (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g)
    (hρ_int : Integrable ρ (cosetMeasure μ ν i)) (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) :
    ρ = 0 :=
  hρ_cont.ext_on (dense_eq_zero_of_integral_cosetMeasure_eq_zero μ ν hi hρ_nonneg hρ_inv hρ_int
    h_zero) continuous_zero fun _ hg ↦ hg

end ZeroIntegral

end New

end UnfoldingInStages
