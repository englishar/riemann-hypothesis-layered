module

public import Strip.New.Spanning.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# Convolution with the discrete series idempotent is an orthogonal projection

Let `ν` be the measure of `S∖G` (`New.orbitMeasure`) for a subgroup `S` of a unimodular group `G`,
and let `𝓑` be the bounded, strongly measurable, `ν`-integrable functions `F : G → E` that
transform on the left under `S` by a character of modulus one. For an idempotent kernel `e`
(`New.IsIdempotentKernel`) with `e * e = e`, right convolution `P F = F * e` (`New.convolve`) is,
on `𝓑` with the pairing `⟨F, G⟩ = ∫ ⟪F y, G y⟫ dν`:

* self-adjoint: `New.IsBoundedMeasurable.integral_inner_convolve_comm`;
* idempotent: `P (P F) = P F` (`New.IsBoundedMeasurable.convolve_convolve_of_idem`);
* an orthogonal projection: `F - P F` is orthogonal to every `W ∈ 𝓑` with `P W = W`, and
  `‖F‖² = ‖F - P F‖² + ‖P F‖²` (`New.IsBoundedMeasurable.integral_norm_sq_eq`); in particular
  `‖P F‖ ≤ ‖F‖` in `L²(ν)`.

For `G = G₁`, `S = 𝖴`, `ν = besselQuotMeasure` and `e = dsIdem l = deg · c_λ`, `P` maps Bessel
functions integrable over `𝖴∖G₁` to Bessel functions integrable over `𝖴∖G₁` fixed by `e`
(`New.IsBesselFunction.convolve_dsIdem_mem_dsGenSpace`), and is the identity on those. So `P` is
the orthogonal projection of the Bessel functions in `L¹ ∩ L^∞(𝖴∖G₁)` onto
`New.dsGenSpace rep l = {F : F ⋆ dsIdem l = F}`, the **generating space** `𝓛(l)` of
the lowest-`K`-type highest vectors of the `π_l`-isotypic part.

**`dsGenSpace` is not the isotypic space `𝓗(l)`.** `𝓗(l)` is the `L²(ν)`-closure of
`IsoSpan(l) = {∑ F_i ⋆ x_i : F_i ∈ 𝓛(l), dsIdem l ⋆ x_i = x_i}` (`New.IsoSpan`). Since `dsIdem l` is a
minimal idempotent, `IsoSpan(l) ⋆ dsIdem l` lies in the `ℂ`-multiples of the generators, so the right
derivatives `W ⋆ X_u` of a Bessel function `W` lie in `𝓗(l)` but not in `𝓛(l)`.
The projection onto `𝓗(l)` is not a convolution with an `L¹`
kernel. The statement ("the range of ⋆dsIdem l on L²(ν)
is 𝓗(l)") is withdrawn; the theorems of
this file are correct as statements about `𝓛(l)`.
-/

@[expose] public section

open MeasureTheory InnerProductSpace ComplexConjugate

namespace New

section General

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasureSpace G]
  [BorelSpace G] [(volume : Measure G).IsHaarMeasure] [(volume : Measure G).IsMulRightInvariant]
  [LocallyCompactSpace G] [PolishSpace G]
  {e c : G → ℂ} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ν : Measure G} [SFinite ν] {S : Subgroup G} {ρ : Measure S} [SFinite ρ] [HasCutoff ρ G]
  [ρ.IsInvInvariant] {F H : G → E}
  (hν : orbitMeasure ρ volume = ν) (hc : ∀ s : G, ‖c s‖ = 1)
  (hF : IsBoundedMeasurable F) (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y)
  (hH : IsBoundedMeasurable H) (hH_left : ∀ s ∈ S, ∀ y : G, H (s * y) = c s • H y)

/-- The pairing of a bounded strongly measurable function with a `ν`-integrable one is
`ν`-integrable. -/
lemma IsBoundedMeasurable.integrable_inner (hF : IsBoundedMeasurable F)
    (hH_int : Integrable H ν) : Integrable (fun y ↦ ⟪F y, H y⟫_ℂ) ν := by
  obtain ⟨C, hC⟩ := hF.bounded
  exact (hH_int.norm.const_mul C).mono'
    (hF.stronglyMeasurable.aestronglyMeasurable.inner hH_int.1)
    (.of_forall fun y ↦ (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)))

include hν hc hF hF_left in
/-- `F * e` is `ν`-integrable for `F` bounded, `ν`-integrable and `S`-covariant, and `e`
integrable. -/
lemma IsBoundedMeasurable.integrable_convolve_orbit (hF_int : Integrable F ν)
    (he : Integrable e) : Integrable (convolve F e) ν :=
  (hF.integrable_prod_translate hν hc hF_left hF_int he).integral_prod_right

end General

/-! ### The discrete series idempotent on `𝖴∖G₁` -/

open DiscreteSeries Matrix

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {ε : 𝔰.BesselIndex → ℤˣ}
  [p : UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {l : HCParam ε} {A : ℕ}

/-- The idempotent `e_l = deg · c_λ` of the discrete series of parameter `l` on `G₁`. -/
noncomputable def dsIdem (l : HCParam ε) : 𝔰.G₁ → ℂ :=
  fun g ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame g

/-- The generating space `𝓛(l)` (the range of `⋆ dsIdem l`, NOT the isotypic space `𝓗(l)`): Bessel
functions for `rep`, integrable over `𝖴∖G₁`, fixed by
right convolution with `dsIdem l`. -/
def dsGenSpace (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (l : HCParam ε) :
    Set (𝔰.G₁ → EuclideanSpace ℂ I) :=
  {W | IsBesselFunction rep W ∧ Integrable W besselQuotMeasure ∧ convolve W (dsIdem l) = W}

lemma isIdempotentKernel_dsIdem (h_gap : l.HasLargeGap A) :
    IsIdempotentKernel (dsIdem (𝔰 := 𝔰) l) :=
  isIdempotentKernel_dsCoeffInFrame h_gap

variable {F W : 𝔰.G₁ → EuclideanSpace ℂ I}

end New

end
