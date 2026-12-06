module

public import Strip.New.Strip.Cover.SepSmoothNode
public import Strip.New.Strip.Cover.SepParam
public import Strip.New.Strip.Cover.SepFlat

set_option autoImplicit false

/-! # A smoothed class, separated — the assembly

A smoothed class `χ_{k,σ}` on its tube is, + Lemma 4.1̂ (3), a parameter
integral over `θ ∈ Θ` (`Θ = B_k × nodes × J-terms`) of
`c₁ θ x · c₂ θ y · smoothKernel(b, a, u θ, v θ, S_y θ, S_x θ, ω θ) x y`,
where `c₁ c₂` carry the node weight `α_j|B_b|⁻¹` and one finite-rank term of the Jacobian `J`
(Lemma 4.3̂′), `c₁` on the fixer side and `c₂` (`|c₂| ≤ 1`) on the tube side.

* `smoothFamP`/`smoothFamQ`: `c₁·smoothP`, `c₂·smoothQ` on `Ξ = E × ℝ^ι`.
* `smoothFam_sep`: `∫ p q dλ = c₁ c₂ · smoothKernel`.
* `supCost_le_mul_of_le`: a pointwise factor bound on `p` passes to `supCost`.
* `smoothFamCost_le`: the per-`θ` Følner cost (`smoothNodeSep_cost` times `C₁ θ`).
* `smoothFamSep`: the `SepPresentation` of the `θ`-integral (`SepPresentation.integral`), with
  canonical `L²`-ratio majorants `canonQ` on a rotated class lift (`ofCanon` route).
* `smoothClassSep`: `ClassSep` for any class family whose classes are such integrals on their
  tubes (`classSepOfRot`), with cost `≤ SepBound·mass^{1/2}` given the per-class numeric bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set ProbabilityTheory

namespace New.Strip34.Cover

open scoped Classical

section Generic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X Y Θ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Θ]

/-- The fixer side `c₁ θ x · 1[|ρ̂ + v_θ x| ≤ b]·1_𝔠(w + S_{x,θ}(x, ρ̂))` (`S_x` may depend on `ρ̂`). -/
def smoothFamP (b : ℝ) (c₁ : Θ → X → ℂ) (v : Θ → X → E) (Sx : Θ → X → E → ι → ℝ) (θ : Θ)
    (ξ : E × (ι → ℝ)) (x : X) : ℂ :=
  c₁ θ x * smoothP b (v θ) (Sx θ) ξ x

/-- The tube side `c₂ θ y · 1[|u_θ y − ρ̂| ≤ a]·1_𝔠(w − S_{y,θ} y + ω_θ y ρ̂)`. -/
def smoothFamQ (a : ℝ) (c₂ : Θ → Y → ℂ) (u : Θ → Y → E) (Sy : Θ → Y → ι → ℝ)
    (ω : Θ → Y → E → ι → ℝ) (θ : Θ) (ξ : E × (ι → ℝ)) (y : Y) : ℂ :=
  c₂ θ y * smoothQ a (u θ) (Sy θ) (ω θ) ξ y

omit [MeasurableSpace Θ] in
theorem smoothFam_sep (b a : ℝ) (c₁ : Θ → X → ℂ) (c₂ : Θ → Y → ℂ) (u : Θ → Y → E)
    (v : Θ → X → E) (Sy : Θ → Y → ι → ℝ) (Sx : Θ → X → E → ι → ℝ) (ω : Θ → Y → E → ι → ℝ)
    (hSx : ∀ θ x, Measurable (Sx θ x)) (hω : ∀ θ y, Measurable (ω θ y)) (θ : Θ) (x : X) (y : Y) :
    ∫ ξ, smoothFamP b c₁ v Sx θ ξ x * smoothFamQ a c₂ u Sy ω θ ξ y ∂(volume.prod volume) =
      c₁ θ x * c₂ θ y * smoothKernel b a (u θ) (v θ) (Sy θ) (Sx θ) (ω θ) x y := by
  rw [smoothKernel_eq_integral (ω θ) b a (u θ) (v θ) (Sy θ) (Sx θ) (hSx θ) (hω θ) x y,
    ← integral_const_mul]
  congr 1; funext ξ
  simp only [smoothFamP, smoothFamQ]; ring

omit [MeasurableSpace Θ] in
/-- `supCost` only sees `p` `m`-a.e. in `x`. -/
lemma supCost_congr_ae {Ξ : Type} [MeasurableSpace Ξ] (m : Measure X) (lam : Measure Ξ)
    {p p' : Ξ → X → ℂ} (Q : Ξ → ℝ≥0∞) (h : ∀ ξ, ∀ᵐ x ∂m, p ξ x = p' ξ x) :
    supCost m lam p Q = supCost m lam p' Q := by
  unfold supCost
  refine lintegral_congr fun ξ ↦ ?_
  congr 2
  exact lintegral_congr_ae ((h ξ).mono fun x hx ↦ by simp only [hx])

end Generic

/-! ### On a rotated class lift: the parameter integral with canonical majorants -/

section Tube

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The canonical coordinates' type. -/
abbrev CanonYS (D : Data P) : Type :=
  Matrix (Fin D.shape.ϱ) D.shape.κ ℂ × Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-- **The data of a smoothed class on its tube** (+ Lemma 4.1̂ (3) +
Lemma 4.3̂′): the class is, on the tube and for a.e. fixer `x ∈ 𝔅`, the `θ`-integral of
`c₁ θ x·c₂ θ z·smoothKernel(b, a, u θ, v θ, S_y θ, S_x θ, ω θ)(x, z)`, with a canonical
majorant `φ θ ξ ≥ |c₂·smoothQ|²` on the tube and a `θ`-cost bound. -/
structure SmoothTubeData (L : SepLift D v γ Ω) (F : D.shape.FixerFactors → D.shape.G₁ → ℂ)
    (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] (bound : ℝ≥0∞) where
  Θ : Type
  [mΘ : MeasurableSpace Θ]
  ν : Measure Θ
  [sfν : SigmaFinite ν]
  b : ℝ
  a : ℝ
  c₁ : Θ → D.shape.FixerFactors → ℂ
  c₂ : Θ → D.shape.G₁ → ℂ
  u : Θ → D.shape.G₁ → E
  vv : Θ → D.shape.FixerFactors → E
  Sy : Θ → D.shape.G₁ → ι → ℝ
  Sx : Θ → D.shape.FixerFactors → E → ι → ℝ
  ω : Θ → D.shape.G₁ → E → ι → ℝ
  measurable_Sx (θ x) : Measurable (Sx θ x)
  measurable_ω (θ y) : Measurable (ω θ y)
  measurable_p : Measurable fun w : (Θ × (E × (ι → ℝ))) × D.shape.FixerFactors ↦
    smoothFamP b c₁ vv Sx w.1.1 w.1.2 w.2
  measurable_q : Measurable fun w : (Θ × (E × (ι → ℝ))) × D.shape.G₁ ↦
    smoothFamQ a c₂ u Sy ω w.1.1 w.1.2 w.2
  bounded_c₂ : ∃ C, ∀ θ y, ‖c₂ θ y‖ ≤ C
  integrable : ∀ᵐ x ∂(D.shape.fixerMeasure L.c)[|(L.𝔅)],
    Integrable (fun w : Θ × (E × (ι → ℝ)) ↦ smoothFamP b c₁ vv Sx w.1 w.2 x)
      (ν.prod (volume.prod volume))
  /-- the class-tube identity. -/
  tube_eq : ∀ᵐ x ∂(D.shape.fixerMeasure L.c)[|(L.𝔅)], ∀ z ∈ L.A,
    F x z = ∫ θ, c₁ θ x * c₂ θ z * smoothKernel b a (u θ) (vv θ) (Sy θ) (Sx θ) (ω θ) x z ∂ν
  φ : Θ → E × (ι → ℝ) → CanonYS D → ℝ≥0∞
  measurable_φ : Measurable fun w : (Θ × (E × (ι → ℝ))) × CanonYS D ↦ φ w.1.1 w.1.2 w.2
  q_le_φ (θ ξ) : ∀ y ∈ L.A, ‖smoothFamQ a c₂ u Sy ω θ ξ y‖ₑ ^ 2 ≤ φ θ ξ (canonYS y)
  cost_le : ∫⁻ θ, supCost ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (volume.prod volume)
    (smoothFamP b c₁ vv Sx θ) (fun ξ ↦ L.canonQ (φ θ ξ)) ∂ν ≤ bound

attribute [instance] SmoothTubeData.mΘ SmoothTubeData.sfν

/-- **The presentation of a smoothed class on its tube**:
`SepPresentation.integral` over `θ` with the canonical majorants `canonQ φ` (`ofCanon`). -/
def SmoothTubeData.toSep {L : SepLift D v γ Ω} {F : D.shape.FixerFactors → D.shape.G₁ → ℂ}
    {bound : ℝ≥0∞} (d : SmoothTubeData L F E ι bound)
    (hμ : D.shape.fixerMeasure L.c L.𝔅 ≠ 0) (hμ' : D.shape.fixerMeasure L.c L.𝔅 ≠ ⊤) :
    SepPresentation ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (tubeMeas (D.filling.besselSystem v) L.A 1)
      F L.A bound :=
  SepPresentation.integral _ _ d.ν (volume.prod volume) (smoothFamP d.b d.c₁ d.vv d.Sx)
    (smoothFamQ d.a d.c₂ d.u d.Sy d.ω) (fun θ ξ ↦ L.canonQ (d.φ θ ξ)) d.measurable_p
    d.measurable_q
    (by
      have h : Measurable fun w : d.Θ × (E × (ι → ℝ)) ↦ ∫⁻ q, canonPull (d.φ w.1 w.2) q :=
        Measurable.lintegral_prod_right' (f := fun w : (d.Θ × (E × (ι → ℝ))) ×
          D.shape.UnipotentParams ↦ d.φ w.1.1 w.1.2 (w.2.1, -skewOfReal w.2.2))
          (d.measurable_φ.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
            ((skewOfReal (n := Fin D.shape.ϱ)).continuous_of_finiteDimensional.measurable.comp
              measurable_snd.snd).neg)))
      simp only [SepLift.canonQ]
      exact ((h.const_mul _).const_mul _).pow_const _)
    (by
      obtain ⟨C, hC⟩ := d.bounded_c₂
      refine ⟨C, fun θ ξ z ↦ ?_⟩
      rw [smoothFamQ, norm_mul]
      have : ‖smoothQ d.a (d.u θ) (d.Sy θ) (d.ω θ) ξ z‖ ≤ 1 := by
        unfold smoothQ; split_ifs <;> simp
      nlinarith [norm_nonneg (d.c₂ θ z), norm_nonneg (smoothQ d.a (d.u θ) (d.Sy θ) (d.ω θ) ξ z),
        hC θ z])
    d.integrable
    (d.tube_eq.mono fun x hx z hz ↦ by
      rw [hx z hz]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      exact (smoothFam_sep d.b d.a d.c₁ d.c₂ d.u d.vv d.Sy d.Sx d.ω d.measurable_Sx d.measurable_ω θ x z).symm)
    (fun θ ξ ↦ L.q_l2_of_canon (d.measurable_φ.comp
      ((measurable_const.prodMk measurable_const).prodMk measurable_id)) hμ hμ' (d.q_le_φ θ ξ))
    d.cost_le

end Tube

/-! ### `ClassSep` for a smoothed class family -/

end New.Strip34.Cover
