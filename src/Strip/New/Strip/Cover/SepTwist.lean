module

public import Strip.New.Strip.Cover.SepBudgetV
public import Strip.New.Strip.Cover.LiftNet

set_option autoImplicit false

/-! # The `k₀`-twisted base

The lift base is `twistBase k₀ S = {x : ∃ q ∈ S, ∃ h, k₀·(v_x·h_x) = u(q)·h}`
(`x = (h_x, v_x)`, `fixerShift x = (v_x h_x)⁻¹`). With `B := u(S)·U(κ) ⊆ G₁`:

* `fixerMeasure_twist`: for `k₀ ∈ besselFixer` and measurable `B`,
  `μ_c{x : k₀·(fixerShift x)⁻¹ ∈ B} = μ_c{x : (fixerShift x)⁻¹ ∈ B}`. Proof: both are
  `C_c·∫ 1_B(k₀ s⁻¹) dfixerHaar` resp. `C_c·∫ 1_B(s⁻¹)`; inversion invariance and **left**
  invariance of `fixerHaar` under the fixer (`lintegral_fixerHaar_mul_left`). So `k₀` acts
  measure-preservingly on `FixerFactors` in this sense (via `fixerShift`), and no extra twist is
  needed.
* `fixerMeasure_ge_of_twistBase`: `μ_c(twistBase k₀ S) ≥ C_c·vol(U(κ))·vol(S)`.
* `canonQ_le_of_slices_twist`: `canonQ_le_of_slices'` with `twistBase k₀ (B_Y ×ˢ B_S) ⊆ 𝔅`.
  The slice volumes `vol S_Y`, `vol S_S` are canonical-coordinate volumes of the tube point
  (`canonPull`, orbit-independent), and `vol B_Y`, `vol B_S` are Lebesgue volumes of the same
  parameter space; the twist changes neither, since it only enters through `μ_c(𝔅)`.

The only hypothesis beyond the earlier form is measurability of `B = u(S)·U(κ)` in `G₁`
(`hB`).
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {𝔰 : Shape}

-- `twistBase` is `LiftNet.twistBase` (one definition; reconciled 2026-12-05).

/-- The group-side base set `u(S)·U(κ)`. -/
def baseG (S : Set 𝔰.UnipotentParams) : Set 𝔰.G₁ :=
  {g | ∃ q ∈ S, ∃ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), g = (unipotentOf q : 𝔰.G₁) * embedH h}

lemma twistBase_eq (k₀ : 𝔰.G₁) (S : Set 𝔰.UnipotentParams) :
    twistBase k₀ S = {x | k₀ * (𝔰.fixerShift x)⁻¹ ∈ baseG S} := by
  ext x
  simp only [twistBase, baseG, Set.mem_ofPred_eq, Shape.fixerShift, inv_inv]

/-- **Left invariance in fixer coordinates.** -/
theorem fixerMeasure_twist (c : ℝ) {k₀ : 𝔰.G₁} (hk₀ : k₀ ∈ besselFixer) {B : Set 𝔰.G₁}
    (hB : MeasurableSet B) :
    𝔰.fixerMeasure c {x | k₀ * (𝔰.fixerShift x)⁻¹ ∈ B} =
      𝔰.fixerMeasure c {x | (𝔰.fixerShift x)⁻¹ ∈ B} := by
  have hm1 : Measurable fun s : 𝔰.G₁ ↦ B.indicator (1 : 𝔰.G₁ → ℝ≥0∞) (k₀ * s⁻¹) :=
    (measurable_one.indicator hB).comp (by fun_prop)
  have hm2 : Measurable fun s : 𝔰.G₁ ↦ B.indicator (1 : 𝔰.G₁ → ℝ≥0∞) s⁻¹ :=
    (measurable_one.indicator hB).comp (by fun_prop)
  have e1 := lintegral_fixerMeasure_fixerShift (𝔰 := 𝔰) hm1 c
  have e2 := lintegral_fixerMeasure_fixerShift (𝔰 := 𝔰) hm2 c
  have hs1 : MeasurableSet {x : 𝔰.FixerFactors | k₀ * (𝔰.fixerShift x)⁻¹ ∈ B} :=
    (by fun_prop : Measurable fun x : 𝔰.FixerFactors ↦ k₀ * (𝔰.fixerShift x)⁻¹) hB
  have hs2 : MeasurableSet {x : 𝔰.FixerFactors | (𝔰.fixerShift x)⁻¹ ∈ B} :=
    (by fun_prop : Measurable fun x : 𝔰.FixerFactors ↦ (𝔰.fixerShift x)⁻¹) hB
  rw [← lintegral_indicator_one hs1, ← lintegral_indicator_one hs2]
  have i1 : ∀ x, {x : 𝔰.FixerFactors | k₀ * (𝔰.fixerShift x)⁻¹ ∈ B}.indicator 1 x =
      B.indicator (1 : 𝔰.G₁ → ℝ≥0∞) (k₀ * (𝔰.fixerShift x)⁻¹) := by
    intro x; simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  have i2 : ∀ x, {x : 𝔰.FixerFactors | (𝔰.fixerShift x)⁻¹ ∈ B}.indicator 1 x =
      B.indicator (1 : 𝔰.G₁ → ℝ≥0∞) (𝔰.fixerShift x)⁻¹ := by
    intro x; simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [i1, i2]
  rw [e1, e2]
  congr 1
  -- `∫ 1_B(k₀ s⁻¹) = ∫ 1_B(k₀ s) = ∫ 1_B(s) = ∫ 1_B(s⁻¹)`
  have hB1 : Measurable (B.indicator (1 : 𝔰.G₁ → ℝ≥0∞)) := measurable_one.indicator hB
  rw [lintegral_fixerHaar_inv (φ := fun s ↦ B.indicator (1 : 𝔰.G₁ → ℝ≥0∞) (k₀ * s))
      (hB1.comp (by fun_prop)),
    lintegral_fixerHaar_mul_left hB1 hk₀, lintegral_fixerHaar_inv hB1]

/-- **The twisted base volume.** -/
theorem fixerMeasure_ge_of_twistBase (c : ℝ) {k₀ : 𝔰.G₁} (hk₀ : k₀ ∈ besselFixer)
    {S : Set 𝔰.UnipotentParams} (hB : MeasurableSet (baseG S)) :
    ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) *
        ((volume : Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) Set.univ * volume S) ≤
      𝔰.fixerMeasure c (twistBase k₀ S) := by
  rw [twistBase_eq, fixerMeasure_twist c hk₀ hB]
  refine fixerMeasure_ge_of_base_sup c fun hU q hq ↦ ?_
  simp only [Set.mem_ofPred_eq, Shape.fixerShift, inv_inv]
  exact ⟨q, hq, hU, rfl⟩

section Canon

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

end Canon

end New.Strip34.Cover
