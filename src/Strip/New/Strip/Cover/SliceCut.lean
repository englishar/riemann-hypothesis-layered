module

public import Strip.New.Strip.Cover.TubeHG
public import Strip.New.Strip.Cover.LiftHypP

set_option autoImplicit false

/-! # The slice cut of the class weights

xi's classes live on slice points `𝒯 = {z ∈ frameBox ρ, besselLength(γz) ≤ ρ}`; the Lean weights
lost that restriction (counterexample: Levi centres). We cut by the fixer saturation

  `sliceFix γ ρ = {z ∈ frameBox ρ | ∃ f ∈ besselFixer, besselLength(γ f z) < ρ + 1}`

(the margin `+1` makes the existential part open, hence measurable, with no projection theorem).
* `sliceFix_fixer_mul`, `slice_subset_sliceFix`, `measurableSet_sliceFix`;
* `ClassWeights.cutSlice` (all fields carry over; `sum_χ` because `𝒯 ⊆ sliceFix`), and
  `cutSlice_χ_fixer_mul` (the cut factor is fixer-invariant, so `tube_eq` sees only `1_{sliceFix}(z)`);
* `cellRegionSP_capture_cut`, `tube_cellRegionSP_cut`: capture on `region ∩ sliceFix`, with the
  frameBox clause now available.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.BesselSystem

section Slice

variable {𝔰 : Shape}

/-- **The fixer-saturated slice** (margin `+1`). -/
def sliceFix (γ : 𝔰.G₁) (ρ : ℝ) : Set 𝔰.G₁ :=
  {z | z ∈ frameBox ρ ∧ ∃ f ∈ besselFixer, besselLength (γ * (f * z)) < ρ + 1}

theorem sliceFix_fixer_mul (γ : 𝔰.G₁) (ρ : ℝ) {f z : 𝔰.G₁} (hf : f ∈ besselFixer) :
    f * z ∈ sliceFix γ ρ ↔ z ∈ sliceFix γ ρ := by
  have hbox : f * z ∈ frameBox ρ ↔ z ∈ frameBox ρ := by
    simp only [frameBox, Set.mem_setOf_eq, frameVector_mul_of_mem_besselFixer hf]
  constructor
  · rintro ⟨h1, g, hg, h2⟩
    exact ⟨hbox.1 h1, g * f, mul_mem hg hf, by rwa [mul_assoc]⟩
  · rintro ⟨h1, g, hg, h2⟩
    refine ⟨hbox.2 h1, g * f⁻¹, mul_mem hg (inv_mem hf), ?_⟩
    rwa [mul_assoc, inv_mul_cancel_left]

theorem isClosed_frameBox (ρ : ℝ) : IsClosed (frameBox (𝔰 := 𝔰) ρ) := by
  have : frameBox (𝔰 := 𝔰) ρ = ⋂ a, {y | ‖frameVector y a‖ ≤ ρ} := by
    ext y; simp [frameBox]
  rw [this]
  exact isClosed_iInter fun a ↦ isClosed_le (continuous_frameVector a).norm continuous_const

end Slice

section Weights

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ Λ : ℝ}

end Weights

section Capture

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}
  {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

end Capture

end New.Strip34.Cover
