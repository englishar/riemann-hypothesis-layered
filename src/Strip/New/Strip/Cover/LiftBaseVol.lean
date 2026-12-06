module

public import Strip.New.Strip.Cover.SmoothSepHyp

set_option autoImplicit false

/-! # `base_sup` and the lower bound on the base volume

The lift field `base_sup`: `𝔅 ⊇ U(κ) × u(S)` for a parameter set `S` (xi's base
`{|Y′| ≤ R_w} × 𝒮_box`). **`fixerMeasure_ge_of_base_sup`**:
`μ_c(𝔅) ≥ C_c · vol(U(κ)) · vol(S)`.
-/

@[expose] public section

noncomputable section
open MeasureTheory

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {𝔰 : Shape}

theorem fixerMeasure_ge_of_base_sup (c : ℝ) {𝔅 : Set 𝔰.FixerFactors}
    {S : Set 𝔰.UnipotentParams}
    (h : ∀ (hU : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (q : 𝔰.UnipotentParams), q ∈ S →
      (hU, ⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩) ∈ 𝔅) :
    ENNReal.ofReal (𝔰.openCellConst * c ^ (𝔰.k - 1)) *
        ((volume : Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) Set.univ * volume S) ≤
      𝔰.fixerMeasure c 𝔅 := by
  set f : 𝔰.UnipotentParams → (𝔰.middleGram (1 : ℂ)).besselU0 :=
    fun q ↦ ⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩ with hf
  have hfm : Measurable f := (continuous_unipotentOf.subtype_mk _).measurable
  set T := f '' S
  have h1 : volume S ≤ 𝔰.besselHaar₀ T := by
    calc volume S ≤ volume (f ⁻¹' T) := measure_mono (Set.subset_preimage_image f S)
      _ ≤ (volume.map f) T := Measure.le_map_apply hfm.aemeasurable T
      _ = 𝔰.besselHaar₀ T := by rw [hf]; rfl
  have hsub : (Set.univ : Set (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) ×ˢ T ⊆ 𝔅 := by
    rintro ⟨hU, u⟩ ⟨-, q, hq, rfl⟩
    exact h hU q hq
  rw [New.Shape.fixerMeasure, smul_apply, smul_eq_mul]
  gcongr
  calc (volume : Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) Set.univ * volume S
      ≤ (volume : Measure (U (1 : Matrix 𝔰.κ 𝔰.κ ℂ))) Set.univ * 𝔰.besselHaar₀ T := by gcongr
    _ = (volume.prod 𝔰.besselHaar₀) (Set.univ ×ˢ T) := (Measure.prod_prod _ _).symm
    _ ≤ _ := measure_mono hsub

end New.Strip34.Cover
