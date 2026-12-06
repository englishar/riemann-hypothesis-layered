module

public import Strip.New.Strip.Cover.FinalSep

set_option autoImplicit false

/-! # Final integration: the tube of the chart-base lift is `u(S)U(κ)·closure Ω`

For the canonical lift (`k₀ = 1`, `t = fixerShift`, base `twistBase 1 S`, `S` compact):

* `image_inv_fixerShift_twistBase_one`: `{t(x)⁻¹ : x ∈ 𝔅} = baseG S = u(S)·U(κ)`;
* **`tubeCap_twistBase_one`**: `tubeCap fixerShift 𝔅 Ω = baseG S · closure Ω`;
* `fixerMeasure_twistBase_one`: `μ_c(𝔅) = C_c·fixerHaar(baseG S)` (inversion invariance);
* **`orbit_vol_tubeCap`**: the `orbit_vol` field of `SepLift` for this tube.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal
open scoped Pointwise

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

lemma image_inv_fixerShift_twistBase_one (S : Set D.shape.UnipotentParams) :
    (fun x ↦ (D.shape.fixerShift x)⁻¹) '' twistBase (1 : D.shape.G₁) S = baseG S := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [twistBase_eq] at hx
    simpa using hx
  · rintro ⟨q, hq, h, rfl⟩
    refine ⟨(h, ⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩), ?_, fixerShift_inv_eq _⟩
    rw [twistBase_eq]
    show (1 : D.shape.G₁) * (D.shape.fixerShift _)⁻¹ ∈ baseG S
    rw [one_mul, fixerShift_inv_eq]
    exact ⟨q, hq, h, rfl⟩

lemma baseG_subset_besselFixer (S : Set D.shape.UnipotentParams) :
    ∀ g ∈ baseG S, g ∈ (besselFixer : Subgroup D.shape.G₁) := by
  intro g hg
  rw [← image_inv_fixerShift_twistBase_one] at hg
  obtain ⟨x, -, rfl⟩ := hg
  exact inv_mem (fixerShift_mem_besselFixer x)

/-- **The tube of the chart-base lift**: `tubeCap fixerShift (twistBase 1 S) Ω = u(S)U(κ)·closure Ω`
for compact `S`. -/
theorem tubeCap_twistBase_one {S : Set D.shape.UnipotentParams} (hS : IsCompact S)
    (Ω : Set D.shape.G₁) :
    tubeCap D.shape.fixerShift (twistBase (1 : D.shape.G₁) S) Ω =
      Set.image2 (· * ·) (baseG S) (closure Ω) := by
  unfold tubeCap
  rw [image_inv_fixerShift_twistBase_one]
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal (Set.image2_subset subset_rfl subset_closure) ?_
    rw [Set.image2_mul]
    exact isClosed_closure.mul_left_of_isCompact (isCompact_baseG hS)
  · rintro _ ⟨g, hg, z, hz, rfl⟩
    exact map_mem_closure (continuous_const_mul g) hz
      (fun ω hω ↦ Set.mem_image2_of_mem hg hω)

/-- `μ_c(twistBase 1 S) = C_c·fixerHaar(u(S)U(κ))`. -/
theorem fixerMeasure_twistBase_one (c : ℝ) {S : Set D.shape.UnipotentParams} (hS : IsCompact S) :
    D.shape.fixerMeasure c (twistBase (1 : D.shape.G₁) S) =
      fixerConst D.shape c * fixerHaar D.shape (baseG S) := by
  have hG : MeasurableSet (baseG S) := (isCompact_baseG hS).isClosed.measurableSet
  have h := fixerMeasure_preimage_fixerShift (B := (baseG S)⁻¹) hG.inv c
  have e : fixerHaar D.shape (baseG S)⁻¹ = fixerHaar D.shape (baseG S) := by
    rw [← lintegral_indicator_one hG.inv, ← lintegral_indicator_one hG,
      ← lintegral_fixerHaar_inv (measurable_one.indicator hG)]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s⁻¹ ∈ baseG S
    · rw [Set.indicator_of_mem (show s ∈ (baseG S)⁻¹ from hs), Set.indicator_of_mem hs]
      rfl
    · rw [Set.indicator_of_notMem (show s ∉ (baseG S)⁻¹ from hs), Set.indicator_of_notMem hs]
  rw [← e, ← h, twistBase_eq]
  congr 1
  ext x
  simp

/-- **`orbit_vol` for the chart-base tube.** -/
theorem orbit_vol_tubeCap (c : ℝ) {S : Set D.shape.UnipotentParams} (hS : IsCompact S)
    (Ω : Set D.shape.G₁) :
    ∀ y ∈ tubeCap D.shape.fixerShift (twistBase (1 : D.shape.G₁) S) Ω,
      D.shape.fixerMeasure c (twistBase (1 : D.shape.G₁) S) ≤
        fixerConst D.shape c * fixerHaar D.shape
          {s | s * y ∈ tubeCap D.shape.fixerShift (twistBase (1 : D.shape.G₁) S) Ω} := by
  intro y hy
  rw [tubeCap_twistBase_one hS] at hy ⊢
  rw [fixerMeasure_twistBase_one c hS]
  exact mul_le_mul' le_rfl (fixerHaar_le_orbitSection
    (isCompact_baseG hS).isClosed.measurableSet (baseG_subset_besselFixer S) hy)

end New.Strip34.Cover
