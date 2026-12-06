module

public import Strip.New.Strip.Cover.TubePhi

set_option autoImplicit false

/-! # Undoing the `T_{k₀}` twist under `canonPull`

**`lintegral_canonPull_canonTk`**: for `k ∈ besselFixer` and measurable `φ`,
`∫⁻ canonPull (φ ∘ T_k) = ∫⁻ canonPull φ` (`measurePreserving_canonT` with `H = fcH k⁻¹`,
`Y₀ = fcY k⁻¹`, `g Y = skewCoords(skewM(Y·fcB k⁻¹) − skewM(fcC k⁻¹))`).
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix ENNReal

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {P : Parameters} {D : Data P}

/-- The real shear of `T_k` in the parameter chart. -/
def twistG (k : D.shape.G₁) (Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) :
    Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ :=
  New.skewCoords (n := Fin D.shape.ϱ) (skewM (Y * fcB k⁻¹) - skewM (fcC k⁻¹))

lemma canonPull_comp_canonTk (k : D.shape.G₁)
    (φ : CanonYS D → ℝ≥0∞) (q : D.shape.UnipotentParams) :
    canonPull (fun w ↦ φ (canonTk k w)) q =
      canonPull φ (q.1 * fcH k⁻¹ - fcY k⁻¹, q.2 + twistG k q.1) := by
  have hsk : (skewM (q.1 * fcB k⁻¹) - skewM (fcC k⁻¹))ᴴ =
      -(skewM (q.1 * fcB k⁻¹) - skewM (fcC k⁻¹)) := by
    rw [conjTranspose_sub, skewM_conjTranspose, skewM_conjTranspose]; abel
  show φ (canonTk k (q.1, -skewOfReal q.2)) = φ (_, -skewOfReal (q.2 + twistG k q.1))
  refine congrArg φ (Prod.ext rfl ?_)
  show -skewOfReal q.2 - skewM (q.1 * fcB k⁻¹) + skewM (fcC k⁻¹) = _
  rw [twistG, map_add, skewOfReal_skewCoords hsk]
  abel_nf

theorem lintegral_canonPull_canonTk {k : D.shape.G₁} (hk : k ∈ besselFixer)
    {φ : CanonYS D → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ q, canonPull (fun w ↦ φ (canonTk k w)) q = ∫⁻ q, canonPull φ q := by
  obtain ⟨h1, h2, -⟩ := fixerCols_spec (inv_mem hk)
  have hH : fcH k⁻¹ ∈ Matrix.unitaryGroup D.shape.κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; exact h1
  have hg : Measurable (twistG (D := D) k) := by
    unfold twistG
    refine (New.skewCoords (n := Fin D.shape.ϱ)).continuous_of_finiteDimensional.measurable.comp ?_
    refine Continuous.measurable ?_
    unfold skewM; fun_prop
  have hT := measurePreserving_canonT (𝔰 := D.shape) hH (fcY k⁻¹) hg
  simp_rw [canonPull_comp_canonTk]
  exact hT.lintegral_comp (measurable_canonPull hφ)

end New.Strip34.Cover
