module

public import Strip.New.Strip.Cover.SliceAdapt
public import Strip.New.Strip.Cover.FixerChart

set_option autoImplicit false

/-! # The concrete `SliceShear` in the `k₀z` chart, and the fixer columns

* `sliceShearK`: `SliceShear` at a slice base `b : SliceBase D γ`, in the `k₀z` chart:
  `𝒜̂(z) = sliceMatP γ_Z (k₀ z)` (`γ_Z = gramSection b.Z`), `W(z) = Z⁻¹𝒜̂(z)`; `r2_le` is Cor 2.4
  at `γ_Z` through `SliceBase.slice_iff`.
* `exists_fixerCols_of_mem_besselFixer` (Lemma 4.0, the column form of `𝖴⁰ ⋊ U(κ)`): every
  `f ∈ besselFixer` has `f E = E`, `f X = X H + E Y`, `f D = D + X B + E C` with `H` unitary.
* `hatY_k₀_mul_fixer`: Lemma 4.0 (2) in the `k₀z` chart: for `x` with `t ∈ besselFixer`,
  `Ŷ_Z(k₀ t z)·H⁻¹ = Ŷ_Z(k₀ z) + A_t` (offset depending on `t` only), with
  `f⁻¹ = k₀ t k₀⁻¹`.
* `canonY_k₀_mul_fixer`, `chartS_k₀_mul_fixer`: the `𝒴`/`S′_Q` charts at `k₀ t z`.
-/

@[expose] public section

noncomputable section
open Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

/-! ### The fixer on the columns -/

section Cols

variable {𝔰 : Shape}

lemma embedH_mul_isotropicCols (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (embedH h).val.val * 𝔰.isotropicCols = 𝔰.isotropicCols := by
  simp [coe_embedH, actOnCols, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    inclMatrix_gram_eq_zero]

lemma embedH_mul_dualCols (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (embedH h).val.val * 𝔰.dualCols = 𝔰.dualCols := by
  simp [coe_embedH, actOnCols, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
    inclMatrix_gram_eq_zero]

/-- **The fixer columns** (`f = u(q)·h`): every `f ∈ besselFixer` acts on the frame
columns by `f E = E`, `f X = X H + E Y`, `f D = D + X B + E C`, with `H ∈ U(κ)`. -/
theorem exists_fixerCols_of_mem_besselFixer {f : 𝔰.G₁} (hf : f ∈ besselFixer) :
    ∃ (H Hi : Matrix 𝔰.κ 𝔰.κ ℂ) (Y : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ) (B : Matrix 𝔰.κ (Fin 𝔰.ϱ) ℂ)
      (C : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ),
      H * Hi = 1 ∧ Hi * H = 1 ∧ Hᴴ * H = 1 ∧
      f.val.val * 𝔰.isotropicCols = 𝔰.isotropicCols ∧
      f.val.val * 𝔰.definiteCols = 𝔰.definiteCols * H + 𝔰.isotropicCols * Y ∧
      f.val.val * 𝔰.dualCols = 𝔰.dualCols + 𝔰.definiteCols * B + 𝔰.isotropicCols * C := by
  obtain ⟨q, h, hq⟩ := exists_embedH_eq_of_fix_frameCols
    (mul_frameCols_of_mem_besselFixer (inv_mem hf))
  -- `f⁻¹ u(q) = h`, so `f = u(q) h⁻¹`.
  have hinv : (embedH h)⁻¹ = embedH h⁻¹ := (map_inv (toBesselH 𝔰 1) h).symm
  have hf' : f = unipotentOf q * embedH h⁻¹ := by
    rw [← hinv, ← hq]; group
  have hu : (h⁻¹ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).val.val * h.val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  have hu' : h.val.val * (h⁻¹ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
  have hun : ((h⁻¹ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).val.val)ᴴ * (h⁻¹ : U _).val.val = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 (h⁻¹).property
  set H := (h⁻¹ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)).val.val
  have hval : f.val.val = (unipotentOf q).val.val * (embedH h⁻¹).val.val := by
    rw [hf']; rfl
  refine ⟨H, h.val.val, q.1 * H, -q.1ᴴ, skewOfReal q.2 - (2⁻¹ : ℂ) • (q.1 * q.1ᴴ), hu, hu', hun,
    ?_, ?_, ?_⟩
  · rw [hval, Matrix.mul_assoc, embedH_mul_isotropicCols, unipotentOf_mul_isotropicCols]
  · rw [hval, Matrix.mul_assoc, embedH_mul_definiteCols, ← Matrix.mul_assoc,
      unipotentOf_mul_definiteCols, Matrix.add_mul, Matrix.mul_assoc]
  · rw [hval, Matrix.mul_assoc, embedH_mul_dualCols, unipotentOf_mul_dualCols, Matrix.mul_neg]
    abel

end Cols

/-! ### The concrete `SliceShear` in the `k₀z` chart -/

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- **`SliceShear` in the `k₀z` chart**: `𝒜̂(z) = sliceMatP γ_Z (k₀ z)`, `W = Z⁻¹𝒜̂`. -/
noncomputable def sliceShearK (b : SliceBase D γ) {ρ' : ℝ} (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D) :
    SliceShear D ρ' b where
  p := sliceCols D.shape
  A z := sliceMatP (gramSection b.Z) (b.k₀ * z)
  measurable_A i j :=
    (measurable_sliceMatP_apply (gramSection b.Z) i j).comp (continuous_const.mul continuous_id).measurable
  col := sliceCol D.shape
  A_col z i a := by
    show (sliceMatN (gramSection b.Z) (b.k₀ * z)) i
      ((Fintype.equivFin _).symm ((Fintype.equivFin _) (Sum.inr a))) = b.Z i a
    rw [Equiv.symm_apply_apply]
    show realFrameGram (gramSection b.Z) i a = b.Z i a
    rw [realFrameGram_gramSection b.hZ]
  detZ_ne := det_ne_zero_of_mem_openCell b.hZ
  W z := b.Z⁻¹ * sliceMatP (gramSection b.Z) (b.k₀ * z)
  A_eq z := (Matrix.mul_nonsing_inv_cancel_left _ _
    (isUnit_iff_ne_zero.2 (det_ne_zero_of_mem_openCell b.hZ))).symm
  r2_le z hz hlen := by
    obtain ⟨hz', hlen'⟩ := (b.slice_iff ρ' z).1 ⟨hz, hlen⟩
    refine (shearR2_sliceMatP_le hρ hz' hlen').trans ?_
    rw [Rhat, mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : ρ' ^ 4 ≤ ρ D ^ 4 := pow_le_pow_left₀ (by linarith) hρρ 4
    have : ((D.shape.ϱ + 1 : ℕ) : ℝ) = (n D : ℝ) := rfl
    rw [this, ← pow_mul]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- `k₀ (t z) = f⁻¹ (k₀ z)` with `f = k₀ t⁻¹ k₀⁻¹ ∈ besselFixer`. -/
lemma k₀_mul_fixer (b : SliceBase D γ) {t : D.shape.G₁} (ht : t ∈ besselFixer) (z : D.shape.G₁) :
    (b.k₀ * t⁻¹ * b.k₀⁻¹) ∈ besselFixer ∧
      b.k₀ * (t * z) = (b.k₀ * t⁻¹ * b.k₀⁻¹)⁻¹ * (b.k₀ * z) :=
  ⟨mul_mem (mul_mem b.hk₀ (inv_mem ht)) (inv_mem b.hk₀), by group⟩

end New.Strip34.Cover
