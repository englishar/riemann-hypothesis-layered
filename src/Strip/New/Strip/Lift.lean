module

public import Strip.New.Strip.PerLetter

set_option autoImplicit false

/-!
# The lift rows of stage 1 of the 3/4 port

-/

@[expose] public section

noncomputable section

namespace New.RealPlace

open Matrix MeasureTheory Measure Shape ENNReal Fin Fintype Floors.FloorGroups

variable {𝔰 : Shape}

/-! ## Lemma A1: right invariance of `fixerHaar` under the fixer -/

/-- An element of the fixer of the frame fixes the columns of the frame. -/
theorem mul_frameCols_of_mem_besselFixer {f : 𝔰.G₁} (hf : f ∈ besselFixer) :
    f.val.val * 𝔰.frameCols = 𝔰.frameCols := by
  simpa [besselFixer, Subgroup.mem_subgroupOf, Matrix.one_apply, inclMatrix, ← ext_iff,
    Matrix.mul_apply] using hf

/-- Every fixer element is `embedH h * u` with `u ∈ 𝖴⁰`. -/
theorem exists_embedH_mul_of_mem_besselFixer {f : 𝔰.G₁} (hf : f ∈ besselFixer) :
    ∃ (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (u : 𝔰.G₁), u ∈ besselU0 ∧ f = embedH h * u := by
  obtain ⟨q, h, hq⟩ := exists_embedH_eq_of_fix_frameCols (mul_frameCols_of_mem_besselFixer hf)
  exact ⟨h, (unipotentOf q)⁻¹, inv_mem (unipotentOf_mem_besselU0 q), by rw [← hq]; group⟩

/-- **Lemma A1.** The measure `fixerHaar 𝔰` on the fixer `𝖴⁰ H` of the frame is invariant under
right multiplication by fixer elements. -/
theorem lintegral_fixerHaar_mul_right {φ : 𝔰.G₁ → ENNReal} (hφ : Measurable φ) {f : 𝔰.G₁}
    (hf : f ∈ besselFixer) :
    ∫⁻ s, φ (s * f) ∂fixerHaar 𝔰 = ∫⁻ s, φ s ∂fixerHaar 𝔰 := by
  obtain ⟨h', u', hu', rfl⟩ := exists_embedH_mul_of_mem_besselFixer hf
  rw [lintegral_fixerHaar (by fun_prop), lintegral_fixerHaar hφ]
  -- `u h h' u' = u (h h' u' (h h')⁻¹) (h h')`.
  have h_inner (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      ∫⁻ u : besselU0, φ (u.val * embedH h * (embedH h' * u')) ∂𝔰.besselHaar₀ =
        ∫⁻ u : besselU0, φ (u.val * embedH (h * h')) ∂𝔰.besselHaar₀ := by
    have h_mem : embedH (h * h') * u' * (embedH (h * h'))⁻¹ ∈ besselU0 :=
      (besselS_le_normalizer_besselU0 (Shape.embedH_mem_besselS (𝔰 := 𝔰) (h * h')) u').mp hu'
    let v : (besselU0 (T := 𝔰.middleGram (1 : ℂ))) := ⟨_, h_mem⟩
    have := lintegral_mul_right_eq_self (μ := 𝔰.besselHaar₀)
      (fun u : besselU0 ↦ φ (u.val * embedH (h * h'))) v
    rw [← this]
    refine lintegral_congr fun u ↦ congrArg φ ?_
    simp only [v, Subgroup.coe_mul, map_mul]
    group
  simp_rw [h_inner]
  exact lintegral_mul_right_eq_self
    (fun h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦ ∫⁻ u : besselU0, φ (u.val * embedH h) ∂𝔰.besselHaar₀) h'

/-! ## The chart rows -/

section Chart

/-- The real-linear equivalence `M ↦ Z M` of complex matrices, for invertible `Z`. -/
def mulLeftEquiv (Z : 𝔰.FrameMatrix) (hZ : Z.det ≠ 0) : 𝔰.FrameMatrix ≃ₗ[ℝ] 𝔰.FrameMatrix :=
  LinearEquiv.ofLinearMap (mulLeftLinearMap (Fin (𝔰.ϱ + 1)) ℝ Z)
    (mulLeftLinearMap (Fin (𝔰.ϱ + 1)) ℝ Z⁻¹)
    (by ext M : 1; simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hZ)])
    (by ext M : 1; simp [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hZ)])

lemma det_mulLeftLinearMap_real (Z : 𝔰.FrameMatrix) :
    (mulLeftLinearMap (Fin (𝔰.ϱ + 1)) ℝ Z).det = ‖Z.det‖ ^ (2 * (𝔰.ϱ + 1)) := by
  have h := det_mulLeft_mulRight_real (n := Fin (𝔰.ϱ + 1)) Z (1 : 𝔰.FrameMatrix)
  have h_eq : mulRightLinearMap (Fin (𝔰.ϱ + 1)) ℝ (1 : 𝔰.FrameMatrix) ∘ₗ
      mulLeftLinearMap (Fin (𝔰.ϱ + 1)) ℝ Z = mulLeftLinearMap (Fin (𝔰.ϱ + 1)) ℝ Z := by
    ext M : 1; simp
  simpa [h_eq] using h

/-- **The chart Jacobian** : for a measure-preserving real coordinate map `e` and invertible
`Z`, the chart `Y x = Z (1 + e x)` sends Lebesgue measure on a box to `|det Z|^{-2n}` times Lebesgue
measure on its image. -/
theorem map_restrict_chart (Z : 𝔰.FrameMatrix) (hZ : Z.det ≠ 0)
    (e : (𝔰.FrameCoord → ℝ) ≃L[ℝ] 𝔰.FrameMatrix) (he : MeasurePreserving e)
    (box : Set (𝔰.FrameCoord → ℝ)) :
    (volume.restrict box).map (fun x ↦ Z * (1 + e x)) =
      ENNReal.ofReal ((‖Z.det‖ ^ (2 * (𝔰.ϱ + 1)))⁻¹) •
        volume.restrict ((fun x ↦ Z * (1 + e x)) '' box) := by
  let L : 𝔰.FrameMatrix ≃L[ℝ] 𝔰.FrameMatrix := (mulLeftEquiv Z hZ).toContinuousLinearEquiv
  let Φ : (𝔰.FrameCoord → ℝ) ≃ₜ 𝔰.FrameMatrix :=
    (e.trans L).toHomeomorph.trans (Homeomorph.addLeft Z)
  have hΦ : ∀ x, Φ x = Z * (1 + e x) := fun x ↦ by
    simp [Φ, L, mulLeftEquiv, Matrix.mul_add]
  have h_fun : (fun x ↦ Z * (1 + e x)) = Φ := funext fun x ↦ (hΦ x).symm
  have h_emb : MeasurableEmbedding Φ := Φ.toMeasurableEquiv.measurableEmbedding
  have h_pos : 0 < ‖Z.det‖ ^ (2 * (𝔰.ϱ + 1)) := pow_pos (norm_pos_iff.2 hZ) _
  have h_map : (volume : Measure (𝔰.FrameCoord → ℝ)).map Φ =
      ENNReal.ofReal ((‖Z.det‖ ^ (2 * (𝔰.ϱ + 1)))⁻¹) • volume := by
    let Lₗ : 𝔰.FrameMatrix →ₗ[ℝ] 𝔰.FrameMatrix := mulLeftLinearMap (Fin (𝔰.ϱ + 1)) ℝ Z
    have hLc : Continuous Lₗ := Lₗ.continuous_of_finiteDimensional
    have h1 : (Φ : (𝔰.FrameCoord → ℝ) → 𝔰.FrameMatrix) = (Homeomorph.addLeft Z) ∘ Lₗ ∘ e := by
      ext1 x; simp [hΦ, Lₗ, Matrix.mul_add]
    have hL : (volume : Measure 𝔰.FrameMatrix).map Lₗ =
        ENNReal.ofReal |(LinearMap.det Lₗ)⁻¹| • volume := by
      rw [New.volume_matrix_eq_pi]
      exact Measure.map_linearMap_addHaar_eq_smul_addHaar
        (E := Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → ℂ) volume (f := Lₗ)
        (fun h0 ↦ h_pos.ne' ((det_mulLeftLinearMap_real Z).symm.trans h0))
    rw [h1, ← Measure.map_map (Homeomorph.addLeft Z).continuous.measurable (hLc.measurable.comp e.continuous.measurable),
      ← Measure.map_map hLc.measurable e.continuous.measurable, he.map_eq, hL, Measure.map_smul]
    have hA : Measure.map (Homeomorph.addLeft Z) (volume : Measure 𝔰.FrameMatrix) = volume := by
      rw [New.volume_matrix_eq_pi]
      exact map_add_left_eq_self (volume : Measure (Fin (𝔰.ϱ + 1) → Fin (𝔰.ϱ + 1) → ℂ)) Z
    rw [hA]
    congr 2
    rw [show LinearMap.det Lₗ = ‖Z.det‖ ^ (2 * (𝔰.ϱ + 1)) from det_mulLeftLinearMap_real Z,
      abs_of_pos (inv_pos.2 h_pos)]
    exact (Homeomorph.addLeft Z).continuous.measurable.aemeasurable
  have h_r := h_emb.restrict_map volume (Φ '' box)
  rw [h_emb.injective.preimage_image] at h_r
  rw [h_fun, ← h_r, h_map, Measure.restrict_smul]

/-! ### Gram–Schmidt on the rows: `Z = L a κ` -/

section GramSchmidt

variable {m : ℕ}

open scoped ComplexOrder

end GramSchmidt

/-! ### The pivot product (Lemma 3.1) -/

section Pivot

variable {m : ℕ}

end Pivot

end Chart

/-! ## The Levi element `ℓ(α)` (Lemma 6.1) -/

section Levi

open Floors Fin FloorGroups

/-- The matrix of `ℓ(α)`: `e ↦ e α`, `e* ↦ e* α^{-ᴴ}`, identity on `x_i` and `z`. -/
def leviMatrix (α : GL (Fin 𝔰.ϱ) ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ :=
  1 + 𝔰.isotropicCols * ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) - 1) * 𝔰.isotropicColsᴴ +
    𝔰.dualCols * (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ - 1) * 𝔰.dualColsᴴ

lemma GL_inv_mul (α : GL (Fin 𝔰.ϱ) ℂ) :
    ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * α = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma GL_mul_inv (α : GL (Fin 𝔰.ϱ) ℂ) :
    (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

lemma leviMatrix_isometry (α : GL (Fin 𝔰.ϱ) ℂ) :
    (leviMatrix α)ᴴ * 𝔰.J₁ * leviMatrix α = 𝔰.J₁ := by
  have h1 := GL_inv_mul α
  have h2 : ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ *
      ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ = 1 := by
    rw [← conjTranspose_mul, h1, conjTranspose_one]
  simp [leviMatrix, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, J₁_eq, Matrix.mul_add,
    Matrix.add_mul, inclMatrix_gram_mul_eq_self, inclMatrix_gram_mul_eq_zero, conjTranspose_mul]
  have h2' : ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ *
      ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)⁻¹)ᴴ = 1 := by
    rw [← Matrix.coe_units_inv]; exact h2
  rw [← Matrix.mul_assoc ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ, h2', Matrix.one_mul]
  abel

/-- The Levi element `ℓ(α) ∈ G₁`. -/
def leviElement (α : GL (Fin 𝔰.ϱ) ℂ) : 𝔰.G₁ :=
  U.of IsHermitianUnit.isUnit (leviMatrix α) (leviMatrix_isometry α)

@[simp] lemma val_leviElement (α : GL (Fin 𝔰.ϱ) ℂ) :
    (leviElement α).val.val = leviMatrix α := rfl

/-- The parameters of `ℓ(α)⁻¹ u(q) ℓ(α)`: `(α⁻¹ Y, α⁻¹ S α^{-ᴴ})`. -/
def leviParams (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) : 𝔰.UnipotentParams :=
  (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * q.1,
    skewCoords (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * skewOfReal q.2 *
      (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ))

lemma skewOfReal_leviParams (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) :
    skewOfReal (leviParams α q).2 = ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * skewOfReal q.2 *
      (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ := by
  refine skewOfReal_skewCoords ?_
  simp [conjTranspose_mul, conjTranspose_skewOfReal, Matrix.mul_assoc]

/-- **Lemma 6.1, conjugation**: `ℓ(α) u(leviParams α q) = u(q) ℓ(α)`. -/
theorem leviElement_mul_unipotentOf (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) :
    leviElement α * unipotentOf (leviParams α q) = unipotentOf q * leviElement α := by
  refine Subtype.ext (Units.ext ?_)
  have h1 := GL_inv_mul α
  have h3 := GL_mul_inv α
  have h2 : ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ *
      ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ = 1 := by
    rw [← conjTranspose_mul, h1, conjTranspose_one]
  have hS := skewOfReal_leviParams α q
  change leviMatrix α * (unipotentOf (leviParams α q)).val.val =
    (unipotentOf q).val.val * leviMatrix α
  rw [val_unipotentOf_coe, val_unipotentOf_coe, hS]
  have hd : IsUnit ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 α.isUnit
  have hd' : IsUnit ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ.det := by
    rw [det_conjTranspose]; exact hd.star
  have e1 : ∀ X : Matrix (Fin 𝔰.ϱ) 𝔰.BesselIndex ℂ,
      (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)⁻¹ * X) = X :=
    fun X ↦ Matrix.mul_nonsing_inv_cancel_left _ _ hd
  have e2 : ∀ X : Matrix (Fin 𝔰.ϱ) 𝔰.BesselIndex ℂ,
      ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ * ((((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ)⁻¹ * X) = X :=
    fun X ↦ Matrix.mul_nonsing_inv_cancel_left _ _ hd'
  simp [leviParams, leviMatrix, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, inclMatrix_gram_mul_eq_self, inclMatrix_gram_mul_eq_zero,
    conjTranspose_mul, conjTranspose_nonsing_inv, e1, e2]
  simp only [conjTranspose_mul, conjTranspose_nonsing_inv, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_right _ _ hd, Matrix.mul_smul]
  abel

/-- `ℓ(α)` commutes with `embedH h`. -/
theorem leviElement_mul_embedH (α : GL (Fin 𝔰.ϱ) ℂ) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    leviElement α * embedH h = embedH h * leviElement α := by
  refine Subtype.ext (Units.ext ?_)
  change leviMatrix α * (embedH h).val.val = (embedH h).val.val * leviMatrix α
  rw [coe_embedH]
  simp [leviMatrix, actOnCols, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, inclMatrix_gram_mul_eq_self, inclMatrix_gram_mul_eq_zero]
  abel

/-- The real-linear map `Y ↦ α⁻¹ Y` on the first parameter. -/
def leviParams₁ (α : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ →ₗ[ℝ] Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ :=
  mulLeftLinearMap 𝔰.κ ℝ ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)

/-- The real-linear map `T ↦ skewCoords (α⁻¹ skewOfReal T α^{-ᴴ})` on the second parameter. -/
def leviParams₂ (α : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ →ₗ[ℝ] Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ :=
  skewCoords ∘ₗ LinearMap.mulLeftRight ℝ
      ((((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴᴴ,
        (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ) ∘ₗ skewOfReal

lemma leviParams_eq (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams) :
    leviParams α q = (leviParams₁ α q.1, leviParams₂ α q.2) := by
  simp [leviParams, leviParams₁, leviParams₂, Matrix.mul_assoc]

lemma det_leviParams₁ (α : GL (Fin 𝔰.ϱ) ℂ) :
    (leviParams₁ α).det =
      ‖(((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k) := by
  have h := det_mulLeft_mulRight_real (n := 𝔰.κ)
    ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (1 : Matrix 𝔰.κ 𝔰.κ ℂ)
  have h_eq : mulRightLinearMap (Fin 𝔰.ϱ) ℝ (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ∘ₗ
      mulLeftLinearMap 𝔰.κ ℝ ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) =
      leviParams₁ α := by
    ext M : 1; simp [leviParams₁]
  rw [h_eq] at h
  simpa [Shape.k] using h

lemma abs_det_leviParams₂ (α : GL (Fin 𝔰.ϱ) ℂ) :
    |(leviParams₂ α).det| =
      ‖(((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.ϱ) := by
  have h := abs_det_skew_congruence (V := Fin 𝔰.ϱ → Fin 𝔰.ϱ → ℝ)
    (Matrix.ofLinearEquiv ℝ).symm
    (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ
    (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hc : ∀ f : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ →ₗ[ℝ] Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ,
      ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ f ∘ₗ
        (Matrix.ofLinearEquiv ℝ).toLinearMap).det = f.det := fun f ↦ by
    rw [← LinearMap.comp_assoc]
    exact LinearMap.det_conj f (Matrix.ofLinearEquiv ℝ).symm
  have h2 : ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ
      (Matrix.ofLinearEquiv ℝ).toLinearMap : (Fin 𝔰.ϱ → Fin 𝔰.ϱ → ℝ) →ₗ[ℝ] _) = LinearMap.id := by
    ext; simp
  rw [show (Matrix.ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ skewCoords ∘ₗ
      LinearMap.mulLeftRight ℝ ((((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴᴴ,
        (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ) ∘ₗ skewOfReal ∘ₗ
      (Matrix.ofLinearEquiv ℝ).toLinearMap = (Matrix.ofLinearEquiv ℝ).symm.toLinearMap ∘ₗ
        leviParams₂ α ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap from rfl, hc, h2,
    LinearMap.det_id, abs_one, mul_one] at h
  simpa [det_conjTranspose] using h

lemma norm_det_GL_inv (α : GL (Fin 𝔰.ϱ) ℂ) :
    ‖(((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ =
      ‖((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖⁻¹ := by
  rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]

lemma norm_det_GL_pos (α : GL (Fin 𝔰.ϱ) ℂ) : 0 < ‖((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ :=
  norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 α.isUnit).ne_zero

/-- **Lemma 6.1, Jacobian**: `θ_α : q ↦ leviParams α q` scales Lebesgue measure on the parameters of
`𝖴⁰` by `|det α|^{-(2k+2ϱ)}`. -/
theorem lintegral_leviParams {F : 𝔰.UnipotentParams → ENNReal} (hF : Measurable F)
    (α : GL (Fin 𝔰.ϱ) ℂ) :
    ∫⁻ q, F (leviParams α q) =
      ENNReal.ofReal (‖((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) *
        ∫⁻ q, F q := by
  set δ := ‖((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖
  have hδ : 0 < δ := norm_det_GL_pos α
  have hA₁ : (volume : Measure (Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ)).map (leviParams₁ α) =
      ENNReal.ofReal (δ ^ (2 * 𝔰.k)) • volume := by
    have hdet : (leviParams₁ α).det = (δ ^ (2 * 𝔰.k))⁻¹ := by
      rw [det_leviParams₁, norm_det_GL_inv, inv_pow]
    have hne : (leviParams₁ α).det ≠ 0 := by rw [hdet]; positivity
    rw [New.volume_matrix_eq_pi]
    refine (Measure.map_linearMap_addHaar_eq_smul_addHaar (E := Fin 𝔰.ϱ → 𝔰.κ → ℂ) volume
      (f := leviParams₁ α) hne).trans ?_
    congr 2
    have : (LinearMap.det (leviParams₁ α))⁻¹ = δ ^ (2 * 𝔰.k) := by rw [hdet, inv_inv]
    convert abs_of_pos (show 0 < δ ^ (2 * 𝔰.k) by positivity) using 2
    exact this
  have hA₂ : (volume : Measure (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ)).map (leviParams₂ α) =
      ENNReal.ofReal (δ ^ (2 * 𝔰.ϱ)) • volume := by
    have hdet : |(leviParams₂ α).det| = (δ ^ (2 * 𝔰.ϱ))⁻¹ := by
      rw [abs_det_leviParams₂, norm_det_GL_inv, inv_pow]
    have hne : (leviParams₂ α).det ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hdet; exact (inv_pos.2 (pow_pos hδ _)).ne' hdet.symm
    rw [New.volume_matrix_eq_pi]
    refine (Measure.map_linearMap_addHaar_eq_smul_addHaar (E := Fin 𝔰.ϱ → Fin 𝔰.ϱ → ℝ) volume
      (f := leviParams₂ α) hne).trans ?_
    congr 2
    convert (congrArg (·⁻¹) hdet).trans (inv_inv _) using 1
    exact abs_inv _
  have hm₁ : Measurable (leviParams₁ α) := (leviParams₁ α).continuous_of_finiteDimensional.measurable
  have hm₂ : Measurable (leviParams₂ α) := (leviParams₂ α).continuous_of_finiteDimensional.measurable
  have h_eq : (fun q ↦ F (leviParams α q)) = F ∘ Prod.map (leviParams₁ α) (leviParams₂ α) := by
    ext q; rw [leviParams_eq]; rfl
  rw [h_eq]
  change ∫⁻ q, F (Prod.map (leviParams₁ α) (leviParams₂ α) q)
      ∂((volume : Measure (Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ)).prod
        (volume : Measure (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ))) =
    _ * ∫⁻ q, F q ∂((volume : Measure (Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ)).prod
        (volume : Measure (Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℝ)))
  rw [← lintegral_map hF (hm₁.prodMap hm₂), ← Measure.map_prod_map _ _ hm₁ hm₂, hA₁, hA₂,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure,
    ← ENNReal.ofReal_mul (by positivity), ← pow_add, mul_comm, smul_eq_mul]

lemma fixerShift_mul_leviElement (α : GL (Fin 𝔰.ϱ) ℂ) (q : 𝔰.UnipotentParams)
    (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    (unipotentOf q * embedH h)⁻¹ * leviElement α =
      leviElement α * (unipotentOf (leviParams α q) * embedH h)⁻¹ := by
  have key : unipotentOf q * embedH h * leviElement α =
      leviElement α * (unipotentOf (leviParams α q) * embedH h) := by
    rw [mul_assoc, ← leviElement_mul_embedH, ← mul_assoc, ← leviElement_mul_unipotentOf,
      mul_assoc]
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, key]
  group

/-- **Lemma 6.1 on the fixer measure** ((H-box) of the
reordered lift): right translation of `k_ω` by `ℓ(α)` is left translation after the change of
variables `θ_α`, at the price `|det α|^{2k+2ϱ}`. -/
theorem lintegral_fixerMeasure_mul_leviElement (α : GL (Fin 𝔰.ϱ) ℂ) (c : ℝ)
    {w : 𝔰.G₁ → ENNReal} (hw : Measurable w) :
    ∫⁻ ω, w (𝔰.fixerShift ω * leviElement α) ∂𝔰.fixerMeasure c =
      ENNReal.ofReal (‖((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) *
        ∫⁻ ω, w (leviElement α * 𝔰.fixerShift ω) ∂𝔰.fixerMeasure c := by
  have hm1 : Measurable fun ω : 𝔰.FixerFactors ↦ w (𝔰.fixerShift ω * leviElement α) :=
    hw.comp (𝔰.measurable_fixerShift.mul_const _)
  have hm2 : Measurable fun ω : 𝔰.FixerFactors ↦ w (leviElement α * 𝔰.fixerShift ω) :=
    hw.comp (𝔰.measurable_fixerShift.const_mul _)
  have hu : Measurable fun q : 𝔰.UnipotentParams ↦
      (⟨unipotentOf q, unipotentOf_mem_besselU0 q⟩ : (𝔰.middleGram (1 : ℂ)).besselU0) :=
    (continuous_unipotentOf.subtype_mk _).measurable
  have inner : ∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      ∫⁻ u, w (𝔰.fixerShift (h, u) * leviElement α) ∂𝔰.besselHaar₀ =
        ENNReal.ofReal (‖((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) *
          ∫⁻ u, w (leviElement α * 𝔰.fixerShift (h, u)) ∂𝔰.besselHaar₀ := by
    intro h
    simp only [Shape.besselHaar₀]
    rw [lintegral_map (f := fun u ↦ w (𝔰.fixerShift (h, u) * leviElement α))
        (hm1.comp (measurable_const.prodMk measurable_id)) hu,
      lintegral_map (f := fun u ↦ w (leviElement α * 𝔰.fixerShift (h, u)))
        (hm2.comp (measurable_const.prodMk measurable_id)) hu]
    simp only [Shape.fixerShift, fixerShift_mul_leviElement]
    exact lintegral_leviParams (F := fun q ↦ w (leviElement α * (unipotentOf q * embedH h)⁻¹))
      (hw.comp (measurable_const.mul
        (continuous_unipotentOf.mul continuous_const).inv.measurable)) α
  rw [Shape.fixerMeasure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  simp_rw [inner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- **(H-box) for the reordered lift**: if `σ x = σ₀ x ℓ(α x)`
satisfies (H-box) with constant `𝔳` over the whole fixer, then the reordered lift
`Σ(x, ω) = σ₀ x k_ω ℓ(α x)` satisfies (H-box) on any `𝔅` with constant `J 𝔳`, where
`|det α(x)|^{2k+2ϱ} ≤ J` on the box. -/
theorem hBox_reordered {box : Set (𝔰.FrameCoord → ℝ)} (hbox : MeasurableSet box) {σ₀ : (𝔰.FrameCoord → ℝ) → 𝔰.G₁}
    {α : (𝔰.FrameCoord → ℝ) → GL (Fin 𝔰.ϱ) ℂ} {c : ℝ} {J 𝔳 : ENNReal} (hJ_top : J ≠ ⊤)
    (hJ : ∀ x ∈ box,
      ENNReal.ofReal (‖((α x : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) ≤ J)
    (𝔅 : Set 𝔰.FixerFactors) {w : 𝔰.G₁ → ENNReal} (hw : Measurable w)
    (h_box : ∫⁻ x in box, ∫⁻ ω, w (σ₀ x * leviElement (α x) * 𝔰.fixerShift ω)
      ∂𝔰.fixerMeasure c ≤ 𝔳 * ∫⁻ g, w g ∂besselQuotMeasure) :
    ∫⁻ x in box, ∫⁻ ω in 𝔅, w (σ₀ x * 𝔰.fixerShift ω * leviElement (α x)) ∂𝔰.fixerMeasure c ≤
      J * 𝔳 * ∫⁻ g, w g ∂besselQuotMeasure := by
  calc _ ≤ ∫⁻ x in box, J * ∫⁻ ω, w (σ₀ x * leviElement (α x) * 𝔰.fixerShift ω)
        ∂𝔰.fixerMeasure c := by
        refine setLIntegral_mono' hbox fun x hx ↦ ?_
        calc _ ≤ ∫⁻ ω, w (σ₀ x * 𝔰.fixerShift ω * leviElement (α x)) ∂𝔰.fixerMeasure c :=
              setLIntegral_le_lintegral _ _
          _ = _ := by
              simp_rw [mul_assoc (σ₀ x)]
              exact lintegral_fixerMeasure_mul_leviElement (α x) c
                (w := fun g ↦ w (σ₀ x * g)) (hw.comp (measurable_const_mul _))
          _ ≤ _ := by simp_rw [← mul_assoc]; gcongr; exact hJ x hx
    _ = J * ∫⁻ x in box, ∫⁻ ω, w (σ₀ x * leviElement (α x) * 𝔰.fixerShift ω)
        ∂𝔰.fixerMeasure c := lintegral_const_mul' _ _ hJ_top
    _ ≤ _ := by rw [mul_assoc]; gcongr

end Levi

/-! ## The (MB) lemmas -/

section MB

open Floors Fin FloorGroups

/-- `C_w`: the first `ϱ` columns of `Z(w γ_Z)^{-ᴴ}`. -/
def dualCoeff (Z : 𝔰.FrameMatrix) (w : 𝔰.G₁) : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) ℂ :=
  ((realFrameGram (w * gramSection Z))ᴴ⁻¹).submatrix id castSucc

/-- The coefficient matrix `½ Z⁻¹_{i,n} Z^{-ᴴ}_{n,a}` of OCB:265. -/
def cornerK (Z : 𝔰.FrameMatrix) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  Matrix.of fun i a ↦ 2⁻¹ * Z⁻¹ i.castSucc (.last 𝔰.ϱ) * Zᴴ⁻¹ (.last 𝔰.ϱ) a.castSucc

/-- **OCB:265 in matrix form**: `z⁻¹ D* = (w γ_Z z)⁻¹ F C_w + z⁻¹ E K_Z`. -/
lemma inv_mul_dualCols_eq {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {w : 𝔰.G₁} (hw : w ∈ besselU)
    (z : 𝔰.G₁) :
    (z⁻¹ : 𝔰.G₁).val.val * 𝔰.dualCols =
      (w * (gramSection Z * z))⁻¹.val.val * 𝔰.frameCols * dualCoeff Z w +
        (z⁻¹ : 𝔰.G₁).val.val * 𝔰.isotropicCols * cornerK Z := by
  ext x a
  have h := congrArg (fun v : EuclideanSpace ℂ 𝔰.BesselIndex ↦ v x)
    (New.inv_apply_eStar_eq_sum_frameVector hZ hw z a)
  simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frameVector] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, inclMatrix, submatrix_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, dualCoeff,
    cornerK, Matrix.of_apply, id] at h ⊢
  rw [h]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Shape.besselFrame, mul_comm, mul_left_comm]

lemma isotropicCols_eq_frameCols_mul :
    𝔰.isotropicCols = 𝔰.frameCols * inclMatrix ℂ (castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1)) := by
  ext x a
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.besselFrame]

lemma conjTranspose_dualCols_J₁ : 𝔰.dualColsᴴ * 𝔰.J₁ = 𝔰.isotropicColsᴴ := by
  ext a (b | (k | ⟨⟩) | b) <;>
    simp [splitGram, middleGram, inclMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]

section Loewner

open Norms.L2Operator

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

lemma norm_star_dotProduct_le (u v : n → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
  exact norm_inner_le_norm _ _

end Loewner

open Norms.L2Operator in
/-- The operator norm of an element of `G₁` and of its inverse agree (`g⁻¹ = J gᴴ J`). -/
lemma norm_inv_val_le (g : 𝔰.G₁) : ‖(g⁻¹ : 𝔰.G₁).val.val‖ ≤ ‖g.val.val‖ := by
  have h : (g⁻¹ : 𝔰.G₁).val.val = 𝔰.J₁ * (g.val.val)ᴴ * 𝔰.J₁ := by
    have hu : (g.val.val)ᴴ * 𝔰.J₁ * g.val.val = 𝔰.J₁ := mem_unitaryGroupOf_iff.1 g.prop
    have hJ : 𝔰.J₁ * 𝔰.J₁ = 1 := IsHermitianInvolution.mul_self
    have hg : g.val.val * (g⁻¹ : 𝔰.G₁).val.val = 1 := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    calc (g⁻¹ : 𝔰.G₁).val.val = 𝔰.J₁ * ((g.val.val)ᴴ * 𝔰.J₁ * g.val.val) *
          (g⁻¹ : 𝔰.G₁).val.val := by rw [hu, hJ, Matrix.one_mul]
      _ = 𝔰.J₁ * (g.val.val)ᴴ * 𝔰.J₁ := by
          simp only [Matrix.mul_assoc, hg, Matrix.mul_one]
  rw [h]
  calc ‖𝔰.J₁ * (g.val.val)ᴴ * 𝔰.J₁‖ ≤ ‖𝔰.J₁‖ * ‖(g.val.val)ᴴ‖ * ‖𝔰.J₁‖ :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ = ‖g.val.val‖ := by rw [norm_J₁, l2_opNorm_conjTranspose]; ring

end MB

end New.RealPlace

namespace New

section TheoremAGen

open MeasureTheory Matrix Real Fintype Set Function RealPlace Norms.L2Operator

variable {𝔰 : Shape} {I : Type} [Fintype I]

open ENNReal in
/-- **Theorem A for a general lift** `Σ(x, ω)`: the proof of
`New.RealPlace.lintegral_lift_integral_le` with `σ x * k_ω` replaced by `Σ x ω` in (H-der), (H-box)
and the conclusion. This is the form the reordered lift `Σ(x, ω) = σ(x) k_{θ_{m(x)} ω}` uses. -/
theorem RealPlace.lintegral_lift_integral_le_gen [DecidableEq I]
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    {B : 𝔰.EntryIndex → ℝ} {𝔇 : ENNReal} {R_A c : ℝ}
    (hF : HasSchurBoundPerLetterOn R_A F rep B 𝔇)
    {Lf : (𝔰.FrameCoord → ℝ) → 𝔰.FixerFactors → 𝔰.G₁} (hLf : Measurable ↿Lf) {ε : 𝔰.FrameCoord → ℝ}
    (hε : ∀ d, 0 < ε d) (hε_le : ∀ d, ε d ≤ 1)
    {𝔅 : Set 𝔰.FixerFactors} (h𝔅 : MeasurableSet 𝔅)
    {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {U' : Set (𝔰.FrameCoord → ℝ)} (hU' : IsOpen U') (h_box_sub : Icc 0 ε ⊆ U')
    (h_der : ∀ ω ∈ 𝔅, ∀ d x t, update x d t ∈ U' →
      ∃ A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
        HasDerivAt (fun s : ℝ ↦ ((Lf (update x d s) ω : 𝔰.G₁) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          ((Lf (update x d t) ω : 𝔰.G₁) * A) t ∧ ∀ d' c, ‖A d' c‖ ≤ 𝔵 d d' c)
    {𝔳 : ENNReal} (h_box : ∀ w : 𝔰.G₁ → ENNReal, Measurable w → besselS.FixesLeft w →
      ∫⁻ x in Icc 0 ε, ∫⁻ ω in 𝔅, w (Lf x ω) ∂𝔰.fixerMeasure c ≤
        𝔳 * ∫⁻ g, w g ∂besselQuotMeasure)
    {R : 𝔰.ConvolutionDerivIndex → ℝ} (hR : ∀ l, 0 < R l)
    {φ : 𝔰.G₁ → ℂ} (hφ : Measurable φ) (hφ_int : Integrable φ)
    (hφ_norm : ∀ y : 𝔰.G₁, φ y ≠ 0 → ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R_A)
    (hφ_rad : ∀ y : 𝔰.G₁, φ y ≠ 0 → ∀ l : 𝔰.ConvolutionDerivIndex,
      ‖y⁻¹.val l.1.1 l.2.2‖ * ‖y.val l.2.1 l.1.2‖ ≤ R l ^ 2) :
    ∫⁻ ω in 𝔅, ‖∫ y : 𝔰.G₁, φ y • F (Lf 0 ω * y)‖ₑ ^ 2 ∂𝔰.fixerMeasure c ≤
      𝔳 * ENNReal.ofReal (∏ d, 2 / ε d * (1 + card 𝔰.ConvolutionDerivIndex *
        ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2)) * 𝔇 *
        ∫⁻ y : 𝔰.G₁, ‖φ y‖ₑ ^ 2 := by
  obtain ⟨V, hFV, hV⟩ := hF
  have V_bessel (w : List 𝔰.EntryIndex) : IsBesselFunction rep (V w) := (hV w).1
  let ψ : List 𝔰.ConvolutionDerivIndex → 𝔰.G₁ → ℂ := convolutionWeightPL R φ
  have ψ_meas (i : List 𝔰.ConvolutionDerivIndex) : Measurable (ψ i) :=
    measurable_convolutionWeightPL R hφ i
  have norm_ψ_le (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) : ‖ψ i y‖ ≤ ‖φ y‖ :=
    norm_convolutionWeightPL_le hR hφ_rad i y
  have ψ_int (i : List 𝔰.ConvolutionDerivIndex) : Integrable (ψ i) :=
    hφ_int.mono (ψ_meas i).aestronglyMeasurable (.of_forall (norm_ψ_le i))
  have ψ_supp (i : List 𝔰.ConvolutionDerivIndex) (y : 𝔰.G₁) (hy : ψ i y ≠ 0) :
      ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R_A :=
    hφ_norm y fun h0 ↦ hy (convolutionWeightPL_eq_zero R i h0)
  let W (i : List 𝔰.ConvolutionDerivIndex) (g : 𝔰.G₁) : EuclideanSpace ℂ I :=
    ∫ y, ψ i y • V (i.map Prod.fst) (g * y)
  have W_meas (i : List 𝔰.ConvolutionDerivIndex) : Measurable (W i) :=
    ((((ψ_meas i).comp measurable_snd).smul
      ((V (i.map Prod.fst)).continuous.measurable.comp
        (measurable_fst.mul measurable_snd))).stronglyMeasurable.integral_prod_right').measurable
  have W_inv (i : List 𝔰.ConvolutionDerivIndex) :
      besselS.FixesLeft fun g : 𝔰.G₁ ↦ ‖W i g‖ₑ ^ 2 :=
    fun s hs g ↦ congrArg (· ^ 2)
      ((V_bessel (i.map Prod.fst)).enorm_integral_besselS_mul hs (ψ i) g)
  let f (i : List 𝔰.ConvolutionDerivIndex) (x : 𝔰.FrameCoord → ℝ) (ω : 𝔰.FixerFactors) :
      EuclideanSpace ℂ I := W i (Lf x ω)
  have hf_meas (i : List 𝔰.ConvolutionDerivIndex) : Measurable ↿(f i) :=
    (W_meas i).comp hLf
  let Λ (d : 𝔰.FrameCoord) (l : 𝔰.ConvolutionDerivIndex) : ℝ := R l ^ 2 * 𝔵 d l.2.2 l.2.1
  let β (l : 𝔰.ConvolutionDerivIndex) : ℝ := B l.1 ^ 2
  have h_deriv : ∀ᵐ ω ∂(𝔰.fixerMeasure c).restrict 𝔅, ∀ (i : List 𝔰.ConvolutionDerivIndex)
      (d : 𝔰.FrameCoord) (x : 𝔰.FrameCoord → ℝ) (t : ℝ), update x d t ∈ Icc 0 ε →
      ∃ f' : EuclideanSpace ℂ I, HasDerivAt (fun s : ℝ ↦ f i (update x d s) ω) f' t ∧
        ‖f'‖ ≤ ∑ l, Λ d l * ‖f (l :: i) (update x d t) ω‖ := by
    refine ae_restrict_of_forall_mem h𝔅 fun ω hω i d x t ht ↦ ?_
    let N : Set ℝ := (fun s ↦ update x d s) ⁻¹' U'
    have hN : N ∈ nhds t :=
      (hU'.preimage (continuous_const.update d continuous_id)).mem_nhds (h_box_sub ht)
    have hA : ∀ s ∈ N, ∃ A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
        HasDerivAt (fun s : ℝ ↦ ((Lf (update x d s) ω : 𝔰.G₁) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          ((Lf (update x d s) ω : 𝔰.G₁) * A) s ∧ ∀ d' c, ‖A d' c‖ ≤ 𝔵 d d' c :=
      fun s hs ↦ h_der ω hω d x s hs
    choose! A hA using hA
    obtain ⟨v, hv, hv_le⟩ := exists_hasDerivAt_integral_PL hR
      (fun w ↦ (V_bessel w).toIsBoundedMeasurable) (fun w ↦ (hV w).2.1) ψ_int i
      (γ := fun s ↦ Lf (update x d s) ω) hN hA
    exact ⟨v, hv, hv_le.trans_eq (Finset.sum_congr rfl fun l _ ↦ by simp only [Λ, f, W, ψ])⟩
  have hcard : card 𝔰.FrameCoord = 2 * 𝔰.n ^ 2 := by
    simp only [Shape.FrameCoord, Shape.n, card_prod, Fintype.card_fin, sq]
  have h_box' : ∀ i : List 𝔰.ConvolutionDerivIndex, i.length ≤ card 𝔰.FrameCoord →
      ∫⁻ x in Icc 0 ε, ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂(𝔰.fixerMeasure c).restrict 𝔅 ≤
        ENNReal.ofReal (i.map β).prod * (𝔳 * 𝔇 * ∫⁻ y, ‖φ y‖ₑ ^ 2) := by
    intro i hi
    have h_len : (i.map Prod.fst).length ≤ 2 * 𝔰.n ^ 2 := by rw [List.length_map]; omega
    have h_schur := (hV (i.map Prod.fst)).2.2 h_len (ψ i) (ψ_int i) (ψ_supp i)
    rw [List.map_map] at h_schur
    calc _ ≤ 𝔳 * ∫⁻ g, ‖W i g‖ₑ ^ 2 ∂besselQuotMeasure :=
          h_box _ ((W_meas i).eNorm.pow_const 2) (W_inv i)
      _ ≤ 𝔳 * (ENNReal.ofReal (i.map β).prod * 𝔇 * ∫⁻ y, ‖ψ i y‖ₑ ^ 2) := by
          gcongr; exact h_schur
      _ ≤ 𝔳 * (ENNReal.ofReal (i.map β).prod * 𝔇 * ∫⁻ y, ‖φ y‖ₑ ^ 2) := by
          gcongr with y
          exact eNorm_le_iff_norm_le.2 (norm_ψ_le i y)
      _ = _ := by ring
  have hβ : ∀ l, 0 ≤ β l := fun l ↦ sq_nonneg _
  have key := sobolev_trace_box f hf_meas hε hε_le hβ h_deriv h_box'
  calc _ = ∫⁻ ω, ‖f [] 0 ω‖ₑ ^ 2 ∂(𝔰.fixerMeasure c).restrict 𝔅 := by
        simp only [f, W, ψ, convolutionWeightPL, List.map_nil, ← hFV]
    _ ≤ _ := key
    _ = _ := by
        simp only [Λ, β, mul_pow]
        ring

/-! ## Theorem B for one cell -/

end TheoremAGen

end New
