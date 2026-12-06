module

public import Strip.New.Strip.Cover.TubeUntwist
public import Strip.New.Strip.Cover.LiftBaseK

set_option autoImplicit false

/-! # The `S`-fibre

`ℓ_Q s = skewCoords(Q(−sk s)Qᴴ)` is a linear isomorphism for invertible `Q`
(`skewChartL`, `skewChartL_injective`). Both the phiTube `S`-fibre and `baseS Q R_S` are
`ℓ_Q`-preimages, so (**`volume_sFibre_mul`**)
`vol{s | t − ℓ_Q s ∈ cell01} · (2R_S)^{ϱ²} = vol(baseS Q R_S)`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix ENNReal

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {ϱ : ℕ}

/-- `ℓ_Q s = skewCoords(Q·(−sk s)·Qᴴ)`. -/
def skewChartL (Q : Matrix (Fin ϱ) (Fin ϱ) ℂ) :
    Matrix (Fin ϱ) (Fin ϱ) ℝ →ₗ[ℝ] (Fin ϱ × Fin ϱ → ℝ) where
  toFun s := skewCoords (Q * (-skewOfReal s) * Qᴴ)
  map_add' s t := by
    funext p
    simp only [map_add, neg_add, Matrix.mul_add, Matrix.add_mul, skewCoords, Pi.add_apply,
      Matrix.add_apply]
    split_ifs <;> simp
  map_smul' r s := by
    funext p
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, skewCoords,
      Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, Matrix.mul_neg, Matrix.neg_mul]
    split_ifs <;> simp

lemma skewChartL_apply (Q : Matrix (Fin ϱ) (Fin ϱ) ℂ) (s : Matrix (Fin ϱ) (Fin ϱ) ℝ) :
    skewChartL Q s = skewCoords (Q * (-skewOfReal s) * Qᴴ) := rfl

lemma eq_zero_of_skewCoords_eq_zero {M : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hM : Mᴴ = -M)
    (h : skewCoords M = 0) : M = 0 := by
  have hji : ∀ i j, M j i = -star (M i j) := fun i j ↦ by
    have := congrFun (congrFun hM j) i
    simp only [conjTranspose_apply, Matrix.neg_apply] at this
    rw [this, neg_neg]
  have hc : ∀ i j, skewCoords M (i, j) = 0 := fun i j ↦ by rw [h]; rfl
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 := hc i j
    have h2 := hc j i
    simp only [skewCoords, hij, ite_true, not_lt.2 hij.le, ite_false] at h1 h2
    rw [hji i j] at h2
    simp at h2
    exact Complex.ext h1 h2
  · have h1 := hc i i
    simp only [skewCoords, lt_irrefl, ite_false] at h1
    have h3 := hji i i
    have hre : (M i i).re = 0 := by
      have := congrArg Complex.re h3; simp at this; linarith
    exact Complex.ext hre h1
  · have h1 := hc i j
    have h2 := hc j i
    simp only [skewCoords, hij, ite_true, not_lt.2 hij.le, ite_false] at h1 h2
    rw [hji i j] at h2
    simp at h2
    exact Complex.ext h2 h1

lemma skewChartL_injective {Q : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hQ : IsUnit Q.det) :
    Function.Injective (skewChartL Q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  have hsk : (Q * (-skewOfReal s) * Qᴴ)ᴴ = -(Q * (-skewOfReal s) * Qᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg,
      conjTranspose_skewOfReal]
    simp [Matrix.mul_assoc]
  have h0 := eq_zero_of_skewCoords_eq_zero hsk hs
  have hQh : IsUnit Qᴴ.det := by rw [det_conjTranspose]; exact hQ.star
  have hX : -skewOfReal s = 0 := by
    have e : -skewOfReal s = Q⁻¹ * (Q * (-skewOfReal s) * Qᴴ) * (Qᴴ)⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQh, Matrix.mul_one]
    rw [e, h0]; simp
  have : skewOfReal s = 0 := neg_eq_zero.1 hX
  rw [← skewCoords_skewOfReal (y := s), this, map_zero]

/-- `ℓ_Q` as a continuous linear equivalence. -/
def skewChartE {Q : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hQ : IsUnit Q.det) :
    Matrix (Fin ϱ) (Fin ϱ) ℝ ≃L[ℝ] (Fin ϱ × Fin ϱ → ℝ) :=
  (LinearEquiv.ofBijective (skewChartL Q) ⟨skewChartL_injective hQ,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_matrix])).1
      (skewChartL_injective hQ)⟩).toContinuousLinearEquiv

lemma volume_preimage_skewChart {Q : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hQ : IsUnit Q.det)
    {A : Set (Fin ϱ × Fin ϱ → ℝ)} (hA : MeasurableSet A) :
    volume {s | skewChartL Q s ∈ A} =
      Measure.addHaarScalarFactor (volume.map (skewChartE hQ)) volume * volume A := by
  have hm : Measurable (skewChartE hQ) := (skewChartE hQ).continuous.measurable
  have e := Measure.isAddLeftInvariant_eq_smul (volume.map (skewChartE hQ))
    (volume : Measure (Fin ϱ × Fin ϱ → ℝ))
  have h1 : volume {s | skewChartL Q s ∈ A} = (volume.map (skewChartE hQ)) A := by
    rw [Measure.map_apply hm hA]; rfl
  rw [h1]
  conv_lhs => rw [e]
  simp [smul_apply]

lemma volume_cellRefl (t : Fin ϱ × Fin ϱ → ℝ) :
    volume {u : Fin ϱ × Fin ϱ → ℝ | t - u ∈ cell01} = 1 := by
  have e : {u : Fin ϱ × Fin ϱ → ℝ | t - u ∈ cell01} =
      Set.univ.pi fun p ↦ Set.Ioc (t p - 1) (t p) := by
    ext u
    simp only [cell01, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Ico,
      Set.mem_Ioc, Pi.sub_apply]
    refine forall_congr' fun p ↦ ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e, volume_pi_pi]
  simp

lemma volume_box (RS : ℝ) (hRS : 0 ≤ RS) :
    volume {u : Fin ϱ × Fin ϱ → ℝ | ∀ p, |u p| ≤ RS} =
      ENNReal.ofReal (2 * RS) ^ Fintype.card (Fin ϱ × Fin ϱ) := by
  have e : {u : Fin ϱ × Fin ϱ → ℝ | ∀ p, |u p| ≤ RS} =
      Set.univ.pi fun _ ↦ Set.Icc (-RS) RS := by
    ext u; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_Icc, abs_le]
  rw [e, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ]
  congr 2; ring

/-- **The `S`-fibre against `baseS`**: `vol(fibre)·(2R_S)^{ϱ²} = vol(baseS Q R_S)`. -/
theorem volume_sFibre_mul {P : Parameters} {D : Data P}
    {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det) (t : CellIdx D → ℝ)
    {RS : ℝ} (hRS : 0 ≤ RS) :
    volume {s | t - skewChartL Q s ∈ cell01} *
        ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D) =
      volume (baseS (D := D) Q RS) := by
  have hA : MeasurableSet {u : CellIdx D → ℝ | t - u ∈ cell01} :=
    (measurable_const.sub measurable_id) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
  have hB : MeasurableSet {u : CellIdx D → ℝ | ∀ p, |u p| ≤ RS} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p ↦ measurableSet_le (measurable_pi_apply p).abs measurable_const
  have h1 := volume_preimage_skewChart hQ hA
  have h2 := volume_preimage_skewChart hQ hB
  have eB : baseS (D := D) Q RS = {s | skewChartL Q s ∈ {u : CellIdx D → ℝ | ∀ p, |u p| ≤ RS}} :=
    rfl
  have eF : {s | t - skewChartL Q s ∈ cell01} =
      {s | skewChartL Q s ∈ {u : CellIdx D → ℝ | t - u ∈ cell01}} := rfl
  rw [eB, h2, eF, h1, volume_cellRefl, volume_box RS hRS, mul_one]

end New.Strip34.Cover

