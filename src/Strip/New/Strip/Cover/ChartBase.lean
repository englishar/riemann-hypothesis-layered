module

public import Strip.New.Strip.Cover.LiftBaseK
public import Strip.New.Strip.Cover.ClassPieceBall

set_option autoImplicit false

/-! # The class-chart base `chartBase Q Rw RS = baseY Q Rw ×ˢ baseS Q RS`

The lift base of `LiftBaseK` at the piece chart `Q` (`|QY|_F ≤ R_w`, `Q`-chart box of half-side
`R_S` on the `S`-part), as a set of unipotent parameters. For invertible `Q`:

* **`isCompact_chartBase`**: it is compact;
* **`volume_chartBase_ne_zero`** (`Rw, RS > 0`): it has positive volume.

Both follow from: the maps `Y ↦ QY` and `s ↦ skewCoords(Q(−sk s)Qᴴ)` are injective ℝ-linear maps
between finite-dimensional spaces, so preimages of compact sets are compact and preimages of open
neighbourhoods of `0` are nonempty open sets.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

/-- The class-chart base: `baseY Q Rw ×ˢ baseS Q RS`. -/
def chartBase (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (Rw RS : ℝ) :
    Set D.shape.UnipotentParams :=
  baseY (D := D) Q Rw ×ˢ baseS (D := D) Q RS

/-- Preimages of compact sets under an injective linear map of finite-dimensional spaces are
compact (closed inside the image of the set under a continuous left inverse). -/
lemma isCompact_preimage_of_injective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (hL : Function.Injective L) {C : Set F} (hC : IsCompact C) :
    IsCompact (L ⁻¹' C) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.2 hL)
  have hgc : Continuous g := LinearMap.continuous_of_finiteDimensional g
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  refine (hC.image hgc).of_isClosed_subset (hC.isClosed.preimage hLc) ?_
  intro x hx
  exact ⟨L x, hx, by simpa using LinearMap.congr_fun hg x⟩

/-- The `Y`-chart map `Y ↦ QY`. -/
def chartYL (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Matrix (Fin D.shape.ϱ) D.shape.κ ℂ →ₗ[ℝ] Matrix (Fin D.shape.ϱ) D.shape.κ ℂ where
  toFun Y := Q * Y
  map_add' := Matrix.mul_add Q
  map_smul' c Y := by simp

/-- The `S`-chart map `s ↦ skewCoords(Q(−sk s)Qᴴ)` (the pair coordinates of `ClassCells`). -/
def chartSL (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ →ₗ[ℝ] (Fin D.shape.ϱ × Fin D.shape.ϱ → ℝ) where
  toFun s := skewCoords (Q * (-skewOfReal s) * Qᴴ)
  map_add' a b := by
    ext p
    simp only [skewCoords, map_add, neg_add, Matrix.mul_add, Matrix.add_mul, Pi.add_apply,
      Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c s := by
    ext p
    simp only [skewCoords, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg, neg_smul,
      Pi.smul_apply, Matrix.smul_apply, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply,
      RingHom.id_apply]
    split_ifs <;> simp

lemma chartSL_apply (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (s) :
    chartSL (D := D) Q s = skewCoords (Q * (-skewOfReal s) * Qᴴ) := rfl

/-- A skew-Hermitian matrix with vanishing pair coordinates is zero. -/
lemma eq_zero_of_skewCoords_eq_zero {ϱ : ℕ} {M : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hM : Mᴴ = -M)
    (h : skewCoords M = 0) : M = 0 := by
  ext i j
  have hij : star (M j i) = -M i j := congr_fun₂ hM i j
  have hji : star (M i j) = -M j i := congr_fun₂ hM j i
  have c1 := congr_fun h (i, j)
  have c2 := congr_fun h (j, i)
  simp only [skewCoords, Pi.zero_apply] at c1 c2
  have e1 := congrArg Complex.re hij
  have e2 := congrArg Complex.im hij
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im] at e1 e2
  rw [Matrix.zero_apply]
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
  · rcases lt_trichotomy i j with hl | rfl | hl
    · simpa [hl] using c1
    · linarith
    · simp only [hl, if_true] at c2; linarith
  · rcases lt_trichotomy i j with hl | rfl | hl
    · simp only [hl.not_gt, if_false] at c2; linarith
    · simpa using c1
    · simpa [hl.not_gt] using c1

lemma chartYL_injective {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det) :
    Function.Injective (chartYL (D := D) Q) := by
  intro Y Y' h
  have h' : Q * Y = Q * Y' := h
  have := congrArg (Q⁻¹ * ·) h'
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ] using this

lemma chartSL_injective {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det) :
    Function.Injective (chartSL (D := D) Q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s hs
  rw [chartSL_apply] at hs
  have hsk : (Q * (-skewOfReal s) * Qᴴ)ᴴ = -(Q * (-skewOfReal s) * Qᴴ) := by
    simp [conjTranspose_mul, conjTranspose_skewOfReal, Matrix.mul_assoc]
  have h0 : Q * (-skewOfReal s) * Qᴴ = 0 := eq_zero_of_skewCoords_eq_zero hsk hs
  have hQh : IsUnit Qᴴ.det := by rw [det_conjTranspose]; exact hQ.star
  have h1 : -skewOfReal s = 0 := by
    have e : Q⁻¹ * (Q * (-skewOfReal s) * Qᴴ) * Qᴴ⁻¹ = -skewOfReal s := by
      rw [← Matrix.mul_assoc Q⁻¹, ← Matrix.mul_assoc Q⁻¹, Matrix.nonsing_inv_mul _ hQ,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQh, Matrix.mul_one]
    rw [← e, h0, Matrix.mul_zero, Matrix.zero_mul]
  have h2 : skewOfReal s = 0 := neg_eq_zero.1 h1
  rw [← New.skewCoords_skewOfReal (y := s), h2, map_zero]

lemma continuous_frobSq {m l : Type*} [Fintype m] [Fintype l] :
    Continuous (frobSq : Matrix m l ℂ → ℝ) := by
  unfold frobSq
  fun_prop

lemma baseY_eq (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (Rw : ℝ) :
    baseY (D := D) Q Rw = chartYL (D := D) Q ⁻¹' {M | frobSq M ≤ Rw ^ 2} := rfl

lemma baseS_eq (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (RS : ℝ) :
    baseS (D := D) Q RS =
      chartSL (D := D) Q ⁻¹' {M | ∀ p, |M p| ≤ RS} := rfl

lemma isCompact_frobSq_le {m l : Type*} [Fintype m] [Fintype l] (R : ℝ) :
    IsCompact {M : Matrix m l ℂ | frobSq M ≤ R ^ 2} := by
  have hbox : IsCompact ((Set.univ.pi fun _ : m ↦ Set.univ.pi fun _ : l ↦
      Metric.closedBall (0 : ℂ) |R|) : Set (Matrix m l ℂ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  refine hbox.of_isClosed_subset (isClosed_le continuous_frobSq continuous_const) ?_
  intro M hM i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  set N : Matrix m l ℂ := Matrix.of M
  have hN : frobSq N ≤ R ^ 2 := hM
  rw [← frob_norm_sq] at hN
  have : ‖N‖ ≤ |R| := by
    rw [← Real.sqrt_sq (norm_nonneg N), ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hN
  exact (norm_entry_le_frob N i j).trans this

lemma isCompact_box {m : Type*} [Fintype m] (R : ℝ) :
    IsCompact {M : m → ℝ | ∀ p, |M p| ≤ R} := by
  have : {M : m → ℝ | ∀ p, |M p| ≤ R} = Set.univ.pi fun _ ↦ Set.Icc (-R) R := by
    ext M; simp [abs_le, Set.mem_Icc, Pi.le_def, forall_and]
  rw [this]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- **The class-chart base is compact** (`Q` invertible). -/
theorem isCompact_chartBase {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det)
    (Rw RS : ℝ) : IsCompact (chartBase (D := D) Q Rw RS) := by
  refine IsCompact.prod ?_ ?_
  · rw [baseY_eq]
    exact isCompact_preimage_of_injective _ (chartYL_injective hQ) (isCompact_frobSq_le Rw)
  · rw [baseS_eq]
    exact isCompact_preimage_of_injective _ (chartSL_injective hQ) (isCompact_box RS)

/-- A set containing an open neighbourhood of `0` of a finite-dimensional space pulled back along a
linear map has positive volume. -/
lemma volume_preimage_ne_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [(volume : Measure E).IsOpenPosMeasure]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    (L : E →ₗ[ℝ] F) {U C : Set F} (hU : IsOpen U) (h0 : (0 : F) ∈ U) (hUC : U ⊆ C) :
    volume (L ⁻¹' C) ≠ 0 := by
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  refine fun h ↦ (hU.preimage hLc).measure_ne_zero volume ⟨0, by simpa using h0⟩ ?_
  exact measure_mono_null (Set.preimage_mono hUC) h

/-- **The class-chart base has positive volume** (`Rw, RS > 0`). -/
theorem volume_chartBase_ne_zero (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) {Rw RS : ℝ}
    (hw : 0 < Rw) (hs : 0 < RS) : volume (chartBase (D := D) Q Rw RS) ≠ 0 := by
  rw [chartBase, Measure.volume_eq_prod, Measure.prod_prod]
  refine mul_ne_zero ?_ ?_
  · rw [baseY_eq]
    refine volume_preimage_ne_zero _ (U := {M | frobSq M < Rw ^ 2})
      (isOpen_lt continuous_frobSq continuous_const) ?_ fun M (hM : frobSq M < Rw ^ 2) ↦ show frobSq M ≤ Rw ^ 2 from le_of_lt hM
    show frobSq (0 : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) < Rw ^ 2
    simp [frobSq]; positivity
  · rw [baseS_eq]
    refine volume_preimage_ne_zero _ (U := ⋂ p, {M | |M p| < RS})
      (isOpen_iInter_of_finite fun p ↦ isOpen_lt
        (by fun_prop : Continuous fun M : Fin D.shape.ϱ × Fin D.shape.ϱ → ℝ ↦ |M p|) continuous_const) ?_ ?_
    · simp [hs]
    · intro M hM p; exact le_of_lt (Set.mem_iInter.1 hM p)

end New.Strip34.Cover
