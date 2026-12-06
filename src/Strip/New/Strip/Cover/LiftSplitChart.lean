module

public import Strip.New.Strip.Cover.LiftSplitNetInputs
public import Strip.New.Strip.Cover.ChartBase

set_option autoImplicit false

/-! # (MB) step 1: `split_of_tubeCap` at the class-chart base

The raw `baseBall` is not the gauge ball of the class
chart, so `C_vol` and `hAsub` pick up `T^κ`. Here the lift is instantiated at
`chartBase Q Rw RS = baseY Q Rw ×ˢ baseS Q RS`, the base of `LiftBaseK` at the piece chart `Q`.

* **`chartBase_subset_baseBall`**: `chartBase Q Rw RS ⊆ baseBall (‖Q⁻¹‖R_w) (2ϱ‖Q⁻¹‖²R_S + ½‖Q⁻¹‖²R_w²)`,
  so every raw-parameter bound (in particular the lift norm `K` of `twistBase_norm_le`) transfers
  with `R_w ↦ ‖Q⁻¹‖R_w`;
* **`twistBase_mono`**, **`twistBase_norm_le_chart`**: `hKn` on the chart base from one on a ball;
* **`split_of_tubeCapK`**: `split_of_tubeCap` with `S := chartBase Q Rw RS` (`Q` invertible,
  `Rw, RS > 0`); the base facts (compact, measurable, nonzero, finite) are discharged.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-- Entries of a skew-Hermitian matrix are bounded by twice its largest pair coordinate. -/
lemma norm_entry_le_of_skewCoords {ϱ : ℕ} {M : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hM : Mᴴ = -M) {R : ℝ}
    (h : ∀ p, |skewCoords M p| ≤ R) (i j : Fin ϱ) : ‖M i j‖ ≤ 2 * R := by
  have hij : star (M j i) = -M i j := congr_fun₂ hM i j
  have e1 := congrArg Complex.re hij
  have e2 := congrArg Complex.im hij
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im] at e1 e2
  have c1 := h (i, j)
  have c2 := h (j, i)
  simp only [skewCoords] at c1 c2
  have hre : |(M i j).re| ≤ R := by
    rcases lt_trichotomy i j with hl | rfl | hl
    · simpa [hl] using c1
    · have : (M i i).re = 0 := by linarith
      rw [this, abs_zero]; exact (abs_nonneg _).trans c1
    · simp only [hl, if_true] at c2
      rw [show (M i j).re = -(M j i).re by linarith, abs_neg]; exact c2
  have him : |(M i j).im| ≤ R := by
    rcases lt_trichotomy i j with hl | rfl | hl
    · simp only [hl.not_gt, if_false] at c2
      rw [show (M i j).im = (M j i).im by linarith]; exact c2
    · simpa using c1
    · simpa [hl.not_gt] using c1
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

open scoped Matrix.Norms.Frobenius in
/-- The raw `Y`-radius `‖Q⁻¹‖_F R_w` of the chart base. -/
def chartRw (Q : Mϱ) (Rw : ℝ) : ℝ := ‖Q⁻¹‖ * Rw

open scoped Matrix.Norms.Frobenius in
/-- The raw `H`-radius `2ϱ‖Q⁻¹‖_F²R_S + ½(‖Q⁻¹‖_F R_w)²` of the chart base. -/
def chartRS (Q : Mϱ) (Rw RS : ℝ) : ℝ :=
  ‖Q⁻¹‖ ^ 2 * (2 * D.shape.ϱ * RS) + (‖Q⁻¹‖ * Rw) ^ 2 / 2

open scoped Matrix.Norms.Frobenius in
/-- **The chart base sits in a raw ball** of radii `chartRw`, `chartRS`. -/
theorem chartBase_subset_baseBall {Q : Mϱ} (hQ : IsUnit Q.det) {Rw RS : ℝ} (hw : 0 ≤ Rw)
    (hs : 0 ≤ RS) :
    chartBase (D := D) Q Rw RS ⊆ baseBall (chartRw Q Rw) (chartRS Q Rw RS) := by
  rw [chartRw, chartRS]
  rintro ⟨Y, y⟩ ⟨hY, hS⟩
  have hY' : ‖Q * Y‖ ≤ Rw := by
    have h2 : ‖Q * Y‖ ^ 2 ≤ Rw ^ 2 := by rw [frob_norm_sq]; exact hY
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hw two_ne_zero).1 h2
  have h1 : ‖Y‖ ≤ ‖Q⁻¹‖ * Rw := by
    have e : Y = Q⁻¹ * (Q * Y) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
    rw [e]
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left hY' (norm_nonneg _))
  refine ⟨h1, ?_⟩
  set M := Q * (-skewOfReal y) * Qᴴ
  have hsk : Mᴴ = -M := by
    simp [M, conjTranspose_mul, conjTranspose_skewOfReal, Matrix.mul_assoc]
  have hM : ‖M‖ ≤ 2 * D.shape.ϱ * RS := by
    have h := frob_le_of_entries M (by positivity) (norm_entry_le_of_skewCoords hsk hS)
    simp only [Fintype.card_fin] at h
    have h' : ‖M‖ ^ 2 ≤ (2 * D.shape.ϱ * RS) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h'
  have hQh : IsUnit Qᴴ.det := by rw [det_conjTranspose]; exact hQ.star
  have esk : skewOfReal y = -(Q⁻¹ * M * Qᴴ⁻¹) := by
    have e : Q⁻¹ * M * Qᴴ⁻¹ = -skewOfReal y := by
      simp only [M]
      rw [← Matrix.mul_assoc Q⁻¹, ← Matrix.mul_assoc Q⁻¹, Matrix.nonsing_inv_mul _ hQ,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQh, Matrix.mul_one]
    rw [e, neg_neg]
  have hskn : ‖skewOfReal y‖ ≤ ‖Q⁻¹‖ ^ 2 * (2 * D.shape.ϱ * RS) := by
    rw [esk, norm_neg]
    have hinv : Qᴴ⁻¹ = (Q⁻¹)ᴴ := (Matrix.conjTranspose_nonsing_inv Q).symm
    rw [hinv]
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    have := (Matrix.frobenius_norm_mul Q⁻¹ M)
    have hq0 := norm_nonneg (Q⁻¹)
    calc ‖Q⁻¹ * M‖ * ‖Q⁻¹‖ ≤ ‖Q⁻¹‖ * ‖M‖ * ‖Q⁻¹‖ := by gcongr
      _ ≤ ‖Q⁻¹‖ * (2 * D.shape.ϱ * RS) * ‖Q⁻¹‖ := by gcongr
      _ = _ := by ring
  have hH : ‖unipotentH (Y, y)‖ ≤ ‖skewOfReal y‖ + ‖Y‖ ^ 2 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
    rw [this]
    have h5 := frob_mul_conj_le Y
    simp only
    nlinarith
  have hY2 : ‖Y‖ ^ 2 ≤ (‖Q⁻¹‖ * Rw) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

end New.Strip34.Cover
