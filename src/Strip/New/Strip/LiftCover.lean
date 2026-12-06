module

public import Strip.New.Strip.Chart

set_option autoImplicit false

/-!
# Cell covers with a general lift (stage 1 of the 3/4 port)

Theorems A and B with the lift `σ x · k_ω` replaced by a
general jointly measurable `Lf x ω` with `Lf 0 ω = γ_Z k_ω`. The per-cell statement
`New.BesselSystem.isCutCellBound_of_lift` takes one lift datum and is independent of the cover, so a
cover may apply it once per shear class (a multi-base Theorem B′ would
sum it over the classes). `New.BesselSystem.CellLiftCoverGen` is the cover with one such datum per
cell; `New.BesselSystem.CellLiftCover.toGen` embeds the old `σ x · k_ω` form, and
`New.RealPlace.reorderedLift` with `reorderedLift_zero` and `hBox_reorderedLift` is the reordered
lift `γ_{Y x M(x)⁻¹} n(β x) k_ω ℓ(α x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Fintype Set Function

namespace New

open RealPlace Norms.L2Operator ENNReal ProbabilityTheory

variable {𝔰 : Shape}

namespace RealPlace

open Matrix Fin

lemma colEntries_zero : colEntries (𝔰 := 𝔰) 0 = 0 := by
  funext p
  simp only [colEntries, Pi.zero_apply]
  split_ifs
  · refine Fin.lastCases ?_ (fun i ↦ ?_) p.1.1 <;> simp
  · rfl

lemma unitriangularMatrix_zero {j : ℕ} : unitriangularMatrix (0 : UpperEntries j) = 1 := by
  ext a b
  simp only [unitriangularMatrix, of_apply, Pi.zero_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | (subst h2; exact absurd h1 (lt_irrefl _))

lemma liftColumn_zero : liftColumn (𝔰 := 𝔰) 0 = 1 := by
  refine Subtype.ext (Units.ext ?_)
  show (liftUnitriangular (colEntries 0)).val.val = 1
  have h1 : (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ).submatrix castSucc castSucc = 1 := by
    ext i j; simp [Matrix.one_apply]
  simp only [liftUnitriangular, colEntries_zero, unitriangularMatrix_zero, h1, adjugate_one]
  ext (a | (k | ⟨⟩) | a) (b | (l | ⟨⟩) | b) <;>
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.top, (castSucc_ne_last _).symm]

lemma leviElement_one : leviElement (𝔰 := 𝔰) 1 = 1 := by
  refine Subtype.ext (Units.ext ?_)
  show leviMatrix 1 = 1
  simp [leviMatrix]

lemma parabFrame_one_zero : parabFrame (𝔰 := 𝔰) 1 0 = 1 := by
  simp [parabFrame, leviFrame, colEntries_zero, unitriangularMatrix_zero]

end RealPlace

namespace BesselSystem

variable {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f)

/-- The constant of Theorem A for one lift datum. -/
def liftConst (𝔳 : ℝ≥0∞) (ε : 𝔰.FrameCoord → ℝ) (R : 𝔰.ConvolutionDerivIndex → ℝ)
    (𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ) (B : 𝔰.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) :
    ℝ≥0∞ :=
  𝔳 * ENNReal.ofReal (∏ d, 2 / ε d * (1 + card 𝔰.ConvolutionDerivIndex *
    ∑ l : 𝔰.ConvolutionDerivIndex, (R l ^ 2 * 𝔵 d l.2.2 l.2.1) ^ 2 * B l.1 ^ 2)) * 𝔇

lemma liftConst_ne_top {𝔳 : ℝ≥0∞} (h𝔳 : 𝔳 ≠ ⊤) (ε : 𝔰.FrameCoord → ℝ) (R : 𝔰.ConvolutionDerivIndex → ℝ)
    (𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ) (B : 𝔰.EntryIndex → ℝ) {𝔇 : ℝ≥0∞}
    (h𝔇 : 𝔇 ≠ ⊤) : liftConst 𝔳 ε R 𝔵 B 𝔇 ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top h𝔳 ofReal_ne_top) h𝔇

/-- **Theorems A and B for one cell, translated lift** (Remark 7.2):
as `isCutCellBound_of_lift`, with `Lf 0 ω = γ_Z k_ω g₀` for a fixed `g₀ ∈ G₁` and the weight-domain
conditions on `g₀⁻¹ A` (the weight is translated: `φ̃(ỹ) = φ(g₀ ỹ)`, Haar is left invariant).
This is what the eigenbasis rotation `ℓ₀` of the letter budget uses. -/
theorem isCutCellBound_of_lift_translate {ψ : C(𝔰.G₁, ℝ)} (hψ_inv : besselS.FixesLeft ψ)
    (hψ_le : ∀ g, |ψ g| ≤ 1) {γ s : 𝔰.G₁} {Z : 𝔰.FrameMatrix} (hs : s ∈ besselS)
    {t : 𝔰.FixerFactors → 𝔰.G₁} (ht_meas : Measurable t) (ht : ∀ x, t x ∈ besselFixer)
    (h_shift : ∀ x, γ * t x = s * (gramSection Z * 𝔰.fixerShift x))
    {ρ c : ℝ} {τ A : Set 𝔰.G₁} (hA : IsCompact A) {𝔅 : Set 𝔰.FixerFactors}
    (h𝔅 : MeasurableSet 𝔅) (h𝔅0 : 𝔰.fixerMeasure c 𝔅 ≠ 0) (h𝔅top : 𝔰.fixerMeasure c 𝔅 ≠ ⊤)
    {R_A : ℝ} {B : 𝔰.EntryIndex → ℝ} {𝔇 : ℝ≥0∞} (h𝔇 : 𝔇 ≠ ⊤)
    (hS : HasSchurBoundPerLetterOn R_A (X.pieceFn ψ) X.rep B 𝔇) (g₀ : 𝔰.G₁)
    {Lf : (𝔰.FrameCoord → ℝ) → 𝔰.FixerFactors → 𝔰.G₁} (hLf : Measurable ↿Lf)
    (hLf_zero : ∀ ω, Lf 0 ω = gramSection Z * 𝔰.fixerShift ω * g₀)
    {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d) (hε_le : ∀ d, ε d ≤ 1)
    {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {U' : Set (𝔰.FrameCoord → ℝ)} (hU' : IsOpen U') (h_box_sub : Icc 0 ε ⊆ U')
    (h_der : ∀ ω ∈ 𝔅, ∀ d x t', update x d t' ∈ U' →
      ∃ A' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
        HasDerivAt (fun s' : ℝ ↦ ((Lf (update x d s') ω : 𝔰.G₁) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          ((Lf (update x d t') ω : 𝔰.G₁) * A') t' ∧ ∀ d' c', ‖A' d' c'‖ ≤ 𝔵 d d' c')
    {𝔳 : ℝ≥0∞} (h𝔳 : 𝔳 ≠ ⊤) (h_box : ∀ w : 𝔰.G₁ → ℝ≥0∞, Measurable w → besselS.FixesLeft w →
      ∫⁻ x in Icc 0 ε, ∫⁻ ω in 𝔅, w (Lf x ω) ∂𝔰.fixerMeasure c ≤
        𝔳 * ∫⁻ g, w g ∂besselQuotMeasure)
    {R : 𝔰.ConvolutionDerivIndex → ℝ} (hR : ∀ l, 0 < R l)
    (hA_norm : ∀ y ∈ A, ‖((g₀⁻¹ * y : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R_A)
    (hA_rad : ∀ y ∈ A, ∀ l : 𝔰.ConvolutionDerivIndex,
      ‖(g₀⁻¹ * y)⁻¹.val l.1.1 l.2.2‖ * ‖(g₀⁻¹ * y).val l.2.1 l.1.2‖ ≤ R l ^ 2)
    (h_capture : ∀ᵐ x ∂(𝔰.fixerMeasure c)[|𝔅], ∀ z ∈ frameBox ρ,
      besselLength (γ * t x * z) ≤ ρ → ψ (γ * t x * z) ≠ 0 → z ∈ τ → z ∈ A) :
    X.IsCutCellBound ψ γ ρ τ A
      (((𝔰.fixerMeasure c 𝔅)⁻¹ * liftConst 𝔳 ε R 𝔵 B 𝔇) •
        volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2)
      ((𝔰.fixerMeasure c)[|𝔅]) t := by
  refine X.isCutCellBound_of_columns hψ_inv hψ_le hs ht_meas ht h_shift hA h𝔅0 h𝔅top
    (liftConst_ne_top h𝔳 ε R 𝔵 B h𝔇) (fun β hβ hβ_int hβ_supp ↦ ?_) h_capture
  set β' : 𝔰.G₁ → ℂ := fun y ↦ β (g₀ * y)
  have hβ' : Measurable β' := hβ.comp (measurable_const_mul g₀)
  have hβ'_int : Integrable β' := hβ_int.comp_mul_left g₀
  have hsupp : ∀ y, β' y ≠ 0 → g₀ * y ∈ A := fun y hy ↦ hβ_supp hy
  have hinv : ∀ y, g₀⁻¹ * (g₀ * y) = y := fun y ↦ by group
  have := lintegral_lift_integral_le_gen hS hLf hε hε_le h𝔅 hU' h_box_sub h_der h_box hR hβ'
    hβ'_int (fun y hy ↦ by simpa [hinv] using hA_norm _ (hsupp y hy))
    (fun y hy ↦ by simpa [hinv] using hA_rad _ (hsupp y hy))
  simp_rw [hLf_zero] at this
  have e1 : ∀ ω, ∫ y : 𝔰.G₁, β' y • X.pieceFn ψ (gramSection Z * 𝔰.fixerShift ω * g₀ * y) =
      ∫ y : 𝔰.G₁, β y • X.pieceFn ψ (gramSection Z * 𝔰.fixerShift ω * y) := fun ω ↦ by
    simp only [β', mul_assoc]
    exact integral_mul_left_eq_self
      (fun y ↦ β y • X.pieceFn ψ (gramSection Z * (𝔰.fixerShift ω * y))) g₀
  have e2 : ∫⁻ y : 𝔰.G₁, ‖β' y‖ₑ ^ 2 = ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2 :=
    lintegral_mul_left_eq_self (fun y ↦ ‖β y‖ₑ ^ 2) g₀
  simp_rw [e1, e2] at this
  simpa only [liftConst, mul_assoc] using this

end BesselSystem

end New
