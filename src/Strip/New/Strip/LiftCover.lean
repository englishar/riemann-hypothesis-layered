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

end BesselSystem

end New
