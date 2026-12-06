module

public import Strip.New.Strip.Cover.TubeSlice
public import Strip.New.Strip.Cover.BoxConstRow
public import Strip.New.Strip.Cover.SliceCor

set_option autoImplicit false

/-! # The tube mass with the telescoped box constant (`b₀ ≤ 1000 n²`) -/

@[expose] public section

noncomputable section
open Matrix Matrix.Norms.L2Operator Fin
open scoped ComplexOrder MatrixOrder ENNReal

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

/-- The row lengths of the frame Gram are `≤ ρ³` once the slice is nonempty. -/
lemma rowGS_frameGram_le_ρ_cube {γ z : D.shape.G₁} (hz : z ∈ frameBox (ρ D))
    (hlen : besselLength (γ * z) ≤ ρ D) (a : Fin (D.shape.ϱ + 1)) :
    rowGS (realFrameGram γ) a ≤ ρ D ^ 3 := by
  refine (rowGS_frameGram_le_of_slice hz hlen a).trans ?_
  have hρ := n_sq_le_ρ (D := D)
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hnR : (((D.shape.ϱ + 1 : ℕ)) : ℝ) = n D := by simp [n, Shape.n]
  rw [hnR]
  have hs : √(n D : ℝ) ≤ ρ D := by
    have h1 : (n D : ℝ) ≤ ρ D := by nlinarith
    have h0 : 0 ≤ ρ D := by linarith
    rw [Real.sqrt_le_left h0]
    nlinarith
  calc √(n D : ℝ) * ρ D ^ 2 ≤ ρ D * ρ D ^ 2 :=
        mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = ρ D ^ 3 := by ring

/-- **The box constant at the frame-Gram row lengths**: a cell with `a = rowGS(realFrameGram γ)`
and a nonempty slice has `𝔳 ≤ T^{2n} ρ^{6n²}`. -/
theorem RotCell.𝔳_toReal_le_of_rowGS {γ z : D.shape.G₁} (C : RotCell D.shape) (hT : 1 ≤ T D γ)
    (hJ : C.J ≤ ENNReal.ofReal 2) (hdet : ‖C.Z.det‖⁻¹ ^ 2 ≤ T D γ)
    (ha : C.a = rowGS (realFrameGram γ)) (hz : z ∈ frameBox (ρ D))
    (hlen : besselLength (γ * z) ≤ ρ D) :
    C.𝔳.toReal ≤ T D γ ^ (2 * n D) * ρ D ^ (6 * n D ^ 2) :=
  C.𝔳_toReal_le_of_rowBound D hT hJ hdet fun k ↦ by
    rw [ha]; exact rowGS_frameGram_le_ρ_cube hz hlen k

end New.Strip34.Cover
