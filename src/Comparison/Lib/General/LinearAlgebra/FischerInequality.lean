module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.OstrowskiTaussky

/-!
# Fischer's and Hadamard's determinant inequalities

Two upper bounds for the determinant of a positive semidefinite complex matrix by its diagonal
blocks. They bound the Gram determinants of `Comparison.New.Reduction.Lattices.TwistedLattice` at
the finite places.

## Main results

* `New.fischer_det_inequality`: for a positive semidefinite matrix in 2×2 block form,
  |det z| ≤ |det z₁₁| · |det z₂₂|.
* `New.hadamard_det_inequality`: for positive semidefinite z, |det z| is at most the product of
  the |z_ii|.
-/

@[expose] public section

section FischerInequality

open Matrix ComplexOrder Fin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fischer's inequality: for a positive semidefinite complex matrix z in 2×2 block form,
|det z| ≤ |det z₁₁| · |det z₂₂|, with z₁₁, z₂₂ the diagonal blocks. -/
theorem New.fischer_det_inequality {m : Type*} [Fintype m] [DecidableEq m]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  -- Write `z = (A B; Bᴴ D)` and put `Θ = (A 2B; 0 D)`, so that `Θ + Θᴴ = z + z`. The
  -- Ostrowski–Taussky inequality bounds `‖det (z + z)‖` by `2 ^ card * ‖det A‖ * ‖det D‖`, and
  -- the factor `2 ^ card` cancels against `det (z + z) = 2 ^ card * det z`.
  let Θ := fromBlocks z.toBlocks₁₁ (z.toBlocks₁₂ + z.toBlocks₁₂) 0 z.toBlocks₂₂
  have hΘ_add : Θ + Θᴴ = z + z := by
    ext (i | i) (j | j) <;> simp [Θ, hz.1.apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]
  have h_bound : ‖(z + z).det‖ ≤ 2 ^ Fintype.card (m ⊕ n) * ‖Θ.det‖ :=
    (hz.add hz).norm_det_le_two_pow_mul (by simp [hΘ_add, PosSemidef.zero])
  simpa [← two_smul ℂ z, Θ] using h_bound

/-- Hadamard's inequality: for a positive semidefinite complex matrix z, |det z| is at most the
product of the |z_ii|.

A weaker form of Hadamard's inequality as in Horn and Johnson, omitting the equality case. -/
lemma New.hadamard_det_inequality {k : ℕ} {z : Matrix (Fin k) (Fin k) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : Fin k, ‖z i i‖ := by
  obtain ⟨A, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.1 hz
  let v (i : Fin k) : EuclideanSpace ℂ (Fin k) := WithLp.toLp 2 (A.col i)
  have h_gram : gram ℂ v = Aᴴ * A :=
    Matrix.ext fun i j ↦
      (EuclideanSpace.inner_toLp_toLp (A.col i) (A.col j)).trans (dotProduct_comm _ _)
  rw [← h_gram, ← Complex.re_eq_norm.mpr (posSemidef_gram ℂ v).det_nonneg]
  simpa [gram_apply, inner_self_eq_norm_sq_to_K] using re_det_gram_le_prod_norm_sq (𝕜 := ℂ) v

end FischerInequality
