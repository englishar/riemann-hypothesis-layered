module

import TauCeti.LinearAlgebra.Matrix.Determinant.GaussSum
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.InformationTheory.Coding.CharacterSum
public import Comparison.Lib.Speed
public import Strip.Lib.General.Analysis.FiniteFourier

/-! # `Strip.Lib.General.Analysis.FiniteFourier`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.Analysis.FiniteFourier`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Analysis.FiniteFourier` for the overview. -/

@[expose] public section

open Matrix Finset Fintype AddChar Function

namespace New

variable {R F a N : Type*} [CommRing R]

variable [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]

/-! ### The Fourier transform on matrices -/

variable {χ : MulChar R ℂ} {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive)

include hψ

section MatrixInversion

variable (f : Matrix N a R → ℂ)

/-- Fourier inversion for matrices over a finite commutative ring R with a primitive additive
character ψ: applying the transform `New.Exchange.matrixFourier` twice to f gives y ↦ f(−y) times
the number of matrices. -/
lemma Exchange.matrixFourier_matrixFourier (y : Matrix N a R) :
    matrixFourier ψ (matrixFourier ψ f) y = f (-y) * Fintype.card (Matrix a N R) := by
  -- Exchange the two sums: by `sum_addChar_trace_mul` the inner sum `∑ u, ψ (tr ((v + y) u))`
  -- vanishes unless `v = -y`.
  have h_inner (v : Matrix N a R) : ∑ u : Matrix a N R, ψ ((v + y) * u).trace =
      ((if v + y = 0 then Fintype.card (Matrix a N R) else 0 : ℕ) : ℂ) :=
    sum_addChar_trace_mul hψ (v + y)
  have h_exp (u : Matrix a N R) (v : Matrix N a R) :
      ψ (u * v).trace * ψ (y * u).trace = ψ ((v + y) * u).trace := by
    rw [← map_add_eq_mul, trace_mul_comm u v, ← trace_add, ← Matrix.add_mul]
  calc matrixFourier ψ (matrixFourier ψ f) y
      = ∑ u : Matrix a N R, ∑ v, f v * ψ ((v + y) * u).trace := by
        simp only [matrixFourier, sum_mul, mul_assoc, h_exp]
    _ = ∑ v, f v * ∑ u : Matrix a N R, ψ ((v + y) * u).trace := by
        rw [sum_comm]
        simp only [mul_sum]
    _ = ∑ v, if v = -y then f v * Fintype.card (Matrix a N R) else 0 := by
        simp [h_inner, add_eq_zero_iff_eq_neg]
    _ = f (-y) * Fintype.card (Matrix a N R) := by simp

/-- For a primitive additive character ψ of a finite commutative ring R, every complex function
f on N × a matrices over R is a linear combination of the characters y ↦ ψ(tr(yu)), for u
ranging over the a × N matrices. -/
lemma exists_sum_smul_addChar_trace_eq :
    ∃ c : Matrix a N R → ℂ,
      ∑ u : Matrix a N R, c u • (fun y : Matrix N a R ↦ ψ (y * u).trace) = f := by
  -- Fourier inversion: the coefficients are the transform of `t ↦ f (-t)`, normalised.
  refine ⟨Exchange.matrixFourier ψ fun t ↦ f (-t) / card (Matrix a N R), funext fun y ↦ ?_⟩
  simpa [Exchange.matrixFourier, card_ne_zero] using
    Exchange.matrixFourier_matrixFourier hψ (fun t ↦ f (-t) / card (Matrix a N R)) y

end MatrixInversion

end New
