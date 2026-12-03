module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.CastCard
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.UniformSpace.Uniformizable
public import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
public import Strip.Lib.GLn.SchurModule.SchurMatrix
public import Strip.Lib.General.Groups.BesselGroups
import Strip.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import Strip.Lib.GLn.SchurModule.SchurOrthogonality
import Strip.Lib.GLn.SchurModule.WeylKernel
import Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues
public import Strip.Lib.DiscreteSeries.Character.WeylCharacterFormula

/-! # `Strip.Lib.DiscreteSeries.Character.WeylCharacterFormula`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.DiscreteSeries.Character.WeylCharacterFormula`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.DiscreteSeries.Character.WeylCharacterFormula` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Weyl's character formula at regular elements via Vandermonde determinants

* `New.Variety.det_zpow_add`: a common integer shift of the exponents comes out of a generalised
  Vandermonde determinant in nonzero numbers.
* `New.Variety.trace_weylRep`: the character formula at elements with distinct eigenvalues.
-/

section WeylTrace

open Matrix Finset

namespace New.Variety

variable {a : ℕ} {ι : Type} [Fintype ι]

/-- If the `r i` are nonzero, a common integer shift `d` of the exponents comes out of
`det (r i ^ (d + k j))` as the factor `(∏ r i) ^ d`. -/
lemma det_zpow_add {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {r : m → K} (h_ne : ∀ i : m, r i ≠ 0) (d : ℤ) (k : m → ℤ) :
    (of fun i j : m ↦ r i ^ (d + k j)).det =
      univ.prod r ^ d * (of fun i j : m ↦ r i ^ k j).det := by
  -- Row `i` has the factor `r i ^ d`.
  simp only [zpow_add₀ (h_ne _), ← prod_zpow]
  exact det_mul_column _ _

/-- Weyl's character formula: if each g_v in GL_a(ℂ) has distinct eigenvalues x_{v,i}, the trace of
`New.weylRep κ e` (the Schur module of κ twisted by the powers e_v of the determinants) at g times
∏_v det(x_{v,i}^j) equals ∏_v det(x_{v,i}^(e_v + λ_{v,a−1−j} + j)), with 0 ≤ i, j < a, λ_{v,k} the
sum of the κ v h for k < h < a (`rankAt fun _ ↦ Fin a` gives every block the size a), and λ the
weight `New.diagramWeight` of κ.

Known result: Weyl's character formula for GL_a. -/
lemma trace_weylRep [DecidableEq ι] (κ : ι → ℕ → ℕ) (e : ι → ℤ) {g : ι → GL (Fin a) ℂ}
    {x : ι → Fin a ↪ ℂ} (hg : ∀ (v : ι) (i : Fin a), (g v).val.charpoly.IsRoot (x v i)) :
    (weylRep κ e g).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (e v + ↑(diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j))).det := by
  -- diagonalise each `g v`; the trace is invariant under conjugation
  have h_eigen (v : ι) : ∃ h : GL (Fin a) ℂ, h.val * diagonal (x v) = (g v).val * h.val :=
    isConj_diagonal_of_isRoot_charpoly (hg v)
  choose h h_diag using h_eigen
  have h_trace : (weylRep κ e g).trace =
      (∏ v : ι, (univ.prod (x v)) ^ e v) * (schur κ fun v ↦ diagonal (x v)).trace := by
    have h_conj (v : ι) : ((h⁻¹ * (g * h)) v).val = diagonal (x v) := by simp [← h_diag]
    rw [← mul_inv_cancel_right g h, map_mul, trace_mul_comm, ← map_mul]
    generalize h⁻¹ * (g * h) = g' at h_conj ⊢
    simp [weylRep, Units.smul_def, h_conj]
  -- the formula for diagonal matrices, and the shift by `e v` in each determinant
  have h_diagonal : (schur κ fun v : ι ↦ diagonal (x v)).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j)).det :=
    weyl_character (fun _ : ι ↦ Equiv.refl (Fin a)) _
  rw [h_trace, mul_assoc, h_diagonal, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [det_zpow_add fun i ↦
    spectrum.ne_zero_of_mem_of_unit (mem_spectrum_of_isRoot_charpoly (hg v i))]
  norm_cast

end New.Variety

end WeylTrace

end
