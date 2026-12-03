module

import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Algebra.Lie.Weights.Linear
import TauCeti.RingTheory.PolynomialLaw.Determinant
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.PID
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.General.Groups.CongruenceSubgroups
public import Strip.Lib.General.LinearAlgebra.Eigenvalues

/-! # `Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues`: `Twist` part

The `Twist`-layer declarations of `Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues` for the overview. -/

@[expose] public section

/-! ## Traces of powers as power sums of eigenvalues -/

section PowerSums

open Matrix Polynomial IsAlgClosed

namespace New

variable {k n : Type*} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n] (A : Matrix n n k)

/-- Over an algebraically closed field, the trace of A^m is the sum of the m-th powers of the
roots of the characteristic polynomial of A, counted with multiplicity. -/
lemma trace_pow_eq_sum_roots (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map fun a : k ↦ a ^ m).sum := by
  simpa using trace_aeval_eq_sum_roots_charpoly_of_splits (splits A.charpoly) (X ^ m)

end New

end PowerSums

/-!
## Diagonalisation and Sylvester's law of inertia

Linear algebra over ℂ for square matrices indexed by a finite type n.
-/

section SylvesterInertia

open Matrix Equiv Int Finset ComplexOrder Module.End

namespace New

variable {n : Type*} [Fintype n] [DecidableEq n] {g h : Matrix n n ℂ}

/-- If the characteristic polynomial of a complex square matrix g vanishes at pairwise distinct
numbers x_i, one for each row index i, then g is conjugate by an invertible matrix to the
diagonal matrix with entries x_i. -/
lemma isConj_diagonal_of_isRoot_charpoly {x : n ↪ ℂ} (hg : ∀ i : n, g.charpoly.IsRoot (x i)) :
    IsConj (diagonal x) g := by
  -- Each root is an eigenvalue. Eigenvectors for the distinct roots are independent; they are the
  -- columns of the conjugating matrix.
  have h_eig (i : n) : HasEigenvalue (toLin' g) (x i) := by
    simpa [hasEigenvalue_iff_isRoot_charpoly] using hg i
  choose v hv using fun i : n ↦ (h_eig i).exists_hasEigenvector
  have h_unit : IsUnit (of v)ᵀ :=
    linearIndependent_col_iff_isUnit.1 (eigenvectors_linearIndependent' _ x x.injective v hv)
  have h_conj : (of v)ᵀ * diagonal x = g * (of v)ᵀ := by
    ext i j
    have h_col : (g *ᵥ v j) i = (x j • v j) i := congrFun (hv j).apply_eq_smul i
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm, diagonal_apply] using h_col.symm
  exact ⟨h_unit.unit, by rwa [SemiconjBy, h_unit.unit_spec]⟩

end New

end SylvesterInertia
