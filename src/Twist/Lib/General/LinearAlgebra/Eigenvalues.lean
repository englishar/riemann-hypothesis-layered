module

import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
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

/-! # `Galois.Proof.Lib.General.LinearAlgebra.Eigenvalues`: `Twist` part

The `Twist`-layer declarations of `Galois.Proof.Lib.General.LinearAlgebra.Eigenvalues`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.General.LinearAlgebra.Eigenvalues` for the overview. -/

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
  obtain ⟨P, hP⟩ := g.exists_mul_eq_mul_diagonal_of_isRoot_charpoly x.injective hg
  exact ⟨P, hP.symm⟩

end New

end SylvesterInertia
