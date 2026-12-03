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

/-! # `Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.General.LinearAlgebra.Eigenvalues` for the overview. -/

@[expose] public section

/-! ## Sorting by adjacent swaps and common eigenvectors -/

section CommonEigenvectors

open Finsupp LieModule LieSubalgebra Module Submodule LinearMap

variable {k W : Type*} {ι : Sort*} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W]
  (φ : ι → End k W) {S : Submodule k W} [Module.Finite k S]

/-- Let the endomorphisms `φ m` preserve the finite-dimensional subspace `S` and commute on it,
over an algebraically closed field, and let `U : Submodule k S` be proper. Then there are scalars
`χ m` whose joint generalised eigenspace in `S` is not contained in `U` and which are the
eigenvalues of a common non-zero eigenvector in `S`. -/
lemma New.exists_eigenvector_of_commute (hS : ∀ m : ι, ∀ x ∈ S, φ m x ∈ S)
    (h_comm : ∀ m n : ι, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {U : Submodule k S} (hU_ne : U ≠ ⊤) :
    ∃ χ : ι → k,
      -- (a) the joint generalised eigenspace of `χ` in `S` is not contained in `U`
      ¬(⨅ m : ι, End.maxGenEigenspace (restrict (φ m) (hS m)) (χ m) ≤ U) ∧
      -- (b) there is a common eigenvector with eigenvalues `χ`
      ∃ x ∈ S, x ≠ 0 ∧ ∀ m : ι, φ m x = χ m • x := by
  -- The restrictions of the `φ m` to `S` span an abelian Lie algebra `L` of endomorphisms, and `S`
  -- is the sum of its generalised weight spaces. One of them is not in `U`; take its weight.
  let : LieRing (End k S) := LieRing.ofAssociativeRing
  let L : LieSubalgebra k (End k S) := lieSpan k _ (Set.range fun m ↦ (φ m).restrict (hS m))
  -- `L` is abelian because its generators commute.
  have : IsLieAbelian L := isLieAbelian_lieSpan_iff.2 <| by
    rintro - ⟨m, rfl⟩ - ⟨n, rfl⟩
    exact sub_eq_zero.2 (LinearMap.ext fun x ↦ Subtype.ext (h_comm m n x x.property))
  obtain ⟨χ, hχ⟩ :
      ∃ χ : Weight k L S, ¬⨅ a : L, (genWeightSpaceOf S (χ a) a : Submodule k S) ≤ U := by
    by_contra! h_le
    refine hU_ne (eq_top_iff.2 ?_)
    rw [← LieSubmodule.top_toSubmodule (R := k) (L := L) (M := S),
      ← iSup_genWeightSpace_eq_top' k L S, LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun χ ↦ by simpa [genWeightSpace] using h_le χ
  -- A weight of `L` has a weight vector `x`; evaluate the weight on the generators `f m` of `L`.
  let f (m : ι) : L := ⟨(φ m).restrict (hS m), subset_lieSpan ⟨m, rfl⟩⟩
  obtain ⟨x, hx, h_eigen⟩ := exists_forall_lie_eq_smul k L S χ
  refine ⟨fun m ↦ χ (f m), ?_, x, x.property, by simpa using hx, fun m ↦ ?_⟩
  · -- The generalised eigenspace of `f m` for `χ (f m)` is its generalised weight space.
    exact fun h_le ↦ hχ ((le_iInf_comp _ f).trans h_le)
  · -- The bracket of `f m` with `x` is the value of `φ m` at `x`.
    exact congrArg Subtype.val (h_eigen (f m))

end CommonEigenvectors

/-!
## Diagonalisation and Sylvester's law of inertia

Linear algebra over ℂ for square matrices indexed by a finite type n.
-/

section SylvesterInertia

open Matrix Equiv Int Finset ComplexOrder Module.End

namespace New

variable {n : Type*} [Fintype n] [DecidableEq n] {g h : Matrix n n ℂ}

/-- Sylvester's law of inertia: if hᴴ diag(s) h = diag(t) for families of signs s, t and a complex
square matrix h, then some permutation τ has s_{τ(j)} = t_j for all j. Here `signMatrix s` is the
diagonal matrix diag(s). -/
lemma sylvester_law_of_inertia {s t : n → ℤˣ} (h_form : hᴴ * signMatrix s * h = signMatrix t) :
    ∃ τ : Perm n, ∀ j : n, s (τ j) = t j := by
  -- With `S`, `T` the sign matrices, `hᴴ h + 1 = hᴴ (h + S h T)` is positive definite. The entry
  -- `(i, j)` of `h + S h T` vanishes if `s i ≠ t j`, so without such a `τ` every term of its
  -- determinant is zero.
  by_contra! h_none
  have h_factor : hᴴ * h + 1 = hᴴ * (h + signMatrix s * h * signMatrix t) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, h_form, signMatrix_mul_self]
  have h_entry {i j : n} (hij : s i ≠ t j) :
      (h + signMatrix s * h * signMatrix t : Matrix n n ℂ) i j = 0 := by
    simp [signMatrix, units_ne_iff_eq_neg.1 hij, field, sq, ← cast_mul]
  have h_det : (h + signMatrix s * h * signMatrix t).det = 0 := by
    rw [det_apply']
    refine sum_eq_zero fun τ _ ↦ ?_
    obtain ⟨j, hj⟩ := h_none τ
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (h_entry hj))
  apply (PosDef.one.posSemidef_add h.posSemidef_conjTranspose_mul_self).det_pos.ne'
  rw [h_factor, det_mul, h_det, mul_zero]

end New

end SylvesterInertia
