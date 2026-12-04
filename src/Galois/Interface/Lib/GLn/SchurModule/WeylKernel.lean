module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.GLn.SchurModule.TensorModel
import Strip.Lib.GLn.SchurModule.SchurMatrix
import Strip.Lib.General.Analysis.HolomorphicIntegrals
import Strip.Lib.General.Groups.CongruenceSubgroups
public import Twist.Lib.GLn.SchurModule.WeylKernel

/-! # `Strip.Lib.GLn.SchurModule.WeylKernel`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.GLn.SchurModule.WeylKernel`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.GLn.SchurModule.WeylKernel` for the overview. -/

@[expose] public section

section Gram

open MvPolynomial Module New «GL» ComplexOrder Sigma Function Fintype Equiv Finset Matrix

variable {Φ : Type}
  {R S : Type _} [CommRing R] [CommRing S] [Fintype Φ] [DecidableEq Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (φ : R →+* S)
  (N : Φ → ℕ) (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ n' τ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
  (ξ η : WeylIndexFamily n κ → R) (s : Φ → R) (y : (Σ τ : Φ, n τ) × ℕ → R)

namespace New

/-! ### The kernel formula -/

/-- The Gram matrix `New.weylGram` does not depend on the labelling of the places: for a bijection
`p` from `Φ` to `Ψ`, the Gram matrix of `(n, κ)` is that of the data transported to `Ψ`, with rows
and columns reindexed along `p`. -/
lemma GL.weylGram_eq_submatrix {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] (κ : Φ → ℕ → ℕ) (p : Φ ≃ Ψ) :
    weylGram n κ =
      (weylGram (fun σ : Ψ ↦ n (p.symm σ)) fun σ : Ψ ↦ κ (p.symm σ)).submatrix
        (p.piCongrLeft' fun τ : Φ ↦ BasisTableau (n τ) (rankAt n τ) (κ τ))
        (p.piCongrLeft' fun τ : Φ ↦ BasisTableau (n τ) (rankAt n τ) (κ τ)) := by
  -- Compare the two matrices on the vectors `weylEval n κ y`, through the injective
  -- `nablaCombination κ`. For `Φ` this gives the kernel at `y` (`toPoly_weylEval`); for `Ψ` the
  -- same after renaming the variables.
  let e : (Σ σ, n (p.symm σ)) × ℕ → (Σ τ, n τ) × ℕ := Prod.map p.symm.sigmaCongrLeft id
  -- Renaming the variables by `e` sends each basis product for `Ψ` to the one for `Φ`.
  have h_basis (i : WeylIndexFamily (fun σ ↦ n (p.symm σ)) fun σ ↦ κ (p.symm σ)) :
      rename e (nablaBasis ℤ (fun σ ↦ n (p.symm σ)) (fun σ ↦ κ (p.symm σ)) i) =
        nablaBasis ℤ n κ
          ((p.piCongrLeft' fun τ ↦ BasisTableau (n τ) (rankAt n τ) (κ τ)).symm i) := by
    simp [nablaBasis, tableauPoly, minor, e, AlgHom.map_det, Matrix.map, reindex_equiv p.symm]
  refine toLin'.injective (ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ)
  refine nablaCombination_injective ((toPoly_weylEval y).trans ?_)
  have h_eval (i : WeylIndexFamily (fun σ ↦ n (p.symm σ)) fun σ ↦ κ (p.symm σ)) :
      eval (y ∘ e) (nablaBasis ℤ (fun σ ↦ n (p.symm σ)) (fun σ ↦ κ (p.symm σ)) i) =
        eval y (nablaBasis ℤ n κ
          ((p.piCongrLeft' fun τ ↦ BasisTableau (n τ) (rankAt n τ) (κ τ)).symm i)) := by
    rw [← eval_rename, h_basis]
  have h := congrArg (rename (R := ℤ) e)
    (toPoly_weylEval (κ := fun σ ↦ κ (p.symm σ)) (y ∘ e)).symm
  simp [toPoly, rowSubst, e, weylKernel, highestPoly, reindex_equiv p.symm,
    reindex_equiv (p.piCongrLeft' _).symm, tableauPoly, minor, AlgHom.map_det, Matrix.map,
    linearCombination_apply, mulVec, dotProduct, weylEval, h_basis, h_eval] at h ⊢
  exact h

/-! ### Schur matrices and substitution -/

variable [IsDomain R] [CharZero R]

/-- Let `toPoly n κ` be the map on the Weyl module `WeylIndexFamily n κ → ℂ` sending ξ to Σ_i (Gξ)_i
b_i. Here G is the Gram matrix `weylGramOver` (the integer matrix `New.weylGram` mapped into ℂ), and
b_i = `nablaBasis ℂ n κ i` are the basis minor products. Over ℂ, its range is exactly the module
`New.nablaFamily ℂ n κ` of Borel semi-invariant polynomials of the weight given by κ. -/
lemma range_toPoly : (toPoly n κ).range = nablaFamily ℂ n κ :=
  -- The Gram matrix is invertible, so the range is that of `nablaCombination κ`, the span of the
  -- basis.
  ((toLinearEquiv' _ weylGramOver_posDef.isUnit.invertible).range_comp _).trans
    range_nablaCombination

end New

end Gram
