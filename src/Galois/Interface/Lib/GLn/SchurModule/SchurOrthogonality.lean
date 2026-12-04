module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PicardGroup
public import Strip.Lib.Adelic.Unitary.Defs
public import Strip.Lib.DiscreteSeries.FlenstedJensen.Defs
public import Strip.Lib.GLn.SchurModule.SchurMatrix
import Strip.Lib.Adelic.Witt.WittTheorem
import Strip.Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.DiscreteSeries.Haar.TotalMass
import Strip.Lib.GLn.SchurModule.GramMatrix
import Strip.Lib.GLn.SchurModule.WeylKernel
import Strip.Lib.General.LinearAlgebra.MinorProducts
public import Strip.Lib.GLn.SchurModule.SchurOrthogonality

/-! # `Strip.Lib.GLn.SchurModule.SchurOrthogonality`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.GLn.SchurModule.SchurOrthogonality`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.GLn.SchurModule.SchurOrthogonality` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The conjugate representation, Gram form and highest vector

* `New.hcParameter`, `New.IsHCParam`: twice the Harish-Chandra parameter of a weight.
* `New.Exchange.schur_eq_one`: the Schur matrix when all columns have full height.
-/

section CompactRep

open Matrix Finset Fintype

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {R : Type} [CommRing R] (κ : Φ → ℕ → ℕ) (e : Φ → ℤ) (l : Φ → n → ℤ) {s : n → ℤˣ}

/-- The representation `New.conjWeylRep` acts on a coordinate vector as multiplication by the matrix
`New.conjWeylMatrix`. -/
lemma conjWeylRep_apply (x : Φ → USign s) (v : WeylIndex n κ → ℂ) :
    conjWeylRep κ e x v = conjWeylMatrix κ e x *ᵥ v :=
  rfl

/-! ### Highest vector and Harish-Chandra parameter -/

variable {κ}

omit [DecidableEq Φ] [DecidableEq n] in
/-- If all columns of `κ` have height `card n` (`κ τ k = 0` for `k ≠ card n`), every basis
polynomial `nablaBasis R _ κ j` is the empty product `1`. -/
lemma Exchange.nablaBasis_eq_one (hκ : ∀ τ : Φ, ∀ k ≠ Fintype.card n, κ τ k = 0)
    (j : WeylIndexFamily (fun _ : Φ ↦ n) κ) :
    nablaBasis R (fun _ : Φ ↦ n) κ j = 1 := by
  -- There is no column of height `h < card n`, so all the products of minors are empty.
  have no_column (τ : Φ) (h : Fin (card n)) : IsEmpty (Fin (κ τ h)) := by
    rw [hκ τ h h.isLt.ne]
    infer_instance
  simp [nablaBasis, tableauPoly, univ_eq_empty]

/-- If all columns of `κ` have height `card n` (`κ τ k = 0` for `k ≠ card n`), the Schur matrix of
every tuple `z` of square matrices is the `1 × 1` identity matrix. -/
lemma Exchange.schur_eq_one (hκ : ∀ τ : Φ, ∀ k ≠ Fintype.card n, κ τ k = 0)
    (z : Φ → Matrix n n R) : schur κ z = 1 := by
  -- Both sides expand the constant basis polynomial `1` in the same way.
  have h_expansion (i : WeylIndexFamily (fun _ : Φ ↦ n) κ) :
      ∑ j : WeylIndexFamily (fun _ : Φ ↦ n) κ, (1 : Matrix _ _ R) i j •
          (nablaBasis R (fun _ : Φ ↦ n) κ j *
            detPow R (fun _ : Φ ↦ n) (schurDetExp (fun _ : Φ ↦ n) (fun _ : Φ ↦ n) κ)) =
        rowSubst z (nablaBasis R (fun _ : Φ ↦ n) κ i) := by
    simp [nablaBasis_eq_one hκ, Matrix.one_apply]
  exact GL.schur_eq_of_expansion h_expansion

end New

end CompactRep

/-!
## Matrix coefficients and Schur's orthogonality relations on U(n)^Φ

* `New.exists_intertwining_mean`: averaging a matrix over a compact group gives an intertwiner.
-/

section SchurOrthogonality

open MeasureTheory Matrix ComplexConjugate Finset Fintype Fin Norms.Operator New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ} {s : n → ℤˣ}

open ComplexOrder in
/-- The Gram form is non-degenerate: a vector is determined by its pairings with all vectors. -/
lemma ext_gramForm_left {ξ η : WeylIndex n κ → ℂ}
    (h : ∀ ζ : WeylIndex n κ → ℂ, gramForm ζ ξ = gramForm ζ η) : ξ = η := by
  have h_self : star (ξ - η) ⬝ᵥ weylGramOver *ᵥ (ξ - η) = 0 := by
    rw [← gramForm_apply, map_sub, h, sub_self]
  by_contra h_ne
  exact (weylGramOver_posDef.dotProduct_mulVec_pos (sub_ne_zero.2 h_ne)).ne' h_self

end New

end SchurOrthogonality

end
