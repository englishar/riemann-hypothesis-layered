module

import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Strip.Lib.GLn.SchurModule.GramMatrix
public import Strip.Lib.GLn.SchurModule.WeylKernel
import Strip.Lib.Base
import Strip.Lib.GLn.SchurModule.SchurNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import Strip.Lib.Weil.DualPair.Defs
import Strip.Lib.Weil.Unramified.HeckeGL
import Strip.Lib.General.LinearAlgebra.MatrixNormBounds

/-! # `Twist.Lib.GLn.Dual`: `Strip` part

The `Strip`-layer declarations of `Twist.Lib.GLn.Dual`, split out of it in the layered
refactor (stage 3). See `Twist.Lib.GLn.Dual` for the overview. -/

@[expose] public section

/-!
## The Cartan product in the mixed Weyl module

A splitting `ε : N ⊕ m ≃ n` of the letters `n` gives a product of a vector of weight `kp` in the
letters `N` and a vector of weight `km` in the letters `m`, with values in the mixed weight.

* `New.Rows.HasColumnsBelow`: `card N ≤ card n`, and the weight has no column of height h with
  `card N ≤ h < card n`.
* `New.Rows.cartanProduct`: the product, moved by a tuple `g` of invertible matrices.
* `New.Rows.mixedCartan_mulVec_cartanProduct`: `New.mixedCartan` sends the product to the tensor
  product of the two factors.
-/

namespace New.Rows

open Finset Matrix Fintype Kronecker Sum «GL»

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype N] [Fintype m] {kp km : Φ → ℕ → ℕ} [NormedField L] [IsUltrametricDist L]

/-- Let `n × N` matrices act on the weight `kp` (`New.FitsRanks`: `card N ≤ card n` and `kp` has no
column of height strictly between the two). Over an ultrametric normed field, the Schur matrix
of such matrices with entries of norm at most `1` does not increase the sup norm. -/
lemma norm_schur_mulVec_le [DecidableEq N]
    (hF : FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp)
    {A : Φ → Matrix n N L} (hA : ∀ (τ : Φ) (i : n) (j : N), ‖A τ i j‖ ≤ 1)
    (v : WeylIndex N kp → L) : ‖schur kp A *ᵥ v‖ ≤ ‖v‖ := by
  -- `A` comes from the valuation ring, hence so does its Schur matrix: its entries have norm `≤ 1`.
  let 𝒪 : Subring L := (NormedField.valuation (K := L)).integer
  let A₀ (τ : Φ) : Matrix n N 𝒪 := fun i j ↦ ⟨A τ i j, hA τ i j⟩
  have h_entry (i : WeylIndex n kp) (j : WeylIndex N kp) : ‖schur kp A i j‖ ≤ 1 := by
    rw [show schur kp A = (schur kp A₀).map 𝒪.subtype from schur_map hF A₀ 𝒪.subtype]
    exact (schur kp A₀ i j).prop
  exact (norm_mulVec_le h_entry v).trans_eq (one_mul ‖v‖)

end New.Rows
