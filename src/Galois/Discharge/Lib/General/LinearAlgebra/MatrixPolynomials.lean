module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Polynomial
import Strip.Lib.General.Groups.CongruenceSubgroups
public import Galois.Glue.Lib.General.LinearAlgebra.MatrixPolynomials

/-! # `Strip.Lib.General.LinearAlgebra.MatrixPolynomials`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.LinearAlgebra.MatrixPolynomials`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.LinearAlgebra.MatrixPolynomials` for the overview. -/

@[expose] public section

/-! ## Trace forms, free integers and vanishing minors -/

section TraceFormDefs

open Matrix

variable {k G n : Type} [Field k] [Monoid G] [Fintype n] [DecidableEq n]

/-- The integers `e i` are free: two vectors `α`, `β` of natural numbers with
`∑ α i = ∑ β i ≤ (n + 1) ^ 2` and `∑ α i * e i = ∑ β i * e i` are equal. -/
def New.HasNoSmallRelations {n : ℕ} (e : Fin n → ℤ) : Prop :=
  ∀ d : ℕ, d ≤ (n + 1) ^ 2 → {α : Fin n →₀ ℕ | Finsupp.degree α = d}.InjOn (Finsupp.weight e)

end TraceFormDefs

/-!
## Polynomials evaluated at matrices and fixed matrices

`New.star_aeval`, `New.map_aeval_matrix` and `New.aeval_semiconj` say that `z(Y)` is compatible
with star, with ring maps and with intertwining matrices.
-/

namespace New

open Matrix Polynomial GeneralLinearGroup Finset Algebra

variable {R S n m : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {σ : S →+* S}
  [Fintype m] {ψ : R →+* S} {c : Matrix m n R} {x Y : Matrix n n R}

/-- For a normal matrix `x`, the conjugate transpose of `w(x)` commutes with `z(x)`. -/
lemma commute_conjTranspose_aeval [StarRing R] (x : Matrix n n R) [IsStarNormal x] {w z : R[X]} :
    Commute (aeval x w)ᴴ (aeval x z) := by
  -- `star x` commutes with `x`, hence with `w(x)`; so `w(x)ᴴ` commutes with `x`, hence with `z(x)`.
  have h_star : Commute (star x) (aeval x w) := aeval_semiconj (star_comm_self' x) w
  have h_conj : Commute (aeval x w)ᴴ x := h_star.symm.star_left
  exact aeval_semiconj h_conj.eq z

end New
