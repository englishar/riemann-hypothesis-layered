module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Polynomial
import Strip.Lib.General.Groups.CongruenceSubgroups
public import Strip.Lib.General.LinearAlgebra.MatrixPolynomials

/-! # `Strip.Lib.General.LinearAlgebra.MatrixPolynomials`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.General.LinearAlgebra.MatrixPolynomials`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.LinearAlgebra.MatrixPolynomials` for the overview. -/

@[expose] public section

/-!
## Polynomials evaluated at matrices and fixed matrices

`New.star_aeval`, `New.map_aeval_matrix` and `New.aeval_semiconj` say that `z(Y)` is compatible
with star, with ring maps and with intertwining matrices.
-/

namespace New

open Matrix Polynomial GeneralLinearGroup Finset Algebra

variable {R S n m : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {σ : S →+* S}
  [Fintype m] {ψ : R →+* S} {c : Matrix m n R} {x Y : Matrix n n R}

/-- If `c` intertwines the square matrices `x` and `y`, then it intertwines `q(x)` and `q(y)`. -/
lemma aeval_semiconj [DecidableEq m] {y : Matrix m m R} (h_semiconj : c * x = y * c) (q : R[X]) :
    c * aeval x q = aeval y q * c :=
  (aeval_mul_eq_mul_aeval h_semiconj.symm q).symm

/-- Polynomials congruent modulo the characteristic polynomial of `Y` agree at `Y`. -/
lemma aeval_eq_of_charpoly_dvd_sub {p q : R[X]} (h : Y.charpoly ∣ p - q) :
    aeval Y p = aeval Y q := by
  rw [← sub_eq_zero, ← map_sub]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero h Y.aeval_self_charpoly

end New
