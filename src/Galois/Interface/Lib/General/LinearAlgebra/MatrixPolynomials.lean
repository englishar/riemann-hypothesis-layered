module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Polynomial
import Strip.Lib.General.Groups.CongruenceSubgroups
public import Twist.Lib.General.LinearAlgebra.MatrixPolynomials

/-! # `Strip.Lib.General.LinearAlgebra.MatrixPolynomials`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.LinearAlgebra.MatrixPolynomials`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.LinearAlgebra.MatrixPolynomials` for the overview. -/

@[expose] public section

/-! ## A nonvanishing minor of the matrix of variables -/

section LetterMinor

open Matrix MvPolynomial

/-- The determinant of the square matrix formed by the columns `j` of the constant matrix `η` (rows
`l`) stacked over the matrix of variables `X (τ, a, b)` (rows `n'`), both with columns `n`. -/
noncomputable def New.Rows.stackedDet {Φ l n n' : Type} [Fintype l] [DecidableEq l] [Fintype n']
    [DecidableEq n'] (τ : Φ) (η : Matrix l n ℂ) (j : l ⊕ n' → n) : MvPolynomial (Φ × n' × n) ℂ :=
  (((η.map C).fromRows (of fun (a : n') (b : n) ↦ X (τ, a, b))).submatrix id j).det

variable {Φ : Type*} {l : Type*} {n n' : Type*} [Fintype l] [DecidableEq l]

/-- The minor `det (X (τ, i a, j b))`, with `a b : l`, of the matrix of variables attached to `τ`,
taken in the rows `i` and the columns `j`. -/
noncomputable def New.Rows.variableMinor (τ : Φ) (i : l → n') (j : l → n) :
    MvPolynomial (Φ × n' × n) ℂ :=
  (of fun a b : l ↦ (X (τ, i a, j b) : MvPolynomial (Φ × n' × n) ℂ)).det

/-- If the row indices `i` and the column indices `j` are injective, then the determinant
`variableMinor τ i j` of the matrix of variables `X (τ, i a, j b)` is a nonzero polynomial. -/
@[simp↓]
lemma New.Rows.variableMinor_ne_zero (τ : Φ) (i : l → n') (j : l → n) (hi : i.Injective)
    (hj : j.Injective) : variableMinor τ i j ≠ 0 := by
  -- The minor is the generic determinant, which is not zero, with variables renamed injectively.
  let f : l × l → Φ × n' × n := fun x ↦ (τ, x.map i j)
  have hf : f.Injective := (Prod.mk_right_injective τ).comp (hi.prodMap hj)
  have h_rename : variableMinor τ i j = rename f (mvPolynomialX l l ℂ).det := by
    simp [det_apply, variableMinor, f]
  rw [h_rename, map_ne_zero_iff _ (rename_injective f hf)]
  exact det_mvPolynomialX_ne_zero l ℂ

end LetterMinor

/-! ## Trace forms, free integers and vanishing minors -/

section TraceFormDefs

open Matrix

variable {k G n : Type} [Field k] [Monoid G] [Fintype n] [DecidableEq n]

/-- The trace form is non-degenerate on the span of the matrices `r g`: any `x` in that span with
`tr (x * r g) = 0` for all `g` is zero. -/
def New.IsTraceNondeg (r : G →* GL n k) : Prop :=
  ∀ x ∈ Submodule.span k (Set.range fun g : G ↦ (r g : Matrix n n k)),
    (∀ g : G, (x * r g).trace = 0) → x = 0

end TraceFormDefs
