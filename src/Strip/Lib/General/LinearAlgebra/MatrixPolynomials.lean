module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Polynomial
import Strip.Lib.General.Groups.CongruenceSubgroups

/-!
# Minors and polynomials of matrices

This file contains general lemmas on matrices over commutative rings. It defines variable minors,
`New.Rows.stackedDet` for a constant matrix stacked above a matrix of variables, a non-degeneracy
condition on a trace form and a freeness condition on a family of integers.

## Main definitions and results

* `New.Rows.variableMinor_ne_zero`: a minor of a matrix of variables with distinct rows and distinct
  columns is not zero.
* `New.IsTraceNondeg r`: the trace form is non-degenerate on the span of the matrices `r g`.
* `New.HasNoSmallRelations e`: here `e : Fin n → ℤ`, with `n` a natural number. A sum of at most
  `(n + 1) ^ 2` of the integers `e i`, together with the number of terms, determines how often each
  `e i` occurs.
* `New.det_eval_eq_zero_iff_not_linearIndependent`: over a field, finitely many functions
  `v j : X → k` are linearly dependent if and only if all the determinants `det (v j (x i))` vanish.
* `New.charpoly_dvd_charpoly_aeval_comp`, `New.isUnit_aeval_iff_isCoprime`: the characteristic
  polynomial of `Y` divides that of `q(Y)` composed with `q`, and `z(Y)` is invertible iff `z` is
  coprime to the characteristic polynomial of `Y`.
* `New.exists_gl_map_eq_of_fixed`: an invertible matrix fixed by `σ` lifts along any injective
  ring map whose image contains the fixed points of `σ`.
-/

@[expose] public section

/-! ## Trace forms, free integers and vanishing minors -/

section TraceFormDefs

open Matrix

variable {k G n : Type} [Field k] [Monoid G] [Fintype n] [DecidableEq n]

/-- Functions `v j : X → k` to a field, indexed by the finite type `n`, are linearly dependent if
and only if, for every family of points `x : n → X`, the determinant of the square evaluation
matrix `of (flip v ∘ x)`, with entries `v j (x i)`, is zero. -/
lemma New.det_eval_eq_zero_iff_not_linearIndependent {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v :=
  TauCeti.det_eval_eq_zero_iff_not_linearIndependent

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

/-- For an `R`-algebra `A` with compatible star structures, the star of `q(x)` is the value at
`star x` of the polynomial obtained from `q` by applying the star of `R` to its coefficients. -/
lemma star_aeval {A : Type*} [StarRing R] [Semiring A] [StarRing A] [Algebra R A] [StarModule R A]
    (x : A) (q : R[X]) : star (aeval x q) = aeval (star x) (q.map (starRingEnd R)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial i a =>
    simp only [Polynomial.map_monomial, aeval_monomial, ← Algebra.smul_def, star_smul, star_pow,
      starRingEnd_apply]

/-- Applying the ring map `ψ` to the entries of `z(Y)` gives the value at the matrix `Y.map ψ` of
the polynomial `z.map ψ`. -/
lemma map_aeval_matrix (ψ : R →+* S) (Y : Matrix n n R) (z : R[X]) :
    (aeval Y z).map ψ = aeval (Y.map ψ) (z.map ψ) :=
  (aeval_map Y ψ z).symm

/-- The characteristic polynomial of `Y` divides `χ(q(X))`, where `χ` is the characteristic
polynomial of `q(Y)`. -/
lemma charpoly_dvd_charpoly_aeval_comp (q : R[X]) : Y.charpoly ∣ (aeval Y q).charpoly.comp q :=
  Y.charpoly_dvd_charpoly_aeval_comp q

/-- The matrix `z(Y)` is invertible if and only if the polynomial `z` is coprime to the
characteristic polynomial of `Y`. -/
lemma isUnit_aeval_iff_isCoprime {z : R[X]} : IsUnit (aeval Y z) ↔ IsCoprime Y.charpoly z := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact iff_of_true (isUnit_of_subsingleton _) ⟨0, 0, Subsingleton.elim _ _⟩
  · rw [isUnit_iff_isUnit_det, det_aeval_eq_resultant Y z le_rfl,
      ← charpoly_natDegree_eq_dim Y, isUnit_resultant_iff_isCoprime Y.charpoly_monic]

/-- Let `σ` be a ring endomorphism of `S` and `ψ : R →+* S` an injective ring homomorphism whose
image contains every element fixed by `σ`. If applying `σ` to the entries of `g : GL n S` leaves
`g` unchanged, then `g` is obtained from an element of `GL n R` by applying `ψ` to the entries. -/
lemma exists_gl_map_eq_of_fixed (hψ_inj : Function.Injective ψ)
    (h_fixed : ∀ x : S, σ x = x → x ∈ ψ.range) {g : GL n S} (hg : g.map σ = g) :
    ∃ k : GL n R, GeneralLinearGroup.map ψ k = g := by
  -- Lift the entries of `g` and of `g⁻¹`; the lifts are inverse to each other as `ψ` is injective.
  have h_lift {u : GL n S} (hu : u.map σ = u) : ∃ N : Matrix n n R, N.map ψ = u := by
    choose N hN using fun i j : n ↦ h_fixed (u i j) ((GeneralLinearGroup.ext_iff _ _).1 hu i j)
    exact ⟨of N, Matrix.ext hN⟩
  apply exists_units_map_eq (ψ.mapMatrix (m := n)).toMonoidHom (Matrix.map_injective hψ_inj)
  · exact h_lift hg
  · exact h_lift (u := g⁻¹) (by rw [map_inv, hg])

end New
