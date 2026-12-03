module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
public import Strip.Lib.Adelic.Unitary.AdelicFrames
public import Strip.Lib.Weil.Unramified.HeckeGL
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Strip.Lib.General.Algebra.AbsIntegrallyClosed
import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Twist.Lib.Adelic.Adeles.Basic
public import Twist.Lib.Adelic.Adeles.IdeleModulus
public import Strip.Lib.Adelic.Hecke.HeckeData

/-! # `Galois.Discharge.Lib.Shimura.HeckeTower.HeckeData`: `Twist` part

The `Twist`-layer declarations of `Galois.Discharge.Lib.Shimura.HeckeTower.HeckeData`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.Shimura.HeckeTower.HeckeData` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The Hecke algebra inside the group ring, acting on fixed vectors

* `New.Variety.cosetFn`: the map `k[G] → k[G / K]`, `[g] ↦ [gK]`.
-/

section GroupRingOperators

open MonoidAlgebra Submodule QuotientGroup Representation

namespace New.Variety

variable {G : Type*} (k : Type*) [Group G] [CommRing k] (K : Subgroup G)

/-- The submodule of the group ring k[G] spanned by the basis elements [g] for g in D. -/
def spanOn (D : Set G) : Submodule k k[G] := span k (of k G '' D)

variable {k} {a b : k[G]} {W : Type*} [AddCommGroup W] [Module k W]

variable {K} {D D' D'' : Set G}

/-- If `a` is supported on `D`, `b` on `D'`, and `D * D' ⊆ D''`, then `a * b` is supported on
`D''`. -/
lemma spanOn.mul (ha : a ∈ spanOn k D) (hb : b ∈ spanOn k D')
    (h_mul : ∀ g ∈ D, ∀ g' ∈ D', g * g' ∈ D'') :
    a * b ∈ spanOn k D'' := by
  have h_prod : a * b ∈ spanOn k D * spanOn k D' := mul_mem_mul ha hb
  rw [spanOn, spanOn, span_mul_span] at h_prod
  -- `[g] [g'] = [g g']`, and `g g' ∈ D''`
  refine span_mono (Set.mul_subset_iff.mpr ?_) h_prod
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
  exact ⟨g * g', h_mul g hg g' hg', map_mul (of k G) g g'⟩

end New.Variety

end GroupRingOperators

/-!
## Marked triples, safe places and Hecke elements in the fixed point count

`Φ v` is the embedding chosen by the CM type at the infinite place `v`, and `v₀` is the one place at
which the hermitian forms may be indefinite. `New.Variety.IsSignedFrame x J` says that the adelic
matrix `x` is a frame for a rational form β that is positive definite off `v₀`, with β J positive
definite at `v₀`. `New.Variety.toFinGL` embeds rational matrices in adelic ones.
-/

section HeckeData

open NumberField Cardinal Polynomial Module Matrix.GeneralLinearGroup Prod MulAction

variable (E : Type) [Field.{0} E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype.{0} n] [DecidableEq n] {d d₀ : ℕ} [Fact (d % 4 = 3)]

namespace New.Variety

variable {E : Type} [Field.{0} E] {n : Type} [Fintype.{0} n] [DecidableEq n] {ν : ℕ} (μ : ℂ)
  (k : Type*) [CommRing k]

omit [DecidableEq n] in
/-- A finite type embeds in ℂ. -/
lemma nonempty_embedding_complex : Nonempty (n ↪ ℂ) :=
  (Cardinal.le_def n ℂ).mp (mk_le_aleph0.trans (aleph0_le_mk ℂ))

/-- A chosen injection `n ↪ ℂ` that lists the roots of `t(P)` when these, counted with
multiplicity, are `|n|` distinct numbers (`roots_map_eq_map_numberedRoots`). Otherwise it is an
arbitrary injection. -/
def numberedRoots (t : E →+* ℂ) (P : E[X]) : n ↪ ℂ :=
  have : Nonempty (n ↪ ℂ) := nonempty_embedding_complex
  Classical.epsilon fun r : n ↪ ℂ ↦ (P.map t).roots = Finset.univ.val.map r

omit [DecidableEq n] in
/-- If some injection `n ↪ ℂ` lists the roots of `t(P)`, then `numberedRoots t P` does. -/
lemma roots_map_eq_map_numberedRoots {t : E →+* ℂ} {P : E[X]}
    (h_exists : ∃ r : n ↪ ℂ, (P.map t).roots = Finset.univ.val.map r) :
    (P.map t).roots = Finset.univ.val.map (numberedRoots t P : n ↪ ℂ) :=
  Classical.epsilon_spec h_exists

section

open Equiv Matrix Polynomial Finset Lagrange IsAlgClosed Function

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n] {y : GL n E}

/-- For y in GL_n(E) with separable characteristic polynomial P and an embedding t of E into ℂ,
the numbering `New.Variety.numberedRoots` lists the complex roots of t(P), each once. -/
lemma roots_eq_map_numberedRoots (h_sep : y.val.charpoly.Separable) (t : E →+* ℂ) :
    (y.val.charpoly.map t).roots = (univ : Finset n).val.map (numberedRoots t y.val.charpoly) := by
  -- A separable polynomial of degree `card n` has `card n` distinct complex roots, so they can be
  -- numbered by `n`, and `roots_map_eq_map_numberedRoots` applies.
  obtain ⟨r, hr⟩ : ∃ r : n ↪ ℂ,
      univ.map r = ⟨(y.val.charpoly.map t).roots, nodup_roots h_sep.map⟩ :=
    Embedding.exists_of_card_eq_finset (by simp [card_roots_eq_natDegree])
  exact roots_map_eq_map_numberedRoots ⟨r, (congrArg Finset.val hr).symm⟩

/-- If the characteristic polynomial of y is separable, then each numbered root of its image under t
is a root of the characteristic polynomial of the image of y under t. -/
lemma isRoot_numberedRoots (h_sep : y.val.charpoly.Separable) (t : E →+* ℂ) (i : n) :
    (y.map t).val.charpoly.IsRoot (numberedRoots t y.val.charpoly i) :=
  isRoot_of_mem_roots (by simp [roots_eq_map_numberedRoots h_sep, charpoly_map])

lemma eval_interpolate_univ_node (r : n ↪ ℂ) (f : n → ℂ) (i : n) :
    (interpolate univ r f).eval (r i) = f i :=
  eval_interpolate_at_node _ r.injective.injOn (mem_univ i)

end

section

variable {E : Type} [Field.{0} E] [NumberField E] (K : Subgroup (GL n (𝔸f E))) (y : GL n E)

/-- Triples (xK, y, z): a coset of `K` in GL_n of the finite adeles, an element `y` of GL_n(E), and
a mark `z : Z`. In `New.Variety.countTerm` the type of marks is `Z = n`, the index of an eigenvalue
of `y`; the default is `Z = ℂ`. GL_n(E) acts by left multiplication on the coset, by
conjugation on `y`, and trivially on the mark. -/
def MarkedTriple (Z : Type := ℂ) : Type := (GL n (𝔸f E) ⧸ K) × GL n E × Z

instance instMulActionGeneralLinearGroupMarkedTriple {Z : Type} : MulAction (GL n E) (MarkedTriple K Z) :=
  @mulAction _ _ _ _ (.compHom _ toFinGL)
    (@mulAction _ _ _ _ (.compHom _ MulAut.conj) (.ofEndHom 1))

end

end New.Variety

end HeckeData

end
