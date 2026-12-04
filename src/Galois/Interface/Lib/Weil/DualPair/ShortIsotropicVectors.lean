module

public import Strip.Lib.Adelic.Reduction.FirstMinimumShortBases
public import Strip.Lib.Weil.DualPair.Defs
public import Strip.Lib.Weil.Fock.WeightedNorms
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.RationalPoints
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.General.Algebra.AbsIntegrallyClosed
public import Strip.Lib.Weil.DualPair.ShortIsotropicVectors

/-! # `Strip.Lib.Weil.DualPair.ShortIsotropicVectors`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Weil.DualPair.ShortIsotropicVectors`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.DualPair.ShortIsotropicVectors` for the overview. -/

@[expose] public section

noncomputable section

namespace New

section KernelDecay

open MeasureTheory Matrix Kronecker
  Fock WeilData Space Prod G IsDualFamily Heisenberg ENNReal

variable {E : Type} [Field E] [CMType E] {n n' p q : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (S : Space E n s) (T : Space E n' s')
  (a b : AutChar E) (g : G E s) (c : Matrix n q E)

variable {g c} {R : Type*} [CommRing R] [Nontrivial R] {φ : 𝔸f E →+* R} [Fintype p] [DecidableEq p]

variable [WeilData E] [Fintype q] {S T}

/-! ### Short isotropic vectors -/

section AdelicPoints

variable {E n ι : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype ι] {s : n → ℤˣ}
  (V : Space E n s)

/-- The mean over the adelic points of the span of vectors `z i` may be computed in the coordinates
`c ↦ ∑ c i • z i`, as a mean over adelic `c` modulo rational `c`, if the function is continuous and
periodic under the rational points. -/
lemma Space.subspaceMean_span_range {E n ι : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] [Fintype ι] {s : n → ℤˣ} (V : Space E n s) (z : ι → n → E) {F : (n → 𝔸 E) → ℂ}
    (hF : IsContPeriodic (V.ratPoints (Submodule.span E (Set.range z)))
      fun x : V.adelicPoints (Submodule.span E (Set.range z)) ↦ F x) :
    V.subspaceMean (Submodule.span E (Set.range z)) F =
      quotMean (New.ratVectors E ι) fun c : ι → 𝔸 E ↦ F (∑ i : ι, c i • V.vecAtPoint (z i)) := by
  have := V.compactSpace_adelicPoints_quotient (Submodule.span E (Set.range z))
  exact (quotMean_comp (New.ratVectors E ι) (V.adelicCombination z) hF
    (V.ratVectors_le_comap_adelicCombination z) (V.adelicCombination_surjective z)
    (V.continuous_adelicCombination z)).symm

end AdelicPoints

end KernelDecay

end New

end
