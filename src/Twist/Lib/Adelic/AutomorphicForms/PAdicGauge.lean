module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Topology.MetricSpace.Ultra.Pi
public import Strip.Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Strip.Lib.Adelic.Reduction.DefiniteClassSums
public import Strip.Lib.GLn.SchurModule.GramMatrix
import Strip.Lib.GLn.SchurModule.SchurNorm
import Strip.Lib.GLn.SchurModule.WeylKernel
import Strip.Lib.General.LinearAlgebra.MatrixNormBounds
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import TauCeti.NumberTheory.Padics.Cardinality
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Topology.Algebra.Nonarchimedean.Completion
import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.WittVector.Cyclotomic
public import Strip.Lib.Adelic.AutomorphicForms.PAdicGauge

/-! # `Strip.Lib.Adelic.AutomorphicForms.PAdicGauge`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.AutomorphicForms.PAdicGauge`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.AutomorphicForms.PAdicGauge` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open NormedField Space IsUltrametricDist Matrix Function
open NumberField (InfinitePlace)

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {p : ℕ} [Fact p.Prime]
  (g d : Gf E n) {k : Gf E n}

variable [ι : PadicPlace p] {ξ : WeylIndex n κ → ℂ}

/-! ### Integral forms -/

/-- If the values of an algebraic form `φ` at the points integral above `p` have `ι`-integral
coordinates, then `φ g` has gauge at most `1` at `g` for every `g`. -/
lemma weylGauge_le_one_of_integralAbove (φ : AlgForm (E := E) n κ e)
    (h_coord : ∀ g ∈ integralAbove n p, ∀ i : WeylIndex n κ, ‖ιₚ (φ.val g i)‖ ≤ 1) (g : Gf E n) :
    weylGauge κ e g (φ.val g) ≤ 1 := by
  -- Move `g` by a rational `γ` to an element integral above `p`; the gauge does not change.
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1
  have h_equivariant : φ.val ((stdSpace E n).embFin γ * g) =
      (stdSpace E n).weightRep κ e γ (φ.val g) := φ.property.2 γ g
  rw [← weylGauge_embFin g γ, ← h_equivariant]
  exact (weylGauge_le_one_iff _ hγ).2 (h_coord _ hγ)

end New

namespace New

open Matrix NumberField MvPolynomial ComplexConjugate ComplexOrder Subgroup Real «GL» Finset

section
section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [Fintype n]
  [DecidableEq n]

/-! ### Places and letters -/

/-- The algebra map sending the variable (τ, i, h) to the sum of the variables (τ, i, a) over
the indices a with sign s(a) = c and ord(a) = h. -/
def fockLetters {Φ : Type} (s : r → ℤˣ) (ord : r → ℕ) (c : ℤˣ) :
    MatrixPoly (Σ _ : Φ, n) ℂ →ₐ[ℂ] MvPolynomial (Φ × n × r) ℂ :=
  aeval fun x : (Σ _ : Φ, n) × ℕ ↦ ∑ a : r with s a = c ∧ ord a = x.2, X (x.1.1, x.1.2, a)

/-- The linear map sending ξ of weight κ to its polynomial `New.toPoly` ξ, with each variable
(τ, i, h) replaced by ∑ X(τ, i, a) over s(a) = c, ord(a) = h. -/
def letterPoly {Φ : Type} [Fintype Φ] [DecidableEq Φ] (s : r → ℤˣ) (ord : r → ℕ) (c : ℤˣ)
    (κ : Φ → ℕ → ℕ) : (WeylIndexFamily (fun _ : Φ ↦ n) κ → ℂ) →ₗ[ℂ] MvPolynomial (Φ × n × r) ℂ :=
  (fockLetters (r := r) (n := n) (Φ := Φ) s ord c).toLinearMap ∘ₗ toPoly (fun _ ↦ n) κ

end

/-! ### Forms of a level and the class sum metric -/

end

namespace LevelPlaces

section

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (P : LevelPlaces E)

/-- The chosen places are pairwise distinct, and none is the conjugate of itself or of another. -/
instance isConjApart_chosenPlace : IsConjApart P.chosenPlace where
  injective := P.apart.injective.comp Sum.inl_injective
  star_ne _ _ := P.apart.star_ne (.inl _) (.inl _)

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

section InnerProduct

variable (σ : ℂ ≃+* ℂ) (φ φ' : S.LevelForm H χ κ e)

/-- A form is fixed by the elements of `New.stdLevel E n`, the stabiliser of the standard lattice,
that reduce to `1` at all places of `S`. -/
lemma LevelForm.algFormRep_eq_self_of_mem {k : Gf E n} (hk : k ∈ levelOf S.placeAt ⊥) :
    algFormRep κ e k φ.val = φ.val := by
  simp [levelSpace_levelOf_apply φ.prop _ 1 (mem_levelOf.mp hk).2]

instance instFiniteDimensionalComplexLevelForm : FiniteDimensional ℂ (S.LevelForm H χ κ e) := finite_levelSpace_smoothFormRep

end InnerProduct

end LevelPlaces

end New

end
