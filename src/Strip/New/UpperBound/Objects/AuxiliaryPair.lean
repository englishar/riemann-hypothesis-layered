module

import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.GLn.SchurModule.WeylKernel
public import Strip.Lib.General.Algebra.LevelModulus
public import Strip.Lib.Weil.Unramified.HeckeTransfer
import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Strip.Lib.ClassField.HeckeCharacter.TameModulus
import Strip.Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Strip.Lib.DiscreteSeries.Theta.FockJointHarmonics
import Strip.Lib.DiscreteSeries.Theta.LocalCorrespondence
import Strip.Lib.GLn.SchurModule.SchurNorm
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

/-! # `Twist.New.UpperBound.Objects.AuxiliaryPair`: `Strip` part

The `Strip`-layer declarations of `Twist.New.UpperBound.Objects.AuxiliaryPair`, split out of it in the layered
refactor (stage 3). See `Twist.New.UpperBound.Objects.AuxiliaryPair` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Descent pairs, their level and their lifts

Block 0 is the image of the embedding r ↪ n, block 1 the rest (`New.rangeParabolic`).

* `New.DescentPair.HasLiftHeckePolynomial`: a form on V has the Hecke polynomials of a lift of a
  given eigensystem.
-/

section DescentPair

open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Rows Sum

section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] (S : LevelPlaces E) (u : r ↪ n)

/-- The finite group given by the product over the M-places w of GL_r of the residue field at w. -/
abbrev LevelPlaces.ChosenGL (r : Type) [Fintype r] [DecidableEq r] : Type :=
  ∀ i : S.ChosenIndex, GL r (ResField (S.chosenPlace i))

/-! ### Levels at the places of M and Q -/

/-- The homomorphism sending (g_w) in ∏_M GL_r(k_w) to the family equal to diag(g_w, 1) at the
places of M and 1 at those of Q. -/
def firstBlockHom :
    S.ChosenGL r →* ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)) :=
  MonoidHom.pi fun
    | .inl i => (u.extendGL _).comp (Pi.evalMonoidHom _ i)
    | .inr _ => 1

end

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  [WeilData E]

/-! ### Descent pairs and their forms on V -/

/-- A descent pair: places M and Q, a space W of rank r with an index `numbering` on its basis
vectors, an embedding of indices into n > r, column multiplicities k⁺ and k⁻, and a character
μ = `u1Char` whose tame part is trivial off M and Q. -/
structure DescentPair extends LevelPlaces E where
  /-- The signs of the basis vectors of `W` at the infinite places. -/
  signs : r → ℤˣ
  /-- The hermitian space `W` of rank `r` with the given signs, as a `New.Space`. -/
  W : Space E r signs
  /-- The embedding of the index set of the basis of `W` in that of `V = I_n`. -/
  incl : r ↪ n
  /-- An index for each basis vector of `W`; under `New.DescentPair.FitsParams` it numbers the
  vectors within each sign. -/
  numbering : r → ℕ
  /-- k⁺: the number of columns of height `i` of the partition at `τ` for the sign `1`, as a
  function of `τ` and `i`. -/
  colsPlus : InfinitePlace E → ℕ → ℕ
  /-- k⁻: the number of columns of height `i` of the partition at `τ` for the sign `-1`, as a
  function of `τ` and `i`. -/
  colsMinus : InfinitePlace E → ℕ → ℕ
  /-- The character μ of `U(1)(𝔸)`, trivial on rational points. -/
  u1Char : AutChar E
  /-- The weight of `u1Char`, an integer for each infinite place. -/
  weight : InfinitePlace E → ℤ
  /-- The tame part of `u1Char`, a character ψ_w of the residue field for each finite place w. -/
  tamePart : ∀ w : FinPlace E, MulChar (ResField w) ℂ
  /-- The character `u1Char` has weight `weight` and tame part `tamePart`. -/
  hasWeight : u1Char.HasWeight weight tamePart
  /-- The tame part is trivial at every place other than the chosen places of `M` and `Q`. -/
  tame_eq_one : ∀ w : FinPlace E, w ∉ toLevelPlaces.places → tamePart w = 1
  /-- `W` has smaller rank than `V`: `r < n`. -/
  rank_lt : card r < card n

namespace DescentPair

attribute [instance] hasWeight

end DescentPair

end DescentPair

end New

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : New.LevelPlaces E`; we consider its quotient
ring.
-/

namespace New.LevelPlaces

open Matrix Fintype

variable {N : Type} [Fintype N] [DecidableEq N] {E : Type} [Field E] [CMType E]

/-- Let `X` be a choice of level places: the chosen places and the places of the twist. An element
of `stdLevel E N`, the stabiliser of the standard lattice in the finite adelic unitary group,
reduces to `1` modulo `X.levelModulus 1`, the product of all places of `X`, exactly if it reduces
to `1` modulo each place of `X`. -/
lemma ker_reductionGL_eq (X : LevelPlaces E) :
    (X.levelModulus 1).reductionGL.ker = (stdLevel.reduceFamily (n := N) X.placeAt).ker := by
  -- By the Chinese remainder theorem for matrices, it suffices to reduce at each place of `X`.
  ext k
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, funext_iff, Units.ext_iff,
    Modulus.matrix_eq_iff_map_modulusResidue_eq X.apart.injective X.ideal_levelModulus_one]
  refine forall_congr' fun i ↦ ?_
  rw [Rows.reductionGL_map_modulusResidue, Units.ext_iff]
  simp [stdLevel.reduceFamily]

/-- The quotient ring of `X.levelModulus e`, the modulus `M ^ e Q`, has as order the `e`-th power of
the product of the norms of the places of `M`, times the product of the norms of the places of
`Q`. -/
lemma card_levelModulus_residueRing (X : LevelPlaces E) (e : ℕ) :
    card (X.levelModulus e).ResidueRing =
      (∏ i : X.ChosenIndex, (X.chosenPlace i).q) ^ e * ∏ i : X.TwistIndex, (X.twistPlace i).q := by
  -- The cardinality of the residue ring is the absolute norm of the ideal, which is multiplicative.
  rw [card_eq_nat_card]
  change Nat.card (_ ⧸ (X.levelModulus e).ideal) = _
  rw [← Ideal.absNorm_eq_natCard]
  simp [levelModulus]

variable (N)

/-- Let `R` be the residue ring of `X.levelModulus 1`, the modulus M·Q, where M and Q are the
products of the chosen places and of the places of the twist of X. Then the order of `GL N R` is the
level index `stdLevelIndex (levelOf X.placeAt ⊥)`, with ⊥ the trivial subgroup. -/
lemma card_GL_levelModulus (X : LevelPlaces E) :
    card (GL N (X.levelModulus 1).ResidueRing) = stdLevelIndex (levelOf (n := N) X.placeAt ⊥) := by
  -- The level is the kernel of reduction modulo `X.levelModulus 1`, the preimage of the trivial
  -- subgroup of `GL N ResidueRing`; its index is that of the trivial subgroup.
  have h_level : levelOf (n := N) X.placeAt ⊥ = (X.levelModulus 1).levelOfSubgroup ⊥ := by
    rw [levelOf, MonoidHom.comap_bot, ← ker_reductionGL_eq, ← MonoidHom.comap_bot]
  rw [h_level, Modulus.stdLevelIndex_levelOfSubgroup, Subgroup.index_bot, card_eq_nat_card]

end New.LevelPlaces

end
