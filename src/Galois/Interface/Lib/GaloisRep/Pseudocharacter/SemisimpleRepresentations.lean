module

import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.LinearAlgebra.Trace.Idempotent
public import Galois.Interface.Lib.General.NumberTheory.CoefficientRings
import Strip.Lib.ClassField.Places.DecompositionCompletion
public import Strip.Lib.General.LinearAlgebra.MatrixNormBounds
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
import Galois.Interface.Lib.PadicHodge.PeriodRings.Ainf
public import Galois.Interface.Lib.General.LinearAlgebra.MatrixPolynomials

/-! # `Galois.Proof.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Twists by characters and cancellation of characters

* `New.twistByChar`, `New.IsTraceNondeg.twist`: the twist by a character, which keeps nondegeneracy.

The proof of `New.IsTraceNondeg.exists_cancel_chars` decomposes both sides at once through a product
of matrix algebras (`New.exists_wedderburn`). It then shows that the common virtual character has
multiplicities in `ℕ`.
-/

section CharacterCancellation

open Matrix Submodule Pi Fintype Function

variable {k G m n t : Type} [Field k] [Group G] [Fintype m] [DecidableEq m] [Fintype n] [Fintype t]
  (μ : G →* kˣ) (R : G →* GL m k)

/-- For a character μ of G and a matrix representation R over k, the representation g ↦
μ(g)R(g). -/
noncomputable abbrev New.twistByChar : G →* GL m k :=
  MonoidHom.mk' (fun g ↦ μ g • R g) (by aesop (add simp smul_mul_smul))

end CharacterCancellation

/-!
## Stable lattices for ℓ-adic representations of compact groups

* `New.Selmer.IsLatticeIn`: a representation u with values in matrices over O is conjugate to a
  given ℓ-adic representation r.

Auerbach's lemma (`New.exists_auerbach`) gives a basis in which all entries have norm at most 1.
Baire's theorem and compactness put them in one finite extension.
-/

namespace New

open Matrix Filter Set Prod IntermediateField InfiniteGalois Units CoeffRing

variable {ℓ : ℕ} [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {G : Type} [Group G] {O : CoeffRing ℓ}

/-- The `O`-valued representation `u` is a lattice in `r`: there is one `P` in `GL n ℚ̄_ℓ` with
`P⁻¹ * r g * P = u g` for all `g` in `G`, where `u g` is read in `ℚ̄_ℓ` through the inclusion
`O.val.val` of `O` into `ℚ̄_ℓ`. -/
def Selmer.IsLatticeIn (r : G →* GL n (PadicAlgCl ℓ)) (u : G →* Matrix n n O) : Prop :=
  ∃ P : GL n (PadicAlgCl ℓ), ∀ g : G, ↑(P⁻¹ * r g * P) = (u g).map O.val.val

end New

end
