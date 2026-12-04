module

import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.PicardGroup
public import Strip.Lib.LocalGL.Shintani.CosetDescent
public import Strip.Lib.General.NumberTheory.FrobeniusOrbits
import Strip.Lib.LocalGL.Green.CuspidalFunctions
import Galois.Interface.Lib.LocalGL.Green.LabelCharacters
public import Galois.Interface.Lib.General.Groups.CharacterTheory
public import Galois.Interface.Lib.LocalGL.Green.TauFunctions

/-! # `Galois.Proof.Lib.LocalGL.Shintani.LiftingGreenCharacters`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.LocalGL.Shintani.LiftingGreenCharacters`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.LocalGL.Shintani.LiftingGreenCharacters` for the overview. -/

@[expose] public section

/-!
## Frobenius reciprocity for parabolically induced characters

A criterion for the element `∑ conj (χ g) g` of a parabolically induced character `χ` to kill a
vector, in terms of the sum over the block upper triangular matrices.
-/

namespace New

open MonoidAlgebra Representation Finset Fintype Matrix

attribute [local instance low] Fintype.ofFinite

variable {k n V ι : Type*} [Field k] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]

@[simp]
lemma evalGL_detChar (χ : MulChar k ℂ) (g : GL n k) : (detChar χ).evalGL g = χ g.val.det := by
  simp [Hall.evalGL, detChar, det_eq_sign_charpoly_coeff]

end New
