module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Finite.Irreducible
public import Strip.Lib.LocalGL.Green.FaithfulCharacter
public import Strip.Lib.LocalGL.Green.HallAlgebra
import Strip.Lib.General.NumberTheory.FrobeniusOrbits
import Strip.Lib.LocalGL.Green.CuspidalFunctions
public import Galois.Glue.Lib.LocalGL.Green.TauFunctions

/-! # `Strip.Lib.LocalGL.Green.TauFunctions`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.LocalGL.Green.TauFunctions`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.LocalGL.Green.TauFunctions` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

section LabelDegree

open Module Matrix Finset Complex Hall Fintype ComplexOrder LinearMap GeneralLinearGroup

variable {k n : Type*} {r : ℕ}
  (K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] [Fintype n] {c : Polynomial k}

/-- A label stays a label over an extension field, as a finite field is perfect. -/
lemma IsLabel.map (hc : IsLabel r c) : IsLabel r (c.map (algebraMap k K)) := by
  obtain ⟨h_monic, h_sqfree, h_deg, h_coeff⟩ := hc
  have h_sep : c.Separable := PerfectField.separable_iff_squarefree.mpr h_sqfree
  exact ⟨h_monic.map _, h_sep.map.squarefree, by simpa, by simpa⟩

end LabelDegree

end New

end
