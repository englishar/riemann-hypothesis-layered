module

public import Mathlib.NumberTheory.Padics.Complex

/-!
# From `ℂ` to `ℂ_p`

An isomorphism of `ℂ` onto the algebraic closure of `ℚ_p`, followed by the inclusion into `ℂ_p`
(`New.complexToCp`). The finite places of the twisted lattices
(`Comparison.New.Reduction.Lattices.TwistedLattice`) are read through it.
-/

@[expose] public section

noncomputable section

namespace New

variable {p : ℕ} [Fact p.Prime]

/-- The ring homomorphism from `ℂ` to `ℂ_p` obtained by composing an isomorphism `ι` from `ℂ` onto
the algebraic closure of `ℚ_p` with the inclusion into `ℂ_p`. -/
abbrev complexToCp (ι : ℂ ≃+* PadicAlgCl p) : ℂ →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp ι.toRingHom

end New
