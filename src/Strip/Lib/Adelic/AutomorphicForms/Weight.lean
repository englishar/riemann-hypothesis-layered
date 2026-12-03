module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.Weil.Unramified.SplitHecke
public import Strip.Lib.Adelic.Unitary.CongruenceLevels
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import Strip.Lib.Weil.Unramified.HeckeGL

/-! # `Galois.Discharge.Lib.GaloisRep.Main.Defs`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.GaloisRep.Main.Defs`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.GaloisRep.Main.Defs` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Weights, Hecke polynomials and eigenforms on the definite unitary group

Besides the notions of the file head, this section defines `New.HasLabel`, a condition on the action
of `GL n` of the residue field at `w`.
-/

section FormDefs

open NumberField Polynomial Function

namespace New

variable {E n M : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  (f : Gf E n → M → ℂ) {w : FinPlace E} (hw : star w ≠ w)

variable (E) in
/-- Weights. For `κ : Weight E` and an infinite place `v` of `E`, `κ.1 v h` is the number of columns
of height `h` of a Young diagram, and `κ.2 v` is an integer exponent of the determinant. -/
abbrev Weight : Type := (InfinitePlace E → ℕ → ℕ) × (InfinitePlace E → ℤ)

end New

end FormDefs

end
