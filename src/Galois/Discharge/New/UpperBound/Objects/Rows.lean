module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Rat.Cast.OfScientific
public import Twist.New.UpperBound.Objects.AuxiliaryPair
public import Strip.New.UpperBound.Objects.Columns
public import Strip.New.UpperBound.Objects.Parameters
import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Strip.Lib.Adelic.AutomorphicForms.Cuspidality
import Twist.Lib.Weil.Seesaw
public import Galois.Glue.New.UpperBound.Objects.Rows

/-! # `Strip.New.UpperBound.Objects.Rows`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.New.UpperBound.Objects.Rows`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.Rows` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

/-!
## Harish-Chandra parameters on the seesaw spaces and descent pairs

* `New.Data.isHCParam_paramY`: the parameters on Y_m are those of the weight of the algebraic forms
  on this space.

Parameters are doubled so as to be integers.
-/

section Parameters

open Finset Nat Fintype Exchange

variable {P : Parameters} (D : Data P)

attribute [-grind] m_even

/-- At every infinite place `v`, the parameter `D.paramW v` decreases along the numbering
`D.basisNumber` of the basis of `Y₀`: exactly `D.basisNumber i` of its entries exceed the entry at
`i` (`decreasingPosition` is the number of larger entries). -/
lemma decreasingPosition_paramW (v : D.Φ) (i : D.RowIndex) :
    decreasingPosition (D.paramW v) i = D.basisNumber i :=
  decreasingPosition_eq_of_bijective D.basisNumber.bijective (fun _ _ ↦ D.paramW_lt_iff v) i

end Parameters

end New.Data

end
