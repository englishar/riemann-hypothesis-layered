module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Rat.Cast.OfScientific
public import Twist.New.UpperBound.Objects.AuxiliaryPair
public import Strip.New.UpperBound.Objects.Columns
public import Strip.New.UpperBound.Objects.Parameters
import Strip.Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Strip.Lib.Adelic.AutomorphicForms.Cuspidality
import Twist.Lib.Weil.Seesaw
public import Twist.New.UpperBound.Objects.Rows

/-! # `Strip.New.UpperBound.Objects.Rows`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.UpperBound.Objects.Rows`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.Rows` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Data

/-!
## Levels and Weil representation data along the chain of spaces

* `New.Data.levelY`: the integral points of `U(Y_j)` that reduce to 1 at all level places
  `New.Data.levelPlaces` (the chosen places above p₀p₁ and those of Q).
* `New.Data.LevelReductionsY`: the group of families of reductions at the level places.
* `New.Data.pointDatumY`: the datum named by the indicator of the inclusion `Y_j → Y_{j+1}` modulo
  the level places `New.Data.levelPlaces`.
-/

section ChainData

open stdLevel

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

/-- At a place w of the modulus Q of ϑ the character `D.liftTamePart ϑ j w` = ω_w^j ψ_w equals the
tame part ψ_w = `ϑ.tamePart w` of ϑ, since w is not chosen and ω = `D.chiMLocal` is trivial at such
places. -/
lemma liftTamePart_eq_of_mem_Q (w : ϑ.Q) : D.liftTamePart ϑ j w = ϑ.tamePart w := by
  simp [liftTamePart, IsChosen, (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl w.prop)).right.left]

end ChainData

end New.Data

end
