module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.CategoryTheory.Shift.Basic
public import Strip.New.Spanning.Unfolding.TermStructure
public import Strip.New.Spanning.RemainingTerms.Data
public import Strip.New.Spanning.Unfolding.AmplitudeSums
import Strip.Lib.Adelic.Unitary.CongruenceLevels
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
import Strip.New.Spanning.Bessel.OpenCellPairing
import Strip.New.Spanning.RemainingTerms.SchurOrbit
import Strip.New.Spanning.Unfolding.Climbing
import Strip.New.Spanning.Unfolding.Packing
public import Strip.New.Spanning.RemainingTerms.Size

/-! # `Strip.New.Spanning.RemainingTerms.Size`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.RemainingTerms.Size`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.RemainingTerms.Size` for the overview. -/

@[expose] public section

/-!
## Second moment of a set of terms and transfer to cut Bessel functions

The second moment `New.Filling.secondMoment` sums the squared norms of the blocks, divided by `ν²`.
-/

section SecondMoment

open MeasureTheory ENNReal Finset

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type*}
  {S : Filling E 𝔰} [NormedAddCommGroup V]

lemma secondMoment_nonneg {A : S.Classes → S.ResidueGL → S.Classes → V} {Ω : Set S.ResidueGL} :
    0 ≤ secondMoment A Ω := by
  unfold secondMoment
  positivity

end New.Filling

end SecondMoment
