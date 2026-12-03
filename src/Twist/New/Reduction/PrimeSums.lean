module

import Mathlib.Data.Rat.Cast.OfScientific
public import Strip.New.Reduction.Data.AdmissibleData
import Strip.New.Reduction.Data.LevelAndTwists
import Strip.New.Reduction.Data.Sizes
public import Strip.New.Reduction.PrimeSums

/-! # `Strip.New.Reduction.PrimeSums`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Reduction.PrimeSums`, split out of it in the layered
refactor (stage 3). See `Strip.New.Reduction.PrimeSums` for the overview. -/

@[expose] public section

noncomputable section

open Real Finset

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

namespace Data

open Parameters
open TauCeti.OneSidedBound (towerDeg)

variable {P : Parameters} (D : Data P)

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` is at least `m k b · towerDeg s`, the
lower bound `b · towerDeg s` of `D.directionAmount` times `m k` (valid for both exponent profiles;
it is only used for `mainAmount_nonneg`). Here `m` is the number of theta lifts, `k = r + 1 - m` is
the rank of the source (`r` that of the target) and `b` is the weight on `D.bPlaces`. -/
lemma le_mainAmount : D.m * D.k * (D.b * towerDeg D.towerExp) ≤ D.mainAmount := by
  grw [mainAmount, ← D.card_aPlaces, D.directionAmount_mem_Icc.1]

/-- The main amount `D.mainAmount` is nonnegative. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := le_trans (by positivity) D.le_mainAmount

end Data

end New

end
