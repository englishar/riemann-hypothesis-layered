module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
public import Strip.New.Reduction.Data.AdmissibleData
import Strip.New.Reduction.Data.LevelAndTwists
public import Strip.New.Reduction.Data.Sizes

/-! # `Strip.New.Reduction.Data.Sizes`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Reduction.Data.Sizes`, split out of it in the layered
refactor (stage 3). See `Strip.New.Reduction.Data.Sizes` for the overview. -/

@[expose] public section

namespace New.Data

open Real Set Parameters

variable {P : Parameters} (D : Data P)

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-- The number `f` of infinite places of the field `E` of the data is even. -/
lemma f_even : Even D.f := by
  rw [f, P.numInfPlaces_E, TauCeti.OneSidedBound.towerDeg_eq]
  simp [Nat.even_pow, D.towerExp_ne_zero]

end New.Data
