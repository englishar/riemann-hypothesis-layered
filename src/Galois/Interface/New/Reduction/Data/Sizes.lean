module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Basic
public import Strip.New.Reduction.Data.AdmissibleData
import Strip.New.Reduction.Data.LevelAndTwists
public import Twist.New.Reduction.Data.Sizes

/-! # `Strip.New.Reduction.Data.Sizes`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.Reduction.Data.Sizes`, split out of it in the layered
refactor (stage 3). See `Strip.New.Reduction.Data.Sizes` for the overview. -/

@[expose] public section

open TauCeti.OneSidedBound (l₀ towerDeg)

namespace New.Data

open Real Set Parameters

variable {P : Parameters} (D : Data P)

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-- The class number `h_E` of the CM field `E` of admissible data satisfies `log h_E ≤ x ^ 30`,
where `x = exp logX` is the length of the prime sum. -/
lemma log_classNumber_le : log (NumberField.classNumber D.E) ≤ D.x ^ 30 := by
  -- Tau Ceti bounds `h_E` by `|d_E| · 4^[E : ℚ]`, with `[E : ℚ] = 2 f`.
  have h_classNumber := NumberField.classNumber_le_bound D.E
  rw [abs_discr_eq_rootDiscr_pow, finrank_eq_two_mul_card_infinitePlace] at h_classNumber
  -- The last step compares sizes: `f ≤ x¹²` and `log rd_E ≤ 12 log x`.
  calc _ ≤ log ((D.rootDisc ^ D.f) ^ 2 * 4 ^ (2 * D.f)) :=
        log_le_log (mod_cast NumberField.classNumber_pos D.E) h_classNumber
    _ ≤ D.x ^ 30 := D.le_of_hasLogBound (by scale_grind D)

end New.Data
