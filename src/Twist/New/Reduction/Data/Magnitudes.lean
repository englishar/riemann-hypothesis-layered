module

import Mathlib.Data.Rat.Cast.OfScientific
public import Strip.New.Reduction.Data.AdmissibleData
public import Strip.New.Reduction.Data.Magnitudes

/-! # `Strip.New.Reduction.Data.Magnitudes`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Reduction.Data.Magnitudes`, split out of it in the layered
refactor (stage 3). See `Strip.New.Reduction.Data.Magnitudes` for the overview. -/

@[expose] public section

noncomputable section

open Real Set Finset Nat NeZero

namespace New.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-! ### Sizes of the derived parameters -/

/-- An upper exponent of `A log A` is one of `log A!`. -/
instance instHasLogUpperLogCastRealFactorialOfHMul [D.HasLogUpper (A * Real.log A) l] : D.HasLogUpper (Real.log A !) l := by
  have h_le : Real.log A ! ≤ Real.log (A ^ A) := by grw [factorial_le_pow, cast_pow]
  exact hasLogUpper_of_le_of_nonneg h_le (log_natCast_nonneg A !)

end New.Data

end
