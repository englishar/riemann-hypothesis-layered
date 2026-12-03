module

public import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Pi
public import Strip.Lib.Adelic.QuotientMeasure.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Lebesgue.SublevelGrowth
public import Strip.Lib.General.Measure.IntegralOperators

@[expose] public section

section IntegralOperators

open MeasureTheory Measure Fin Fintype

namespace New

variable {V Y X I A : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace X] [Monoid A]

/-! ### Padded tuples and units -/

open scoped Classical in
/-- The element `c` as a unit if it is invertible, and the unit `1` otherwise. -/
noncomputable def unitOrOne (c : A) : Aˣ := if h : IsUnit c then h.unit else 1

@[simp]
lemma unitOrOne_val (c : Aˣ) : unitOrOne (c : A) = c := by simp [unitOrOne]

end New

end IntegralOperators


/-! # `Strip.Lib.General.Measure.IntegralOperators`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.General.Measure.IntegralOperators`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Measure.IntegralOperators` for the overview. -/

@[expose] public section

section IntegralOperators

open MeasureTheory Measure Fin Fintype

namespace New

variable {V Y X I A : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace X] [Monoid A]

/-! ### Padded tuples and units -/

/-- The sequence indexed by `ℕ` that is the tuple `c` at indices below `n`, `t` at index `n`, and
`1` at indices above `n`. -/
def padTuple {C : Type*} {n : ℕ} [One C] (c : Fin n → C) (t : C) (a : ℕ) : C :=
  if h : a < n then c ⟨a, h⟩ else if a = n then t else 1

/-- If the units are open in `A` and carry the subspace topology, then `unitOrOne` (an element as a
unit, or `1` if it is not invertible) is continuous at every unit `c`. -/
lemma continuousAt_unitOrOne (c : Aˣ) [TopologicalSpace A] [h : IsOpenUnits A] :
    ContinuousAt unitOrOne (c : A) := by
  -- The units embed openly in `A`, and `unitOrOne` is a left inverse of the embedding.
  rw [← h.isOpenEmbedding_unitsVal.continuousAt_iff,
    show unitOrOne ∘ (Units.val : Aˣ → A) = id from funext unitOrOne_val]
  exact continuousAt_id

end New

end IntegralOperators
