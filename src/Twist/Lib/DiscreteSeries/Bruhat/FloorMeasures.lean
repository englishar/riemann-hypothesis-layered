module

import TauCeti.Algebra.Group.AddChar.Basic
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.CategoryTheory.Countable
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.MeasureTheory.Integral.Pi
public import Strip.Lib.DiscreteSeries.Bruhat.FloorGroups
public import Strip.Lib.General.Measure.QuadricDisintegration
public import Strip.Lib.Adelic.QuotientMeasure.Basic
import Strip.Lib.General.Measure.IntegralOperators
public import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures

/-! # `Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure Sum Function ENNReal Fintype FloorGroups Filter TraceOne Place U
  Subgroup

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {l : ℕ}

variable [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  (ι : Type) [Fintype ι] [DecidableEq ι] (T : 𝔰.Form A) (m : ℕ)
  {n k Z : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### Hyperbolic bases, Weyl elements and changes of coordinates -/

variable {ι T m} (F : HyperbolicBasis ι T m) (b : Fin 𝔰.n) [MeasurableSpace Z] {ζ : Measure Z}

/-- Extension by zero from the middle block carries the volume to the Haar measure of `V_ϱ`. -/
lemma map_inclMatrix_middle_eq_floorVolume :
    volume.map (inclMatrix A (inr ∘ inl : 𝔰.MiddleIndex → 𝔰.BesselIndex) *ᵥ ·) =
      floorVolume 𝔰.top :=
  map_inclMatrix_eq_floorVolume _ (inr_injective.comp inl_injective) (by simp)

variable {μ ν : Measure T.G} [SFinite μ] [SFinite ν]
  (σ : ℕ → Measure T.G) [∀ l, SFinite (σ l)]
  {i j : ℕ} {s : T.G} {S : Subgroup T.G} {f : T.G → ℝ≥0∞}

@[fun_prop]
lemma continuous_weylElem [H : IsHermitianUnit T.splitGram] :
    Continuous (weylElem 𝔰.ϱ : (ℕ → Aˣ) → T.G) := by
  refine (Matrix.unitaryGroupOf.isClosedEmbedding_val H.isUnit).continuous_iff.2
    (continuous_matrix fun i j ↦ ?_)
  simp only [Function.comp_apply, weylElem, weylOn, Units.isUnit, and_true, and_self,
    ↓inverse_star_unit, Pi.star_apply, isUnit_star, star_star, Ring.inverse_invertible, invOf_units,
    of_apply]
  -- each entry is constant, a parameter, or its conjugate inverse
  split_ifs <;> fun_prop

end New.Floors

end
