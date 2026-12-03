module

import TauCeti.MeasureTheory.Measure.Disintegration.Continuous
public import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Separation.CompletelyRegular
public import Strip.Lib.General.Groups.CongruenceSubgroups
import Strip.Lib.Adelic.QuotientMeasure.Basic
import Strip.Lib.Adelic.Witt.WittTheorem
import Strip.Lib.Base
import Strip.Lib.General.Measure.HaarModulus
public import Strip.Lib.General.Measure.QuadricDisintegration

/-! # `Strip.Lib.General.Measure.QuadricDisintegration`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.General.Measure.QuadricDisintegration`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.Lib.General.Measure.QuadricDisintegration` for the overview. -/

@[expose] public section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Ring Units Function Set TraceOne

variable (A : Type) [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]

variable {A}

variable [P : Place A] {ι : Type} [Fintype ι] [DecidableEq ι] (u : Aˣ) (T : Matrix ι ι A)
  (b : skewAdjoint A) (μ : Measure (ι → A)) {κ : Type*} [Fintype κ]

/-! ### Lemmas on measures, and the hyperbolic plane plus a form -/

/-- A continuous function f ≥ 0 of compact support has a finite integral against a measure ζ that
is finite on compact sets. -/
lemma lintegral_lt_top_of_hasCompactSupport {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z}
    [TopologicalSpace Z] [BorelSpace Z] [IsFiniteMeasureOnCompacts ζ] {f : Z → NNReal}
    (hf : Continuous f) (hf_supp : HasCompactSupport f) : ∫⁻ y : Z, f y ∂ζ < ∞ := by
  have h_int : Integrable (fun y : Z ↦ (f y : ℝ)) ζ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hf_supp.comp_left NNReal.coe_zero)
  simp [lintegral_coe_eq_integral f h_int]

/-- Let `F` be nonnegative and jointly continuous in `x : X` and `y : Z`, vanishing for `y`
outside a common compact set. If `ζ` is finite on compact sets, then `x ↦ ∫⁻ y, F x y ∂ζ` is
continuous and finite. -/
lemma continuous_lintegral_and_lt_top {X Z : Type*} [TopologicalSpace X]
    [MeasurableSpace Z] {ζ : Measure Z} [TopologicalSpace Z] [T2Space Z] [BorelSpace Z]
    [IsFiniteMeasureOnCompacts ζ] {k : Set Z} {F : X → Z → NNReal}
    (hk : IsCompact k) (hF : Continuous ↿F) (h_supp : ∀ (x : X) (y : Z), F x y ≠ 0 → y ∈ k) :
    Continuous (fun x : X ↦ ∫⁻ y : Z, F x y ∂ζ) ∧
    ∀ x : X, ∫⁻ y : Z, F x y ∂ζ < ∞ :=
  ⟨continuous_lintegral_of_compact_support hk hF h_supp, fun x ↦
    lintegral_lt_top_of_hasCompactSupport (hF.uncurry_left x)
      (.of_support_subset_isCompact hk (h_supp x))⟩

end New.Floors
