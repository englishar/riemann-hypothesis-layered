module

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.NumberTheory.NumberField.Countable
public import Strip.Lib.Adelic.Adeles.LocalFactors
public import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent
import Strip.Lib.Adelic.Adeles.IdeleModulus
import Strip.Lib.Adelic.Reduction.FirstMinimumShortBases
public import Strip.Lib.Adelic.Adeles.SemilocalProducts

/-! # `Strip.Lib.Adelic.Adeles.SemilocalProducts`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Adeles.SemilocalProducts`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Adeles.SemilocalProducts` for the overview. -/

@[expose] public section

noncomputable section

namespace New

/-!
## Measure, zeta function and generalized index of the product of completions

Here `O` is the subring `New.SemilocalField.O` of `New.LocProd S`, the product of the rings of
integers; it is compact, open and of volume one. The units of `New.LocProd S` embed openly into
`New.LocProd S` (`IsOpenUnits`). For `S` stable under conjugation, `New.LocProd S` has a continuous
involution, and `O` satisfies `New.IsAdelic` under `HasEnoughRootsOfUnity E 5040`: it is open,
compact, stable under `star` and a valuation pair, and it contains a skew unit and an element of
norm `-1`.
-/

section SemilocalPlace

open Filling NumberField FinitePlace MeasureTheory Valued Pi Pointwise SemilocalField Floors ENNReal
  Function Finset

variable {E : Type} [Field E] [NumberField E] (S : Finset (FinPlace E))

/-- The diagonal ring homomorphism from `E` to the product of the completions `E_w`, `w ∈ S`. -/
abbrev ratToPlaces : E →+* LocProd S := (evalPlaces S).comp (algebraMap E (𝔸f E))

/-- The ring of `S`-integers of `E`: the elements integral at every finite place outside `S`. -/
abbrev Filling.ratIntegralOff : Subring E := (integralOff S).comap (algebraMap E (𝔸f E))

instance instIsOpenUnitsLocProd : IsOpenUnits (LocProd S) := ⟨Units.isOpenEmbedding_val⟩

/-! ### Zeta function and measure -/

/-- The projection carries Haar measure on the adeles that are integral off `S` to `New.volÔ E`, the
mass of `New.Ô E`, times the Haar measure of `New.LocProd S` that gives `O` mass one. -/
lemma map_evalPlaces_restrict_volume :
    (volume.restrict (integralOff S : Set (𝔸f E))).map (evalPlaces S) =
      volÔ E • (volume : Measure (LocProd S)) := by
  -- Every point of `LocProd S` lifts to a translation preserving `integralOff S`, so the image
  -- measure is invariant; compare it with `volume` on `O`, whose preimage in `integralOff S` is
  -- `Ô E`.
  have lift : HasAddStableLifts (evalPlaces S).toAddMonoidHom (integralOff S : Set (𝔸f E)) :=
    fun y ↦ ⟨adeleOfLocal S y, by simp [add_mem_cancel_left, add_mem_cancel_right]⟩
  have preimage : evalPlaces S ⁻¹' (O : Subring (LocProd S)) ∩ integralOff S = Ô E :=
    Set.ext fun _ ↦ (mem_Ô_iff S).symm
  have h_map :
      volume ((O : Subring (LocProd S)) : Set (LocProd S)) •
          (volume.restrict (integralOff S : Set (𝔸f E))).map (evalPlaces S).toAddMonoidHom =
        volume (Ô E : Set (𝔸f E)) • (volume : Measure (LocProd S)).neg := by
    rw [← preimage]
    exact measure_smul_map_restrict_eq_smul_neg volume volume (by measurability)
      (isOpen_integralOff S).measurableSet lift isCompact_O.measurableSet
  -- `O` has volume one, and Haar measure on `LocProd S` is invariant under negation.
  simpa [volume_O] using h_map

/-- In the ring of integers `O` of `LocProd S`, the `r` with `a * r ∈ O` form a subgroup of finite
index: its index `denomIndex O a` is nonzero (an infinite index is `0`). -/
lemma denomIndex_ne_zero (a : LocProd S) : denomIndex (O : Subring (LocProd S)) a ≠ 0 :=
  isCompact_O.relIndex_ne_zero_add (isOpen_O.preimage (continuous_const_mul _))

/-! ### The generalized index and the product formula -/

/-- Let `y ≠ 0` be an `S`-integer of the totally complex field `E`. By the product formula, the
square root of its generalized index in `LocProd S` is at most `∏ v, ‖Φ v y‖`, the product over
the infinite places. -/
lemma sqrt_genIndex_le_prod_norm [IsTotallyComplex E] [PlaceEmbedding E] {y : E} (hy_ne : y ≠ 0)
    (hy_int : y ∈ ratIntegralOff S) :
    √(genIndex (ratToPlaces S y)) ≤ ∏ v : InfinitePlace E, ‖Φ v y‖ := by
  classical
  -- By the product formula, `|N y|⁻¹` is the product of `‖y‖` over all finite places, and the
  -- factors off `S` are at most `1`. So the index is at most `|N y| = ∏ v, ‖Φ v y‖ ^ 2`.
  let f (w : FinPlace E) : ℝ := ‖algebraMap E (𝔸f E) y w‖
  have hf_fin : HasFiniteMulSupport f :=
    (hasFiniteMulSupport hy_ne).preimage (f := equivHeightOneSpectrum.symm) (by simp)
  have h_eq : |(Algebra.norm ℚ y : ℝ)|⁻¹ = ∏ w ∈ S ∪ hf_fin.toFinset, f w :=
    (by exact_mod_cast (prod_eq_inv_abs_norm hy_ne).symm : _ = ∏ᶠ w : FinitePlace E, w y).trans <|
      (finprod_comp_equiv equivHeightOneSpectrum.symm).symm.trans
        (finprod_eq_prod_of_mulSupport_toFinset_subset f hf_fin subset_union_right)
  rw [Real.sqrt_le_left (by positivity), genIndex_eq_inv_prod_norm, ← prod_pow,
    ← abs_norm_eq_prod_norm_sq]
  refine inv_le_of_inv_le₀ (by simp [hy_ne]) (h_eq.trans_le <| (prod_le_prod_of_subset_of_le_one₀
    subset_union_left (fun _ _ ↦ norm_nonneg _) fun w _ hw ↦ by
      simpa [f] using (mem_integralOff S).1 hy_int w hw).trans_eq (S.prod_coe_sort f).symm)

end SemilocalPlace

end New

end
