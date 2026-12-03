module

import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Strip.New.Spanning.Frames.Densities
public import Strip.New.Spanning.Frames.StandardLevel
import Strip.Lib.General.LinearAlgebra.HermiteForm
public import Strip.New.Spanning.Frames.BesselVector

/-! # `Strip.New.Spanning.Frames.BesselVector`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Frames.BesselVector`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Frames.BesselVector` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A}

variable [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

/-- The inverse modulus of a unit `u` is its generalised index `genIndex u` (the inverse of the
factor by which `u` scales Haar measure), written as the square of its square root. -/
theorem IntegralPlace.inv_modulus_eq_sqrt_genIndex_sq (u : Aˣ) :
    (P.modulus u)⁻¹ = (ENNReal.ofReal √(genIndex u.val)) ^ 2 := by
  simp [modulus_eq_inv_genIndex, ← ofReal_pow, genIndex_pos, le_of_lt]

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

/-- For a large lattice datum and K(g) ≤ Z ≤ K, the number `Z.massRatio` = vol(Z) · vol(K(g)) / fl²,
with fl = `F.unipotentMass`, is positive and finite. -/
theorem massRatio_ne_zero_and_ne_top : Z.massRatio ≠ 0 ∧ Z.massRatio ≠ ∞ := by
  -- `Z` and K(g) are open, so of positive Haar measure, and integral, so of finite measure.
  have hZ_pos : F.groupMeasure Z ≠ 0 := Z.isOpen.measure_ne_zero _ ⟨1, one_mem _⟩
  have hK_pos : F.groupMeasure F.congruenceSubgroup ≠ 0 :=
    unitaryLevel_open_compact.1.measure_ne_zero _ ⟨1, one_mem _⟩
  have hZ_fin : F.groupMeasure Z ≠ ∞ := groupMeasure_ne_top Z.le_unitaryLevel_one
  have hK_fin : F.groupMeasure F.congruenceSubgroup ≠ ∞ :=
    groupMeasure_ne_top unitaryLevel_le_unitaryLevel_one
  simp [IntermediateGroup.massRatio, hZ_pos, hK_pos, hZ_fin, hK_fin, div_eq_top, mul_eq_top]

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
