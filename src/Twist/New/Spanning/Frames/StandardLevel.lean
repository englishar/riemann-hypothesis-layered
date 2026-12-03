module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.CategoryTheory.Countable
public import Mathlib.Topology.Algebra.ProperConstSMul
public import Strip.Lib.DiscreteSeries.Bruhat.QuadricBlocks
public import Strip.Lib.SiegelWeil.OneVector.FinitePlaceDensity
public import Strip.New.Spanning.Bessel.Basic
public import Strip.New.Spanning.Frames.Correlations
import Strip.Lib.Base
import Strip.Lib.General.LinearAlgebra.HermiteForm
import Strip.Lib.SiegelWeil.OneVector.StandardQuadrics
import Strip.New.Spanning.Frames.QuadricPlancherel
import Strip.New.Spanning.Frames.QuadricVolumes
import Strip.New.Spanning.Unfolding.BesselLevelStructure
public import Strip.New.Spanning.Frames.StandardLevel

/-! # `Strip.New.Spanning.Frames.StandardLevel`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Frames.StandardLevel`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Frames.StandardLevel` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Sum Fintype PlaceData FloorGroups Pointwise Place
  SemilocalField Finset

/-! ### The vector `x - (π π̄)⁻¹ t z` in the lattice basis -/

section TailVector

variable {A : Type} {𝔰 : Shape} [CommRing A] [StarRing A]

/-- The vector x − (ππ̄)⁻¹t z of X₀ ⊕ Az, for x in `𝔰.κ → A` and t in A, written in the lattice
basis `besselLatticeBasis 𝔰 π`. -/
def vectorOfLastEntry (π : Aˣ) (t : A) (x : 𝔰.κ → A) : 𝔰.BesselIndex → A :=
  (besselLatticeBasis 𝔰 π)⁻¹.val *ᵥ (0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -(π * star π)⁻¹ * t) ⊕ᵥ 0))

variable {π : Aˣ} {N t : A} {x : 𝔰.κ → A}

/-- Let `π π̄ = N`, let `h` be the form with Gram matrix `J = (latticeMiddleGram 𝔰 N).splitGram`,
and let `e = vectorOfLastEntry π t x`. Then (a) `h(e, e) = x* x - t t̄ / (π π̄)`, and (b)
`h(z, e) = t`. -/
lemma form_vectorOfLastEntry (hN : π * star ↑π = N) :
    let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (latticeMiddleGram 𝔰 N).splitGram
    let e : 𝔰.BesselIndex → A := vectorOfLastEntry π t x
    -- (a) the value h(e, e)
    star e ⬝ᵥ J *ᵥ e = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t ∧
    -- (b) the pairing h(z, e)
    (J *ᵥ e) 𝔰.z = t := by
  intro J e
  -- in the standard basis `e` has coordinates `v`, and the middle block is `middleGram`
  let B : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := besselLatticeBasis 𝔰 π
  let s : A := (π * star π)⁻¹.val * t
  let v : 𝔰.BesselIndex → A := 0 ⊕ᵥ ((x ⊕ᵥ fun _ : Unit ↦ -s) ⊕ᵥ 0)
  have h_coord : B *ᵥ e = v := by simp [B, e, v, s, vectorOfLastEntry, mulVec_mulVec]
  have h_pair : J *ᵥ e = Bᴴ *ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
    rw [← h_coord, mulVec_mulVec, mulVec_mulVec, gram_besselLatticeBasis π N hN]
  have h_cancel : N * s = t := by
    rw [← hN, ← mul_assoc, ← Units.coe_star, ← Units.val_mul, Units.mul_inv, one_mul]
  constructor
  · calc star e ⬝ᵥ J *ᵥ e
      _ = star v ⬝ᵥ (𝔰.middleGram N).splitGram *ᵥ v := by
        rw [h_pair, ← star_mulVec_dotProduct, h_coord]
      _ = star x ⬝ᵥ x - star s * (N * s) := by
        simp [v, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]
      _ = star x ⬝ᵥ x - (π * star π)⁻¹.val * t * star t := by
        rw [h_cancel]
        simp [s, mul_comm, mul_left_comm]
  · rw [h_pair, ← h_cancel]
    simp [B, v, besselLatticeBasis, splitGram, middleGram, mulVec, dotProduct, Matrix.one_apply]

/-- The vector `vectorOfLastEntry π t x` depends continuously on the pair `(t, x)`. -/
@[fun_prop]
lemma continuous_vectorOfLastEntry [TopologicalSpace A] [MeasureSpace A] [P : Place A] :
    Continuous fun z : A × (𝔰.κ → A) ↦ vectorOfLastEntry π z.1 z.2 := by
  refine continuous_const.matrix_mulVec (continuous_pi ?_)
  rintro (i | (i | i) | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

end TailVector

end New.Floors

end
