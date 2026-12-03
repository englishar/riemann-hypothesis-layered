module

import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Strip.Lib.DiscreteSeries.Haar.CayleyChart
public import Strip.Lib.Adelic.QuotientMeasure.Basic
public import Strip.Lib.DiscreteSeries.Bruhat.FloorGroups
public import Strip.Lib.General.Measure.IdempotentKernel
public import Strip.Lib.General.Measure.QuadricDisintegration
import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
public import Strip.Lib.DiscreteSeries.Bessel.Basic

/-! # `Strip.Lib.DiscreteSeries.Bessel.Basic`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.DiscreteSeries.Bessel.Basic`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.Lib.DiscreteSeries.Bessel.Basic` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The embedding of U(X₀) in U(Y₀) and its image H

The form `(𝔰.middleGram N).splitGram` on Y₀ is ϱ hyperbolic planes plus the identity form on
X₀ = A^κ plus a line of norm −N. H is the group `New.Shape.Form.besselH` of isometries that fix the
basis vectors not indexed by κ.

* `New.toBesselH`: the extension of a unitary κ × κ matrix by the identity.
-/

namespace New

variable {A : Type _} [CommRing A] [StarRing A] {𝔰 : Shape} {N : A}

open Matrix Floors FloorGroups

attribute [local simp] New.toBesselH

/-- The last column of a top-floor isometry has norm −N for the middle form. -/
lemma lastColumn_norm_of_mem_floorGroup {σ : (𝔰.middleGram N).G} (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    let v := fun j : 𝔰.κ ↦ σ.val.val (𝔰.indexX₀ j) 𝔰.z
    let a := σ.val.val 𝔰.z 𝔰.z
    star v ⬝ᵥ v - star a * N * a = -N := by
  simpa [apply_eq_one_apply_of_mem_floorGroup hσ, middleGram, splitGram, Matrix.mul_apply,
    dotProduct, Matrix.one_apply, sub_eq_add_neg] using
      congr_fun₂ (mem_unitaryGroupOf_iff.1 σ.prop) 𝔰.z 𝔰.z

end New

end
