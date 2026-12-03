module

import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import Strip.Lib.Adelic.Adeles.LocalFactors
public import Strip.New.Spanning.Unfolding.Setup
public import Strip.Lib.DiscreteSeries.Bruhat.FloorMeasures
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Twist.Lib.Shimura.HeckeTower.HeckeData
import Twist.Lib.Adelic.Adeles.Basic
import Twist.Lib.Adelic.Adeles.IdeleModulus
public import Strip.New.Spanning.Unfolding.BesselLevelStructure

/-! # `Strip.New.Spanning.Unfolding.BesselLevelStructure`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Unfolding.BesselLevelStructure`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Unfolding.BesselLevelStructure` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Unimodularity of the lattice form and Eichler maps in 𝖴

Matrix computations for the form `T.splitGram` of `ϱ` hyperbolic planes and a middle space with Gram
matrix `T`, over a commutative ring with involution.

The basis is `e₁, …, e_ϱ`, a basis of the middle space ending in `z`, and `e*₁, …, e*_ϱ`. The frame
is `f = (e₁, …, e_ϱ, z)`, and `h(x, y)` is `xᴴ J y`.
-/

namespace New

open scoped Classical in
/-- The weight of a head `p 0, …, p (i - 1)` at the finite places: the product over `l < i` of the
`K`-th power of `√(genIndex D)`, where `D = p 0 * ⋯ * p l` and `genIndex D` is the inverse of the
factor by which multiplication by `D` scales Haar measure. It is `0` unless all these partial
products lie in the ring of integers `SemilocalField.O`. -/
noncomputable def finHeadWeight {A : Type*} [SemilocalField A] (K i : ℕ) (p : ℕ → Aˣ) : ℝ :=
  ∏ l ∈ Finset.range i,
    let D : A := ∏ a ∈ Finset.range (l + 1), (p a).val
    if D ∈ SemilocalField.O then √(genIndex D) ^ K else 0

end New

end
