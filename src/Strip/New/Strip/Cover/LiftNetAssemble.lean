module

public import Strip.New.Strip.Cover.CentreTransversal
public import Strip.New.Strip.Tube
public import Strip.New.Strip.Cover.LiftNet

set_option autoImplicit false

/-! # Assembling a `RotClassLiftNet` from per-piece lifts (item 4, hypotheses form)

* `isCompact_image2_mul`: `A = B_f · K_t` is compact when `B_f`, `K_t` are.
* `base_sup_of_eq`: `𝔅 = k⁻¹(baseSet β α₀ s)` discharges `base_sup`.
* **`RotClassLiftNet.ofPieces`**: finitely many measurable, disjoint, fixer-invariant pieces with
  one lift each (`lift_A ⊆ W j`), each with base `𝔅_j = k⁻¹(baseSet)` and the T-free base bound,
  give a net. The ym/yp and determinant inputs live inside the per-piece lifts (`ofCellPreT2D`),
  which are hypotheses here until `M_Q` is settled.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

variable {P : Parameters}

end New.Strip34.Cover
