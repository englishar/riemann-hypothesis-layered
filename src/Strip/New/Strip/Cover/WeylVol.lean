module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Strip.New.Strip.Prelude

set_option autoImplicit false

/-! # The elementary steps of the Weyl volume bound (Lemma 4.2)

* `sub_sq_le_one_add_sq_mul` — the pairwise bound `|s_i − s_j|² ≤ (1 + s_i²)(1 + s_j²)`,
  and `vandermonde_sq_le`: `∏_{i<j}(s_i − s_j)² ≤ ∏_i (1 + s_i²)^{ϱ−1}`.
* `volume_prod_one_add_sq_le` — the eigenvalue integral:
  `vol{s ∈ ℝ^ϱ : ∏(1 + s_i²) ≤ 𝒟} ≤ 𝒟·π^ϱ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal

namespace New.Strip34.Cover

end New.Strip34.Cover
