module

public import Strip.New.Strip.Cover.ClassPieceBase
public import Strip.New.Strip.Cover.SliceCor
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Strip.New.Strip.Prelude

set_option autoImplicit false

/-! # Quantitative inputs on `SliceBase`

* **`gsMatLevi_entry_le_of_slice`**: on a nonempty slice (`z ∈ frameBox ρ'`,
  `besselLength (γ z) ≤ ρ'`), every entry of the rotated Gram–Schmidt base
  `gsMat B.Z · leviFrame U₀` has norm at most `√n ρ'²`. This is the honest form of `hent`:
  the rows have norm `d_a ≤ √n ρ'²` (Cor 2.4) and `diag(d)⁻¹ · (gsMat · leviFrame)` is unitary.
  The constant `ρ²` asked by `hent` is *not* available from the slice alone.
-/

@[expose] public section

noncomputable section

open Matrix

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- **`hent`** (the row form taken by `isBoundedInCell_gs`) on a nonempty slice. -/
theorem hent_of_slice (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {z : D.shape.G₁}
    (hz : z ∈ frameBox (ρ D)) (hlen : besselLength (γ * z) ≤ ρ D) (a : Fin (D.shape.ϱ + 1)) :
    baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2 := by
  rw [baseA, hB]; exact rowGS_frameGram_le_of_slice hz hlen a

end New.Strip34.Cover
