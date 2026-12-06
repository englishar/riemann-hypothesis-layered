module

public import Strip.New.Strip.Cover.TubeClosed
public import Strip.New.Strip.Cover.TubeCapture
public import Strip.New.Strip.Cover.CanonicalZ0

set_option autoImplicit false

/-! # (MB) hAsub at the chart base

`tubeCap t (twistBase (kTw B) (chartBase Q_k R_w R_S)) Ω ⊆ kTw⁻¹·levelTubeσ(R_w + R)` whenever
`kTw·Ω` lies in the level tube of radius `R` (`hAsub_chart`). The capture `cellRegionSP_capture`
is in the `k₀` frame; at the canonical base `kTw B = B.k₀` (the frames coincide), giving
`hAsub_cellRegion` with `R = R_cap`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

end New.Strip34.Cover
