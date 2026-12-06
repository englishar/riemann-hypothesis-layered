module

public import Strip.New.Strip.Cover.ClassSmoothP
public import Strip.New.Strip.Cover.Recentre
public import Strip.New.Strip.Cover.SepSmoothClass
public import Strip.New.Strip.Cover.NodeKernel

set_option autoImplicit false

/-! # The phase split for `tube_eq`, and the restated `SmoothSepHypothesis'`

* **`phase_split`** (the chain, generic in the chart point): if the recentred chart obeys
  `S(tz) = S(z) + c̃ − β_Q(𝒴̃, B̃)` and the node point splits as `X(tz) = X + V` with
  `kCols X = C𝒴̃ + p`, `kCols V = C B̃ᴴ + p′` (`p, p′ ⊥ C`), then for every `ρ̂`
  `S(tz) + ω_G(X + V, ρ̂ + V) = (c̃ + ω_G(V, ρ̂)) + S(z) − (−ω_G(X, ρ̂))`: the kernel form
  `Sx(x, ρ̂) + Sy(z) − ω(z, ρ̂)` of `integral_node_eq_smoothKernel` with `Sx = c̃ + ω_G(V, ·)`.
* **`node_eq_smoothKernel_of_split`**: the node integral is the `smoothKernel` with those phases.
* `LiftBase`: the lift's base-size fields (`base_le`), as a hypothesis structure.
* `SmoothSepHypothesis'`: per class and per lift with `LiftBase`, the separated presentation.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Metric ProbabilityTheory
open scoped Matrix.Norms.Frobenius

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

end New.Strip34.Cover
