module

public import Strip.New.Strip.Cover.FixerChart
public import Strip.New.Strip.Cover.TubeGram
public import Strip.New.Strip.Cover.TubeData
public import Strip.New.Strip.Cover.TubeDet

set_option autoImplicit false

/-! # The fixer transversal via the canonical centre

`τ := canonCentre` (`c_y = u_y⁻¹ y`, `𝒴(c) = 𝒮(c) = 0`) is a measurable section of `𝖴⁰\G₁` with
`y = u_y · τ y`, `u_y ∈ 𝖴⁰ ⊆ besselFixer`. The residual `U(κ)` does not move the dual frame, so the
piece function `y ↦ dualGram (τ y)` is **besselFixer-invariant** (`dualGram_canonCentre_fixer_mul`),
which is what the Loewner pieces need (`W_fix`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder

