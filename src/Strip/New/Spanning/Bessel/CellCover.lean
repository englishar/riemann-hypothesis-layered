module

public import Strip.New.Spanning.Bessel.OpenCellPairing
public import Strip.New.Spanning.Bessel.OpenCellBound
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Theorem C: the open-cell pairing from a cover by cut pieces

At each place the kernel `W (γ z) ⊗ W (z)^*` is
split by a finite partition of unity `ψ_i` (in the variable `γ z`) into cut pieces, and on each
piece an open-cell bound holds with its own compact set `A_i`, shifts `t_i` and bounding measure
`ν_i` (`New.BesselSystem.IsCutCellBound`). Cell form: each
piece is further split by a finite fixer-invariant partition of the weight side into orbit types
`τ`, and the bound holds per cell `(i, τ)` with capture only on `τ`; in Theorem C the type enters as
`φ · 1_τ`. A `New.BesselSystem.CellCover` with constant `C` is such a cover with
`(∑_{cells} ν(univ)^(1/2))² ≤ C`. Also `New.RealPlace.HasLeviSlice`, the open (FOL) statement.

* `New.BesselSystem.enorm_integral_piKernel_cut_le_of_cellCover` (Theorem C): with a cover at every
  place, `‖∫ φ · W♭(γ z) ⊗ W♭(z)^*‖ ≤ (∏_v C_v)^(1/2) + ∫ ‖φ‖ ‖K_full − K_cut‖`.
* `New.BesselSystem.enorm_integral_pairKernel_cut_le_of_cellCover`: the same for the pairing kernel
  `W♭(y) ⊗ W♭(γ⁻¹ y)^*`, with covers at `γ⁻¹`.

The proof is the one of `New.BesselSystem.hasCompactSupport_and_enorm_integral_piKernel_le`, run
once for each multi-index of pieces: the products `∏_v ψ_{v,i_v}(γ_v z_v)` sum to `1`, the error
terms add up to the error term once, and the sum of the products of the local roots is the product
of the sums.
-/

@[expose] public section

open Finset Fintype New.RealPlace MeasureTheory ENNReal Measure ComplexConjugate

namespace New.BesselSystem

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- **The open-cell bound for one cut piece**: as
`New.BesselSystem.IsOpenCellBound`, with `ψ(γ t z)` in front of the kernel
`W (γ t z) ⊗ conj (W (t z))`, capture only where `ψ(γ t z) ≠ 0`, and no bound on the mass of `ν`
(the mass enters through `New.BesselSystem.CellCover.mass_le`), and capture only on the orbit type
`τ` (the cell form). This is the conclusion of Theorem B of
for one cell (kernel piece, orbit type). -/
structure IsCutCellBound (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ)) (γ : 𝔰.G₁) (ρ : ℝ)
    (τ : Set 𝔰.G₁) (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁) (m : Measure 𝔰.FixerFactors)
    (t : 𝔰.FixerFactors → 𝔰.G₁) : Prop where
  /-- The domain `A` is compact. -/
  isCompact : IsCompact A
  /-- The shift is a measurable map. -/
  measurable : Measurable t
  /-- Every shift lies in the fixer of the frame. -/
  mem_besselFixer (x : 𝔰.FixerFactors) : t x ∈ besselFixer
  /-- The shifts are averaged by a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure m
  /-- The bounding measure is finite. -/
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The mean `L²` bound for the cut kernels `ψ(γ t z) W (γ t z) ⊗ conj (W (t z))` on `A`. -/
  isL2Contraction : IsL2Contraction m (volume.restrict A) ν
    fun (i : X.Index × X.Index) (x : 𝔰.FixerFactors) (z : 𝔰.G₁) ↦
      (ψ (γ * t x * z) : ℂ) *
        (X.besselFn .full (γ * t x * z) i.1 * conj (X.besselFn .full (t x * z) i.2))
  /-- For almost every shift, `A` contains every `z` of orbit type `τ` in `frameBox ρ` with
  `besselLength (γ t z) ≤ ρ` and `ψ (γ t z) ≠ 0`. -/
  ae_mem : ∀ᵐ x ∂m, ∀ z ∈ frameBox ρ, besselLength (γ * t x * z) ≤ ρ → ψ (γ * t x * z) ≠ 0 →
    z ∈ τ → z ∈ A

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → BesselSystem 𝔰 b f)

end New.BesselSystem

