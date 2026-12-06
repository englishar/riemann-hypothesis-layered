module

public import Strip.New.Strip.SepLiftClasses
public import Strip.New.Strip.CitedInputs

set_option autoImplicit false

/-! # The cover: frozen interface

The shared interface of the cover packages. **Frozen**: packages import this file and do not
edit it; a change needs a coordinator decision.

* the per-package output structures `SliceBase`, `ClassWeights`, `ClassLift`,
  `ClassSep`, `KernelPartition`;
* the frozen numeric bound functions `T`, `NclassBound`, `LiftBound`, `SepBound`, `NB`, `Rmax`
  (closed forms in `n, k, ρ, T, b`; the cover packages prove `≤` these, and the ledger proves they fit `pairingBoundSq₃`);
* the target `ClassDataHypothesis` route (`hypothesesAvg_of_classData_star`, `…_three_quarters_…`),
  and the statement of the cover theorem (`CoverTheorem`) over `CitedInputs`.

Deviation from the plan sketch (coordinator decision): `ClassLabel`/`classRegion` are **not** frozen
as geometric bodies here. A class carries its region as data (`ClassWeights.region`), and
`ClassLift`/`ClassSep` are indexed by that region; `ClassLabel` is only a bookkeeping label
(a box index in `ℤ^{m̂}` and `σ ∈ ℤ^{ϱ×ϱ}`). The slice package supplies the regions

Cited inputs: `CitedInputs` of `spike/strip34-cite` (`JacksonTheoremJ`, `RapidDecayCitation`,
`rdN`). The remainder constant is `N = rdN c.A`; the Thompson-net count is not cited separately
(builds the pieces as the Jackson family). -/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ProbabilityTheory Measure

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.AvgC Matrix.Norms.L2Operator

/-! ### Frozen numeric functions -/

section Numbers

variable {P : Parameters} (D : Data P)

/-- `n = ϱ + 1`. -/
abbrev n : ℕ := D.shape.n

/-- `m̂ = n(n−1)/2 = (ϱ+1)ϱ/2`, the number of shear coordinates. -/
abbrev mhat : ℕ := (D.shape.ϱ + 1) * D.shape.ϱ / 2

/-- `ρ = b^{37n}`, the frame box radius. -/
abbrev ρ : ℝ := D.filling.frameBoxRadius

/-- `T(γ) = ρ^{12n} / gramDiscReal (realFrameGram γ)` (the open-cell scale of `pairingBoundSq₃`). -/
def T (γ : D.shape.G₁) : ℝ := ρ D ^ (12 * n D) / gramDiscReal (realFrameGram γ)

/-- `N̂ = 2n(k + n)`. -/
def Nhat : ℝ := 2 * n D * (D.shape.k + n D)

/-- **Class count** `N^♯_Y · N_σ`, sub-pieces included:
`T^{100n} · ρ^{1000 n²} · (1000 n² (N̂+1)⁶)^{4n²}`. Paper: `T^{3(n−1)} ρ^{36n²} (κ-poly)^{O(n²)}` for the
classes, times the `N′ ≤ T^{(2c_Ω+5)(n−1)} ρ^{((2c_Ω′+8)n+3)(n−1)} (κ-poly)` sub-pieces of the dual-frame argument if the lift or the separation
splits a class. Re-frozen on 2026-12-04: every exponent of `T` is linear in `n` (the capacity
of `pairingBoundSq₃` is `T^{10¹⁵ n}`, and `n` is unbounded at `strip34`). -/
def NclassBound (γ : D.shape.G₁) : ℝ :=
  T D γ ^ (100 * n D) * ρ D ^ (1000 * n D ^ 2) *
    (1000 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 6) ^ (4 * n D ^ 2)

/-- **Letter constant** at letter bound `B` ((LB) with the last-row factor
`𝔎_⊥^{2n}` at `R_A ≤ T⁹`): a bound for `LetterData.const ε B` of one class,
`T^{10⁴ n} · ρ^{1000 n²} · (1 + B)^{4 n²} · b^{10⁷ n³}`. Paper: `T`-exponent
`(4c_Ω + 10)n + 8·9·2n + 12c_Ω n ≤ 634 n` even at `c_Ω = 30`; `log_b` total `≤ 8.4·10⁵ n³`. -/
def LiftBound (γ : D.shape.G₁) (B : ℝ) : ℝ :=
  T D γ ^ (10000 * n D) * ρ D ^ (1000 * n D ^ 2) * (1 + B) ^ (4 * n D ^ 2) *
    D.filling.b ^ (10000000 * n D ^ 3)

/-- **Separation constant**: `sepCost` of one class is at most
`SepBound · mass^{1/2}`, `SepBound = T^{100n} ρ^{100n²} (N̂+1)^{8n²}`. Paper: `e²(2e)^{m̂} β̂ ∏a!
(4√2 R̂_*(N̂+1)²)^{2m̂}`, i.e. `ρ^{2n²}`, `T^{≤ n}` through the pivots of `β̂`, and `(κ-poly)^{O(n²)}`. -/
def SepBound (γ : D.shape.G₁) : ℝ :=
  T D γ ^ (100 * n D) * ρ D ^ (100 * n D ^ 2) * (Nhat D + 1) ^ (8 * n D ^ 2)

/-- **Kernel pieces** `N_B + 1` (the Jackson approximation: `N_B = e^{O(ϱ² log n)}`):
`(n+1)^{1000 n²} + 1`. -/
def NB : ℝ := ((n D : ℝ) + 1) ^ (1000 * n D ^ 2) + 1

/-- **Maximal tube radius** for the (P4) gate (`c_A = 9`): `T⁹`. -/
def Rmax (γ : D.shape.G₁) : ℝ := T D γ ^ 9

/-- The letter bound of the kernel pieces: `|B_l| ≤ 3 b⁵` (the single scale constant satisfies `Λ_B ≤ b⁵/2`). -/
def Bkernel : ℝ := 3 * D.filling.b ^ 5

/-- The open-cell factor `|I| / (c_G · (𝗀/2)^{k−1})` at `γ` and the place `v`, with
`c_G = openCellConst` and `𝗀 = gramDiscReal (realFrameGram γ)`: the `k`-linear part of the class
mass, which `pairingBoundSq₃` carries as `d² / (deg · c_G · (𝗀/2)^{k−1})`. -/
def openCellFactor (v : NumberField.InfinitePlace D.E) (γ : D.shape.G₁) : ℝ :=
  Fintype.card (D.filling.besselSystem v).Index /
    (D.shape.openCellConst * (gramDiscReal (realFrameGram γ) / 2) ^ (D.shape.k - 1))

/-- **Tube mass** ((MB), added on 2026-12-04):
a bound for `(μ_c 𝔅)⁻¹ · 𝔳 · ∫_A ‖W‖²` of one class (`ClassLift.tubeMass_le`),
`T^{10⁴ n} · ρ^{10⁵ n²} · |I| / (c_G (𝗀/2)^{k−1})`. The factor `(μ_c 𝔅)⁻¹` gives
`1/(c_G c^{k−1})`, so the lift must take the Haar density parameter `c ≥ 𝗀/2`. -/
def TubeMassBound (v : NumberField.InfinitePlace D.E) (γ : D.shape.G₁) : ℝ :=
  T D γ ^ (10000 * n D) * ρ D ^ (100000 * n D ^ 2) * openCellFactor D v γ

/-- The mass constant `𝔇⋆ = (1 + e^{r/(3000n²)})² |I| / deg` of `flSchurConstants`. -/
def massConst (v : NumberField.InfinitePlace D.E) : ℝ :=
  (1 + Real.exp (D.shape.r / (3000 * D.shape.n ^ 2))) ^ 2 /
    (D.filling.besselSystem v).deg * Fintype.card (D.filling.besselSystem v).Index

/-- **The frozen ledger left-hand side** (proves `≤ pairingBoundSq₃`, `Cover/Ledger.lean`):
`(NB · NclassBound · SepBound · LiftBound(3b⁵)^{1/2} · 𝔇⋆^{1/2} · TubeMassBound^{1/2})²`.
Re-frozen on 2026-12-04: the factor `TubeMassBound` was missing. -/
def ledgerLHS (v : NumberField.InfinitePlace D.E) (γ : D.shape.G₁) : ℝ :=
  (NB D * NclassBound D γ * SepBound D γ * Real.sqrt (LiftBound D γ (Bkernel D)) *
    Real.sqrt (massConst D v) * Real.sqrt (TubeMassBound D v γ)) ^ 2

end Numbers

/-! ### Package outputs -/

/-- Bookkeeping label of a class: a box index in `ℤ^{m̂}` and the cell index `σ ∈ ℤ^{ϱ×ϱ}`. -/
abbrev ClassLabel {P : Parameters} (D : Data P) : Type :=
  (Fin (mhat D) → ℤ) × (Fin D.shape.ϱ → Fin D.shape.ϱ → ℤ)

/-- **Slice output**: the base point of the slice, `γ = s₀ · gramSection Z · k₀` (Iwasawa/Bruhat form), with the determinant bound `|det Z|⁻² ≤ T(γ)`. -/
structure SliceBase {P : Parameters} (D : Data P) (γ : D.shape.G₁) where
  Z : D.shape.FrameMatrix
  hZ : Z ∈ D.shape.openCell
  s₀ : D.shape.G₁
  k₀ : D.shape.G₁
  hs₀ : s₀ ∈ besselS
  hk₀ : k₀ ∈ besselFixer
  eq : γ = s₀ * gramSection Z * k₀
  detZ : ‖Z.det‖⁻¹ ^ 2 ≤ T D γ
  /-- `1 ≤ T(γ)`, i.e. `𝗀 ≤ ρ^{12n}` (added because the ledger compares powers of `T`). From
  `𝗀 = gramDiscReal Z ≤ |det Z|²` and the entry bound of `Z` on the slice. -/
  one_le_T : 1 ≤ T D γ

/-- **Class-weights output**: the class weights on the slice (cut-free), each with its region; the
fields `K … abs_χ` are those of `SepLiftClasses`. -/
structure ClassWeights {P : Parameters} (D : Data P) (γ : D.shape.G₁) (ρ Λ : ℝ) where
  K : Type
  [fintypeK : Fintype K]
  χ : K → D.shape.G₁ → ℂ
  measurable_χ (k : K) : Measurable (χ k)
  bounded_χ (k : K) : ∃ C, ∀ z, ‖χ k z‖ ≤ C
  sum_χ (z : D.shape.G₁) : z ∈ frameBox ρ → besselLength (γ * z) ≤ ρ → ∑ k, χ k z = 1
  Λ_nonneg : 0 ≤ Λ
  abs_χ (z : D.shape.G₁) : ∑ k, ‖χ k z‖ ≤ Λ
  label : K → ClassLabel D
  region : K → Set D.shape.G₁
  supp (k : K) (z : D.shape.G₁) : χ k z ≠ 0 → z ∈ region k
  card_le : (Fintype.card K : ℝ) ≤ NclassBound D γ

attribute [instance] ClassWeights.fintypeK

/-- `C · 1_A |W|² dy`: the class measure on a tube `A` with constant `C`. -/
def tubeMeas {𝔰 : Shape} {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (A : Set 𝔰.G₁) (C : ℝ≥0∞) :
    Measure 𝔰.G₁ :=
  C • volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2

/-- **Kernel-partition output**: the kernel partition (independent of `γ`), admissible for `flSchurConstants`
at every radius in `[1, Rm]`, with at most `NB` pieces and letter constants `≤ 3b⁵`. -/
structure KernelPartition {P : Parameters} (D : Data P) (v : NumberField.InfinitePlace D.E)
    (Λhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E →
      C(D.shape.G₁, ℝ) → D.shape.EntryIndex → ℝ)
    (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ) (Rm : ℝ) where
  ι : Type
  [fintypeι : Fintype ι]
  cut : ι → C(D.shape.G₁, ℝ)
  nonneg (i : ι) (g : D.shape.G₁) : 0 ≤ cut i g
  sum_one (g : D.shape.G₁) : ∑ i, cut i g = 1
  fixes (i : ι) : besselS.FixesLeft (cut i)
  piece (i : ι) (R : ℝ) : 1 ≤ R → R ≤ Rm → (flSchurConstants Λhat N).piece P D v (cut i) R
  card_le : (Fintype.card ι : ℝ) ≤ NB D
  B_le (i : ι) (R : ℝ) (l : D.shape.EntryIndex) :
    |(flSchurConstants Λhat N).B P D v (cut i) R l| ≤ Bkernel D

attribute [instance] KernelPartition.fintypeι

/-! ### The target and the top-level route -/

/-- `Λ⋆ = (4e)^{m̂}` (`FlatBump.lamAbs_le`). -/
def Λstar : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ :=
  fun _ D _ _ ↦ (4 * Real.exp 1) ^ mhat D

/-- The `m̂ ≤ k²` side condition of `lamBoundHypothesis_fourExp` (proves it). -/
def MhatLeKSq : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 → mhat D ≤ D.shape.k ^ 2

end New.Strip34.Cover
