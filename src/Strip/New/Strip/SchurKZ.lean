module

import Mathlib.Topology.Sheaves.Presheaf
public import Strip.New.Spanning.Bessel.HypothesisH
public import Strip.New.Strip.KZCharacter
public import Strip.New.Strip.SchurCore
public import Strip.New.Strip.SchurTheoremS

set_option autoImplicit false

/-!
# (P3) from Jackson approximation and KZ-B

`CutApprox ψ Λs ϑ` (P3, Definition 6.1 at the empty word) asks that `ψ W` be within `ϑ` of
`∑_{l ∈ Λs} IsoSpan(l)`. On paper it is the conjunction of

* a **Jackson approximation**: an
  entry polynomial `p`, left invariant under `besselS`, of degree `< t`, with `‖ψ W - p W‖ ≤ ϑ`
  (`New.JacksonCutApprox`); and
* **KZ-B**: `p W ∈ ⊕_{l' ∈ Λ_t(l₀)} IsoSpan(l')` for every such `p`
  (`New.KZBStatement`), with `Λ_t(l₀) = {l₀ + 2ν : ‖ν‖₁ < t, same strict order as l₀}`
  (`New.shiftFinset`).

`New.cutApprox_of_jackson_of_kzB` is that step: Jackson + KZ-B ⇒ `CutApprox ψ Λ_t(l₀) ϑ`. The
`L²` membership of `p W` is Theorem H (`Filling.IsDiscreteSeriesBessel.hypothesisH`): `p W` is a
bounded integrable Bessel function, hence in `L²(ν)`.

Also: every member of `Λ_t(l₀)` has the order of `l₀` (`New.shiftFinset_order`), as the piece
predicate of `κ⋆` asks.
-/

@[expose] public section

noncomputable section

namespace New

open MeasureTheory Filter Topology Matrix DiscreteSeries
open scoped InnerProductSpace ENNReal

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-! ### The shift set `Λ_t(l₀)` -/

/-- `Λ_t(l₀) = {l₀ + 2ν : ‖ν‖₁ < t, l₀ + 2ν has the strict order of l₀}`. -/
def shiftFinset (l₀ : HCParam ε) (t : ℕ) : Finset (HCParam ε) :=
  ((Fintype.piFinset fun _ : 𝔰.BesselIndex ↦ Finset.Icc (-(t : ℤ)) t).filter fun ν ↦
      ∑ a, |ν a| < (t : ℤ) ∧ ∀ i j, l₀ i < l₀ j ↔ (l₀ + 2 • ν) i < (l₀ + 2 • ν) j).image
    fun ν ↦ l₀ + 2 • ν

lemma mem_shiftFinset {l₀ l : HCParam ε} {t : ℕ} :
    l ∈ shiftFinset l₀ t ↔ ∃ ν : HCParam ε, l = l₀ + 2 • ν ∧ ∑ a, |ν a| < (t : ℤ) ∧
      ∀ i j, l₀ i < l₀ j ↔ l i < l j := by
  constructor
  · intro h
    unfold shiftFinset at h
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 h
    exact ⟨ν, rfl, (Finset.mem_filter.1 hν).2⟩
  · rintro ⟨ν, rfl, hsum, hord⟩
    unfold shiftFinset
    refine Finset.mem_image.2 ⟨ν, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a ↦ ?_,
      hsum, hord⟩, rfl⟩
    have ha : |ν a| ≤ ∑ b, |ν b| :=
      Finset.single_le_sum (f := fun b ↦ |ν b|) (fun b _ ↦ abs_nonneg _) (Finset.mem_univ a)
    have : |ν a| ≤ (t : ℤ) := by omega
    exact Finset.mem_Icc.2 (abs_le.1 this)

/-- All members of `Λ_t(l₀)` have one strict order, as the piece predicate of `κ⋆` asks. -/
lemma shiftFinset_order {l₀ : HCParam ε} {t : ℕ} :
    ∀ l ∈ shiftFinset l₀ t, ∀ l' ∈ shiftFinset l₀ t, ∀ i j, l i < l j ↔ l' i < l' j := by
  intro l hl l' hl' i j
  obtain ⟨-, -, -, h⟩ := mem_shiftFinset.1 hl
  obtain ⟨-, -, -, h'⟩ := mem_shiftFinset.1 hl'
  rw [← h, ← h']

variable [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-! ### The two inputs -/

/-- **KZ-B**, for Bessel systems of discrete series type: if `l₀`
has gap `500 N³ + 20 N⁵ + 4 N² + 2 + t` (`N = r`, the size of the matrices) and `p` is an entry
polynomial of degree `< t`, left invariant under `besselS`, then `p W ∈ ∑_{l' ∈ Λ_t(l₀)} IsoSpan(l')`. -/
def KZBStatement (𝔰 : Shape) (ε : 𝔰.BesselIndex → ℤˣ) [DiscreteSeries.UnitarySignFrame 𝔰 ε] :
    Prop :=
  ∀ {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (l₀ : HCParam ε) (kw : ℕ → ℕ) (t : ℕ),
    Filling.IsDiscreteSeriesBessel X l₀ kw →
    l₀.HasLargeGap (20 * Fintype.card 𝔰.BesselIndex ^ 5 + 4 * Fintype.card 𝔰.BesselIndex ^ 2 +
      2 + t) →
    ∀ p : EntryPoly 𝔰, p.IsLeftInvariant → p.degree < t →
      IsIsoApprox X.rep (shiftFinset l₀ t) fun y ↦ p.eval y • X.besselFn .full y

/-- **Jackson approximation of a cut**: for every
`δ > 0` an entry polynomial `p`, left invariant under `besselS`, of degree `< t`, with
`∫ ‖ψ W - p W‖² dν ≤ (ϑ + δ)² |I|`. -/
def JacksonCutApprox {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ)) (t : ℕ)
    (ϑ : ℝ) : Prop :=
  ∀ δ > 0, ∃ p : EntryPoly 𝔰, p.IsLeftInvariant ∧ p.degree < t ∧
    ∫⁻ y, ‖X.pieceFn ψ y - p.eval y • X.besselFn .full y‖ₑ ^ 2 ∂besselQuotMeasure ≤
      ENNReal.ofReal ((ϑ + δ) ^ 2) * Fintype.card X.Index

/-! ### `L²` of `p W` (Theorem H) -/

lemma memLp_two_of_bounded_integrable {I : Type} [Fintype I] [DecidableEq I] {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : AEStronglyMeasurable F besselQuotMeasure) {C : ℝ} (hC : ∀ y, ‖F y‖ ≤ C)
    (hint : Integrable F besselQuotMeasure) : MemLp F 2 besselQuotMeasure := by
  refine memLp_two_of_lintegral hF ?_
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC (Classical.arbitrary _))
  have hle : ∀ y, ‖F y‖ₑ ^ 2 ≤ ENNReal.ofReal C * ‖F y‖ₑ := fun y ↦ by
    rw [sq]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC y)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint.2.ne

/-- `p W ∈ L²(ν)` for an entry polynomial `p` of degree at most the gap excess (Theorem H). -/
lemma Filling.IsDiscreteSeriesBessel.memLp_eval_smul {b : ℝ} {f : ℕ} {X : BesselSystem 𝔰 b f}
    {l₀ : HCParam ε} {kw : ℕ → ℕ} (hX : Filling.IsDiscreteSeriesBessel X l₀ kw) {A : ℕ}
    (h_gap : l₀.HasLargeGap A) {p : EntryPoly 𝔰} (hp : p.IsLeftInvariant) (hdeg : p.degree ≤ A) :
    MemLp (fun y ↦ p.eval y • X.besselFn .full y) 2 besselQuotMeasure := by
  obtain ⟨hB, hI⟩ := hX.hypothesisH h_gap hp hdeg
  obtain ⟨C, hC⟩ := hB.bounded
  exact memLp_two_of_bounded_integrable hB.stronglyMeasurable.aestronglyMeasurable hC hI

/-! ### (P3) -/

/-- **(P3) from Jackson + KZ-B**: for a Bessel system of discrete series
type `l₀` with gap `500 N³ + 20 N⁵ + 4 N² + 2 + t`, a Jackson approximation of degree `< t` gives
`CutApprox ψ Λ_t(l₀) ϑ`. -/
theorem cutApprox_of_jackson_of_kzB (hKZ : KZBStatement 𝔰 ε) {b : ℝ} {f : ℕ}
    {X : BesselSystem 𝔰 b f} {l₀ : HCParam ε} {kw : ℕ → ℕ} (hX : Filling.IsDiscreteSeriesBessel X l₀ kw)
    {t : ℕ} (h_gap : l₀.HasLargeGap (20 * Fintype.card 𝔰.BesselIndex ^ 5 +
      4 * Fintype.card 𝔰.BesselIndex ^ 2 + 2 + t))
    {ψ : C(𝔰.G₁, ℝ)} {ϑ : ℝ} (hJ : JacksonCutApprox X ψ t ϑ) :
    CutApprox X ψ (shiftFinset l₀ t) ϑ := by
  intro δ hδ
  obtain ⟨p, hp, hdeg, hle⟩ := hJ δ hδ
  exact ⟨_, hKZ X l₀ kw t hX h_gap p hp hdeg,
    hX.memLp_eval_smul h_gap hp (by omega), hle⟩

end New
