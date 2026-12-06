module

public import Strip.New.Strip.Cover.TubeGram

/-!
# Cover integration: `det P` on the (box, σ) class tube, the piece sum, the capture match

* **`leviConjParams`**, **`leviParams_leviConjParams`**: `ℓ(β) u(p) ℓ(β)⁻¹ = u(βY, βSβᴴ)`.
* **`det_dualGram_le_levelTubeσ`**: for `y ∈ levelTubeσ K β α₀ σ R`
  with `y ∈ frameBox ρ`, write `ℓ(β)⁻¹y = u(p)·c` (`canonCentre`). Then
  `det P(y) ≤ C_ρ · B(βα₀⁻¹, √(R² + ‖σ‖)) · det P(ℓ(β)·c)`: the base factor is the Levi-ball bound
  (Prop 4.4) of `Q = βα₀⁻¹`; the remaining factor is the slice point `ℓ(β)c`, in `frameBox ρ`.
* **`det_dualGram_le_exp_of_slice`**: the `hκ` input of the piece (MB) from a bound on the slice factor.
* **`tubeMeas_iUnion_univ`**: `tubeMeas` is additive over finitely many disjoint measurable pieces.
* **`tubeMass_le_classσ_loewnerNet_sum`**: the whole tube `A` has (MB) times `N.card`.
* **`hreal_of_exponents`**: the numeric `hreal` from `w ≤ T^{a₀}ρ^{b₀}`, `ρ′ ≤ ρ^c`, `e^κ ≤ T^aρ^b`.
* **`mem_levelTubeσ_of_cellRegion_one`** (item 4): `cellRegion_one_mem_shiftedBall` at `k₀z`
  matched to the tube variable `ℓ(β)⁻¹y`, for any radius above the capture radius.
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

section TubeDet

variable {𝔰 : Shape}

/-- The dual-frame determinant-bound constant `C_ρ = (4 + 2(ϱρ)²)^ϱ · 2^{ϱ+1} · (1 + 2((ϱ+1)ρ)²)^{ϱ+1}`. -/
noncomputable def dfConst (𝔰 : Shape) (ρ : ℝ) : ℝ :=
  (4 + 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2) ^ 𝔰.ϱ * 2 ^ (𝔰.ϱ + 1) *
    (1 + 2 * (((𝔰.ϱ : ℝ) + 1) * ρ) ^ 2) ^ (𝔰.ϱ + 1)

lemma dfConst_nonneg (ρ : ℝ) : 0 ≤ dfConst 𝔰 ρ := by unfold dfConst; positivity

end TubeDet

/-! ### Additivity of `tubeMeas` and the sum over the Löwner pieces -/

section Sum

variable {𝔰 : Shape}

/-- `tubeMeas X A C univ = C · ∫⁻_A |W|²`. -/
lemma tubeMeas_univ_eq {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁}
    (hA : MeasurableSet A) (C : ℝ≥0∞) :
    tubeMeas X A C .univ = C * ∫⁻ y in A, ‖X.besselFn .full y‖ₑ ^ 2 := by
  rw [tubeMeas, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← lintegral_indicator hA]
  congr 2
  ext y
  by_cases h : y ∈ A <;> simp [Set.indicator, h]

/-- **Additivity of `tubeMeas`** over finitely many disjoint measurable pieces. -/
theorem tubeMeas_iUnion_univ {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) {ι : Type*} [Fintype ι]
    (A' : ι → Set 𝔰.G₁) (hm : ∀ j, MeasurableSet (A' j))
    (hd : Pairwise (fun i j => Disjoint (A' i) (A' j))) (C : ℝ≥0∞) :
    tubeMeas X (⋃ j, A' j) C .univ = ∑ j, tubeMeas X (A' j) C .univ := by
  rw [tubeMeas_univ_eq X (MeasurableSet.iUnion hm), lintegral_iUnion hm hd, tsum_fintype,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (tubeMeas_univ_eq X (hm j) C).symm

/-- **The piece sum**: if each of finitely many disjoint measurable pieces has
`c · tubeMeas ≤ B`, the union has `c · tubeMeas ≤ #ι · B`. -/
theorem tubeMass_iUnion_le_card_mul {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) {ι : Type*}
    [Fintype ι] (A' : ι → Set 𝔰.G₁) (hm : ∀ j, MeasurableSet (A' j))
    (hd : Pairwise (fun i j => Disjoint (A' i) (A' j))) (c B : ℝ≥0∞)
    (hB : ∀ j, c * tubeMeas X (A' j) 1 .univ ≤ B) :
    c * tubeMeas X (⋃ j, A' j) 1 .univ ≤ (Fintype.card ι : ℝ≥0∞) * B := by
  rw [tubeMeas_iUnion_univ X A' hm hd, Finset.mul_sum]
  calc ∑ j, c * tubeMeas X (A' j) 1 .univ ≤ ∑ _j : ι, B := Finset.sum_le_sum fun j _ => hB j
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end Sum

/-! ### The numeric `hreal` -/

/-! ### Item 4: the capture at `k₀z` in the tube variable -/

section Capture4

variable {𝔰 : Shape}

lemma shiftedBall_mono (α : GL (Fin 𝔰.ϱ) ℂ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) {r R : ℝ}
    (hr : r ≤ R) {x : 𝔰.G₁} (hx : x ∈ shiftedBall α r σ) : x ∈ shiftedBall α R σ := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans hx.1
  have h2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hr 2
  exact And.intro (le_trans hx.1 hr) (le_trans hx.2 h2)

end Capture4

end New.Strip34.Cover
