module

public import Strip.New.Strip.Cover.LiftCell

set_option autoImplicit false

/-! # The cover: the orbit `L²` bound of a tube (`orbit_l2`)

For a tube `A` whose fixer-orbit
sections all have volume `≥ μ₀ / C` (`RotClassLift.orbit_vol`), and a weight `F` whose orbit
integrals `∫ F(s⁻¹ y) ds` (over `fixerHaar`) are `≤ Φ`,

  `μ₀ · ∫_A F |W|² ≤ C · Φ · ∫_A |W|²`.

No disintegration of `G₁` Haar is needed: multiply by `μ₀ ≤ C·fixerHaar{s | s y ∈ A}`, swap
(Tonelli), substitute `y ↦ s⁻¹ y` (left invariance of Haar on `G₁`), use `|W(s⁻¹y)| = |W(y)|` on
the fixer (`enorm_besselFn_fixer_mul`, through `lintegral_fixerHaar`), and swap back. For
`F = |φ(u_·)|²` the orbit integral is `‖φ‖²_{L²(𝖴⁰)}`, which gives the `L²`-ratio majorant.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Measure

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.AvgC Matrix.Norms.L2Operator

section OrbitL2

variable {𝔰 : Shape}

/-- Monotonicity of the `fixerHaar` integral when the inequality holds on the fixer only. -/
theorem lintegral_fixerHaar_mono_fixer {g₁ g₂ : 𝔰.G₁ → ℝ≥0∞} (h₁ : Measurable g₁)
    (h₂ : Measurable g₂) (hle : ∀ s ∈ besselFixer, g₁ s ≤ g₂ s) :
    ∫⁻ s, g₁ s ∂fixerHaar 𝔰 ≤ ∫⁻ s, g₂ s ∂fixerHaar 𝔰 := by
  rw [lintegral_fixerHaar h₁, lintegral_fixerHaar h₂]
  exact lintegral_mono fun h ↦ lintegral_mono fun u ↦
    hle _ (mul_embedH_mem_besselFixer u.2 h)

/-- `tubeMeas A 1 univ = ∫ 1_A |W|²`. -/
theorem tubeMeas_one_univ {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (A : Set 𝔰.G₁) :
    tubeMeas X A 1 .univ = ∫⁻ y, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 := by
  simp [tubeMeas, withDensity_apply]

/-- The weighted tube integral `∫_A F |W|²` (Haar measure on `G₁`). -/
def orbitIntegral {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) (A : Set 𝔰.G₁) (F : 𝔰.G₁ → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ y in A, F y * ‖X.besselFn .full y‖ₑ ^ 2

/-- **The orbit `L²` bound, multiplied form.** -/
theorem mul_setLIntegral_le_orbit {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁}
    (hA : MeasurableSet A) {F : 𝔰.G₁ → ℝ≥0∞} (hF : Measurable F) {μ₀ C Φ : ℝ≥0∞}
    (hvol : ∀ y ∈ A, μ₀ ≤ C * fixerHaar 𝔰 {s | s * y ∈ A})
    (hΦ : ∀ y, ∫⁻ s, F (s⁻¹ * y) ∂fixerHaar 𝔰 ≤ Φ) :
    μ₀ * ∫⁻ y in A, F y * ‖X.besselFn .full y‖ₑ ^ 2 ≤ C * Φ * tubeMeas X A 1 .univ := by
  set W : 𝔰.G₁ → ℝ≥0∞ := fun y ↦ ‖X.besselFn .full y‖ₑ ^ 2 with hW
  have hWm : Measurable W := (X.besselFn .full).continuous.measurable.enorm.pow_const 2
  have hIm : Measurable (A.indicator (1 : 𝔰.G₁ → ℝ≥0∞)) := measurable_one.indicator hA
  set G : 𝔰.G₁ → ℝ≥0∞ := A.indicator fun y ↦ F y * W y with hG
  have hGm : Measurable G := (hF.mul hWm).indicator hA
  have hm2 : Measurable fun p : 𝔰.G₁ × 𝔰.G₁ ↦ A.indicator 1 (p.1 * p.2) * G p.2 :=
    (hIm.comp measurable_mul).mul (hGm.comp measurable_snd)
  have hm3 : Measurable fun p : 𝔰.G₁ × 𝔰.G₁ ↦ A.indicator 1 p.2 * W p.2 * F (p.1⁻¹ * p.2) :=
    ((hIm.comp measurable_snd).mul (hWm.comp measurable_snd)).mul
      (hF.comp (measurable_fst.inv.mul measurable_snd))
  rw [← lintegral_indicator hA, ← lintegral_const_mul _ hGm]
  calc ∫⁻ y, μ₀ * G y
      ≤ ∫⁻ y, C * ∫⁻ s, A.indicator 1 (s * y) * G y ∂fixerHaar 𝔰 := lintegral_mono fun y ↦ by
        by_cases hy : y ∈ A
        · have hpre : MeasurableSet {s : 𝔰.G₁ | s * y ∈ A} := measurable_mul_const y hA
          rw [lintegral_mul_const (G y) (f := fun s ↦ A.indicator 1 (s * y))
            (hIm.comp (measurable_mul_const y)), ← mul_assoc]
          refine mul_le_mul' ?_ le_rfl
          refine (hvol y hy).trans (mul_le_mul' le_rfl (le_of_eq ?_))
          rw [← lintegral_indicator_one hpre]
          rfl
        · simp [G, hy]
    _ = C * ∫⁻ s, (∫⁻ y, A.indicator 1 (s * y) * G y) ∂fixerHaar 𝔰 := by
        rw [lintegral_lintegral_swap (μ := fixerHaar 𝔰) (ν := (volume : Measure 𝔰.G₁))
          (f := fun s y ↦ A.indicator 1 (s * y) * G y) hm2.aemeasurable]
        exact lintegral_const_mul _ hm2.lintegral_prod_left'
    _ = C * ∫⁻ s, (∫⁻ y, A.indicator 1 y * G (s⁻¹ * y)) ∂fixerHaar 𝔰 := by
        congr 1
        refine lintegral_congr fun s ↦ ?_
        rw [← lintegral_mul_left_eq_self (μ := (volume : Measure 𝔰.G₁))
          (fun y ↦ A.indicator 1 (s * y) * G y) s⁻¹]
        simp
    _ ≤ C * ∫⁻ s, (∫⁻ y, A.indicator 1 y * W y * F (s⁻¹ * y)) ∂fixerHaar 𝔰 := by
        refine mul_le_mul' le_rfl (lintegral_fixerHaar_mono_fixer ?_ ?_
          fun s hs ↦ lintegral_mono fun y ↦ ?_)
        · exact ((hIm.comp measurable_snd).mul
            (hGm.comp (measurable_fst.inv.mul measurable_snd))).lintegral_prod_right'
        · exact hm3.lintegral_prod_right'
        · have hWs : W (s⁻¹ * y) = W y := by
            simp only [W, enorm_besselFn_fixer_mul X (inv_mem hs) y]
          by_cases hy : y ∈ A
          · simp only [Set.indicator_of_mem hy, Pi.one_apply, one_mul]
            by_cases hy' : s⁻¹ * y ∈ A
            · simp [G, Set.indicator_of_mem hy', hWs, mul_comm]
            · simp [G, Set.indicator_of_notMem hy']
          · simp [Set.indicator_of_notMem hy]
    _ = C * ∫⁻ y, A.indicator 1 y * W y * ∫⁻ s, F (s⁻¹ * y) ∂fixerHaar 𝔰 := by
        rw [lintegral_lintegral_swap hm3.aemeasurable]
        congr 1
        refine lintegral_congr fun y ↦ ?_
        exact lintegral_const_mul _ (hF.comp (measurable_inv.mul_const y))
    _ ≤ C * ∫⁻ y, A.indicator 1 y * W y * Φ := mul_le_mul' le_rfl
        (lintegral_mono fun y ↦ mul_le_mul' le_rfl (hΦ y))
    _ = C * Φ * tubeMeas X A 1 .univ := by
        rw [tubeMeas_one_univ, lintegral_mul_const Φ
          (f := fun y ↦ A.indicator 1 y * W y) (hIm.mul hWm), mul_assoc, mul_comm Φ]

/-- **The orbit `L²` bound** (`orbit_l2`, abstract weight):
`∫_A F |W|² ≤ μ₀⁻¹ · C · Φ · tubeMeas A 1 univ`. -/
theorem setLIntegral_le_orbit {b : ℝ} {f : ℕ} (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁}
    (hA : MeasurableSet A) {F : 𝔰.G₁ → ℝ≥0∞} (hF : Measurable F) {μ₀ C Φ : ℝ≥0∞}
    (hμ₀ : μ₀ ≠ 0) (hμ₀' : μ₀ ≠ ⊤)
    (hvol : ∀ y ∈ A, μ₀ ≤ C * fixerHaar 𝔰 {s | s * y ∈ A})
    (hΦ : ∀ y, ∫⁻ s, F (s⁻¹ * y) ∂fixerHaar 𝔰 ≤ Φ) :
    ∫⁻ y in A, F y * ‖X.besselFn .full y‖ₑ ^ 2 ≤ μ₀⁻¹ * (C * Φ) * tubeMeas X A 1 .univ := by
  calc _ = μ₀⁻¹ * (μ₀ * ∫⁻ y in A, F y * ‖X.besselFn .full y‖ₑ ^ 2) :=
        (ENNReal.inv_mul_cancel_left hμ₀ hμ₀').symm
    _ ≤ μ₀⁻¹ * (C * Φ * tubeMeas X A 1 .univ) :=
        mul_le_mul' le_rfl (mul_setLIntegral_le_orbit X hA hF hvol hΦ)
    _ = _ := by rw [mul_assoc, mul_assoc, mul_assoc]

end OrbitL2

/-- **The part of a class lift that the separation side uses**: the
base `(c, 𝔅)`, the shift `t`, the compact tube `A` and its fixer-orbit volume. Both a
`RotClassLift` (`RotClassLift.toSepLift`) and the split lift of `FinalLift` supply one. -/
structure SepLift {P : Parameters} (D : Data P) (v : NumberField.InfinitePlace D.E)
    (γ : D.shape.G₁) (Ω : Set D.shape.G₁) where
  c : ℝ
  c_pos : 0 < c
  𝔅 : Set D.shape.FixerFactors
  measurableSet_𝔅 : MeasurableSet 𝔅
  𝔅_ne_zero : D.shape.fixerMeasure c 𝔅 ≠ 0
  𝔅_ne_top : D.shape.fixerMeasure c 𝔅 ≠ ⊤
  t : D.shape.FixerFactors → D.shape.G₁
  t_meas : Measurable t
  t_mem (x : D.shape.FixerFactors) : t x ∈ besselFixer
  A : Set D.shape.G₁
  isCompact_A : IsCompact A
  orbit_vol : ∀ y ∈ A, D.shape.fixerMeasure c 𝔅 ≤
    fixerConst D.shape c * fixerHaar D.shape {s | s * y ∈ A}

namespace SepLift

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

/-- **`orbit_l2` for a rotated class lift**: for a weight `F` with orbit integrals `≤ Φ`,
`∫_A F |W|² ≤ (μ_c 𝔅)⁻¹ · C_c · Φ · tubeMeas A 1 univ`. With `F = |φ(u_·)|²`, `Φ = ‖φ‖²_{L²(𝖴⁰)}`
this is the `L²`-ratio majorant (`C_c` is the `fixerMeasure`/`fixerHaar` constant). -/
theorem orbit_l2 (L : SepLift D v γ Ω) {F : D.shape.G₁ → ℝ≥0∞} (hF : Measurable F)
    {Φ : ℝ≥0∞} (hΦ : ∀ y, ∫⁻ s, F (s⁻¹ * y) ∂fixerHaar D.shape ≤ Φ)
    (hμ : D.shape.fixerMeasure L.c L.𝔅 ≠ 0) (hμ' : D.shape.fixerMeasure L.c L.𝔅 ≠ ⊤) :
    orbitIntegral (D.filling.besselSystem v) L.A F ≤
      (D.shape.fixerMeasure L.c L.𝔅)⁻¹ * (fixerConst D.shape L.c * Φ) *
        tubeMeas (D.filling.besselSystem v) L.A 1 .univ :=
  setLIntegral_le_orbit _ L.isCompact_A.measurableSet hF hμ hμ' L.orbit_vol hΦ

end SepLift

end New.Strip34.Cover
