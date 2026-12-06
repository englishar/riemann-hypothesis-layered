module

public import Strip.New.Strip.Cover.SepCore
public import Strip.New.Strip.Cover.OrbitL2
public import Strip.New.Strip.Cover.FibreVol
public import Strip.New.Strip.Cover.SliceAdapt

set_option autoImplicit false

/-! # The cover: the `φ₂` side of the flat-top separation

, Theorem 4.3̂ (3), "on an orbit `y = u·h·g`, `∫_{Fix}|φ₂(r⁻¹u_{fg})|² df = ‖φ₂‖₂²`".

* `lintegral_fixerHaar_canon`: for any measurable `φ` of the canonical coordinates
  `(𝒴(y), 𝒮(y))`, the fixer-orbit integral `∫ φ(𝒴(s⁻¹y), 𝒮(s⁻¹y)) ds` (over `fixerHaar`) equals
  the Lebesgue integral `∫ φ(Y, −sk S) dq` over the unipotent parameters, **for every `y`**.
  Proof: `fixerHaar` is inversion invariant (`lintegral_fixerHaar_eq_inv`), so the integral is
  `∫_h ∫_q φ(canon(u(q)·h y))`; by `canonY_unip_mul`/`canonS_unip_mul` the canonical
  parameters of `u(q)·w` are `fibreShear (𝒴 w) (𝒮 w) q`, which has unit Jacobian
  (`lintegral_fibreShear`); the `h`-integral is over a probability space.
* `RotClassLift.orbit_l2_canon`: `orbit_l2` with `F = φ ∘ canon`:
  `∫_A φ(canon y)|W|² ≤ (μ_c𝔅)⁻¹ · C_c · ‖φ‖_{L¹(dq)} · tubeMeas A 1 univ`.
* `RotClassLift.q_l2_of_canon`: the `q_l2` field of `SepPresentation` against the class measure
  `tubeMeas A 1` for every `q` with `|q y|² ≤ φ(canon y)` on `A`, with
  `Q² = (μ_c𝔅)⁻¹ C_c ∫φ`.  With `φ = |φ₂^{s,σ}(r⁻¹ · u(−·))|²` this is the `L²`-ratio majorant
  `‖φ₂^{s,σ}‖₂²` of Theorem 4.3̂ (3), independent of `r` and of the orbit.
* `SepPresentation.ofCanon`: a `SepPresentation` from `p, q` and a canonical majorant `φ ξ` of
  `|q ξ|²`, with `Q ξ := ((μ_c𝔅)⁻¹ C_c ∫ φ ξ)^{1/2}`; the only remaining field is the cost.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix ProbabilityTheory

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.AvgC Shape

variable {𝔰 : Shape}

/-- The canonical coordinates `(𝒴(y), 𝒮(y))` as a pair. -/
def canonYS (y : 𝔰.G₁) : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  (canonY y, canonS y)

lemma measurable_canonYS : Measurable (canonYS (𝔰 := 𝔰)) :=
  measurable_canonY.prodMk measurable_canonS

/-- The parameter form of a function of the canonical coordinates: `q ↦ φ(Y, −sk S)`. -/
def canonPull (φ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ → ℝ≥0∞)
    (q : 𝔰.UnipotentParams) : ℝ≥0∞ :=
  φ (q.1, -skewOfReal q.2)

lemma measurable_canonPull {φ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ → ℝ≥0∞}
    (hφ : Measurable φ) : Measurable (canonPull (𝔰 := 𝔰) φ) :=
  hφ.comp (measurable_fst.prodMk
    ((skewOfReal (n := Fin 𝔰.ϱ)).continuous_of_finiteDimensional.measurable.comp
      measurable_snd).neg)

/-- The canonical coordinates of `u(q) w` are the shear of `q`. -/
lemma canonYS_unip_mul (q : 𝔰.UnipotentParams) (w : 𝔰.G₁) :
    canonYS (unipotentOf q * w) =
      ((fibreShear (canonY w) (canonS w) q).1,
        -skewOfReal (fibreShear (canonY w) (canonS w) q).2) := by
  rw [skewOfReal_fibreShear (canonS_conjTranspose w), neg_neg]
  simp only [canonYS, canonY_unip_mul, canonS_unip_mul, fibreShear]

/-- **The fixer-orbit integral in canonical coordinates**: for every `y`,
`∫ φ(𝒴(s⁻¹y), 𝒮(s⁻¹y)) d(fixerHaar)(s) = ∫ φ(Y, −sk S) dq`. -/
theorem lintegral_fixerHaar_canon
    {φ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ → ℝ≥0∞} (hφ : Measurable φ)
    (y : 𝔰.G₁) :
    ∫⁻ s, φ (canonYS (s⁻¹ * y)) ∂fixerHaar 𝔰 = ∫⁻ q, canonPull φ q := by
  have hm : Measurable fun s : 𝔰.G₁ ↦ φ (canonYS (s⁻¹ * y)) :=
    hφ.comp (measurable_canonYS.comp (measurable_inv.mul_const y))
  rw [lintegral_fixerHaar_eq_inv hm]
  simp only [inv_inv]
  have hin (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      ∫⁻ u : besselU0, φ (canonYS (u.val * embedH h * y)) ∂𝔰.besselHaar₀ =
        ∫⁻ q, canonPull φ q := by
    have hu : Measurable fun u : besselU0 (T := 𝔰.middleGram (1 : ℂ)) ↦
        φ (canonYS (u.val * embedH h * y)) :=
      hφ.comp (measurable_canonYS.comp
        ((measurable_subtypeVal.mul_const _).mul_const _))
    rw [Shape.besselHaar₀, lintegral_map hu (continuous_unipotentOf.subtype_mk _).measurable]
    simp_rw [mul_assoc, canonYS_unip_mul]
    exact lintegral_fibreShear _ _ (measurable_canonPull hφ)
  simp_rw [hin]
  rw [lintegral_const, measure_univ, mul_one]

/-! ### The `L²`-ratio majorant on a tube -/

section Tube

variable {b : ℝ} {f : ℕ}

/-- A weight bounded on `A` by a canonical-coordinate function integrates, against the class
measure `tubeMeas A 1`, to at most the orbit integral of that function. -/
theorem lintegral_tubeMeas_le_orbitIntegral (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁}
    (hA : MeasurableSet A) {g : 𝔰.G₁ → ℝ≥0∞}
    {φ : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ × Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ → ℝ≥0∞} (hφ : Measurable φ)
    (hg : ∀ y ∈ A, g y ≤ φ (canonYS y)) :
    ∫⁻ y, g y ∂tubeMeas X A 1 ≤ orbitIntegral X A (fun y ↦ φ (canonYS y)) := by
  have hF : Measurable fun y : 𝔰.G₁ ↦ φ (canonYS y) := hφ.comp measurable_canonYS
  have hW : Measurable fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 :=
    (measurable_one.indicator hA).mul
      ((X.besselFn .full).continuous.measurable.eNorm.pow_const 2)
  calc ∫⁻ y, g y ∂tubeMeas X A 1
      ≤ ∫⁻ y, A.indicator (fun y ↦ φ (canonYS y)) y ∂tubeMeas X A 1 :=
        lintegral_mono_ae ((ae_mem_tubeMeas X hA 1).mono fun y hy ↦ by
          rw [Set.indicator_of_mem hy]; exact hg y hy)
    _ = ∫⁻ y, (A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2) *
          A.indicator (fun y ↦ φ (canonYS y)) y := by
        rw [tubeMeas, one_smul, lintegral_withDensity_eq_lintegral_mul _ hW (hF.indicator hA)]
        rfl
    _ = orbitIntegral X A (fun y ↦ φ (canonYS y)) := by
        rw [orbitIntegral, ← lintegral_indicator hA]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ A
        · simp [Set.indicator_of_mem hy, mul_comm]
        · simp [Set.indicator_of_notMem hy]

end Tube

namespace SepLift

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

/-- **`orbit_l2` in canonical coordinates**: for `F = φ(𝒴, 𝒮)`,
`∫_A F |W|² ≤ (μ_c𝔅)⁻¹ · (C_c · ∫ φ(Y, −sk S) dq) · tubeMeas A 1 univ`. -/
theorem orbit_l2_canon (L : SepLift D v γ Ω)
    {φ : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ × Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ → ℝ≥0∞}
    (hφ : Measurable φ)
    (hμ : D.shape.fixerMeasure L.c L.𝔅 ≠ 0) (hμ' : D.shape.fixerMeasure L.c L.𝔅 ≠ ⊤) :
    orbitIntegral (D.filling.besselSystem v) L.A (fun y ↦ φ (canonYS y)) ≤
      (D.shape.fixerMeasure L.c L.𝔅)⁻¹ * (fixerConst D.shape L.c * ∫⁻ q, canonPull φ q) *
        tubeMeas (D.filling.besselSystem v) L.A 1 .univ :=
  L.orbit_l2 (hφ.comp measurable_canonYS)
    (fun y ↦ (lintegral_fixerHaar_canon hφ y).le) hμ hμ'

/-- The `L²`-ratio majorant `Q = ((μ_c𝔅)⁻¹ C_c ∫ φ)^{1/2}` of a canonical weight `φ`. -/
def canonQ (L : SepLift D v γ Ω)
    (φ : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ × Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ → ℝ≥0∞) :
    ℝ≥0∞ :=
  ((D.shape.fixerMeasure L.c L.𝔅)⁻¹ * (fixerConst D.shape L.c * ∫⁻ q, canonPull φ q)) ^
    (1 / 2 : ℝ)

/-- **The `q_l2` field from a canonical majorant** (the `φ₂` side): if
`|q y|² ≤ φ(𝒴(y), 𝒮(y))` on the tube, then `∫ |q|² d(tubeMeas A 1) ≤ (canonQ φ)² · mass`. -/
theorem q_l2_of_canon (L : SepLift D v γ Ω)
    {φ : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ × Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ → ℝ≥0∞}
    (hφ : Measurable φ)
    (hμ : D.shape.fixerMeasure L.c L.𝔅 ≠ 0) (hμ' : D.shape.fixerMeasure L.c L.𝔅 ≠ ⊤)
    {q : D.shape.G₁ → ℂ} (hq : ∀ y ∈ L.A, ‖q y‖ₑ ^ 2 ≤ φ (canonYS y)) :
    ∫⁻ y, ‖q y‖ₑ ^ 2 ∂tubeMeas (D.filling.besselSystem v) L.A 1 ≤
      L.canonQ φ ^ 2 * tubeMeas (D.filling.besselSystem v) L.A 1 .univ := by
  have hsq : L.canonQ φ ^ 2 =
      (D.shape.fixerMeasure L.c L.𝔅)⁻¹ * (fixerConst D.shape L.c * ∫⁻ q, canonPull φ q) := by
    simp only [canonQ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq]
  exact (lintegral_tubeMeas_le_orbitIntegral _ L.isCompact_A.measurableSet hφ hq).trans
    (L.orbit_l2_canon hφ hμ hμ')

end SepLift

end New.Strip34.Cover
