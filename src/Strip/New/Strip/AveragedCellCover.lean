module

public import Strip.New.Strip.ThreeQuarters
public import Strip.New.Strip.AveragedCore

set_option autoImplicit false

/-! # Averaged Theorem C, Theorem B″ (see `Strip.New.Strip.AveragedCore` for the overview) -/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ComplexConjugate ProbabilityTheory Measure

namespace New

open Matrix.Norms.L2Operator

namespace BesselSystem

open RealPlace AvgC

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- **One separated class of one cell** (Theorem B″ of the paper argument, in the
Lean variables): as `New.BesselSystem.IsCutCellBound` (the same `L²` contraction for
the cut kernel `ψ(γ t z) W(γ t z) ⊗ conj W(t z)` on `A`), with a signed class weight `χ` in the
slice variable (not fixer invariant), capture only where `χ (t x z) ≠ 0` (no orbit type), and a
separation `χ (t x z) = ∫ p ξ x · q ξ z dλ` on `A` for almost every shift `x`. -/
structure IsSeparatedCellBound (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ)) (γ : 𝔰.G₁) (ρ : ℝ)
    (χ : 𝔰.G₁ → ℂ) (A : Set 𝔰.G₁) (ν : Measure 𝔰.G₁) (m : Measure 𝔰.FixerFactors)
    (t : 𝔰.FixerFactors → 𝔰.G₁) {Ξ : Type} [MeasurableSpace Ξ] (lam : Measure Ξ)
    (p : Ξ → 𝔰.FixerFactors → ℂ) (q : Ξ → 𝔰.G₁ → ℂ) : Prop where
  isCompact : IsCompact A
  measurable : Measurable t
  mem_besselFixer (x : 𝔰.FixerFactors) : t x ∈ besselFixer
  isProbabilityMeasure : IsProbabilityMeasure m
  isFiniteMeasure : IsFiniteMeasure ν
  /-- The mean `L²` bound for the cut kernels on `A` (the field of `IsCutCellBound`). -/
  isL2Contraction : IsL2Contraction m (volume.restrict A) ν
    fun (i : X.Index × X.Index) (x : 𝔰.FixerFactors) (z : 𝔰.G₁) ↦
      (ψ (γ * t x * z) : ℂ) *
        (X.besselFn .full (γ * t x * z) i.1 * conj (X.besselFn .full (t x * z) i.2))
  measurable_χ : Measurable χ
  bounded_χ : ∃ C, ∀ z, ‖χ z‖ ≤ C
  sigmaFinite_lam : SigmaFinite lam
  measurable_p : Measurable ↿p
  measurable_q : Measurable ↿q
  bounded_q : ∃ C, ∀ ξ z, ‖q ξ z‖ ≤ C
  integrable_p : ∀ᵐ x ∂m, Integrable (fun ξ ↦ p ξ x) lam
  /-- (capture) -/
  ae_mem : ∀ᵐ x ∂m, ∀ z ∈ frameBox ρ, besselLength (γ * t x * z) ≤ ρ → ψ (γ * t x * z) ≠ 0 →
    χ (t x * z) ≠ 0 → z ∈ A
  /-- (separation) -/
  sep : ∀ᵐ x ∂m, ∀ z ∈ A, χ (t x * z) = ∫ ξ, p ξ x * q ξ z ∂lam

/-- A separated class from an `IsCutCellBound` (any orbit type, e.g. `∅`): the analytic fields are
those of the cut-cell bound, capture and separation are new. -/
lemma IsSeparatedCellBound.of_isCutCellBound {X : BesselSystem 𝔰 b f} {ψ : C(𝔰.G₁, ℝ)}
    {γ : 𝔰.G₁} {ρ : ℝ} {τ : Set 𝔰.G₁} {A : Set 𝔰.G₁} {ν : Measure 𝔰.G₁}
    {m : Measure 𝔰.FixerFactors} {t : 𝔰.FixerFactors → 𝔰.G₁} (h : X.IsCutCellBound ψ γ ρ τ A ν m t)
    {χ : 𝔰.G₁ → ℂ} (hχ : Measurable χ) (hχ_bdd : ∃ C, ∀ z, ‖χ z‖ ≤ C) {Ξ : Type}
    [MeasurableSpace Ξ] {lam : Measure Ξ} [SigmaFinite lam] {p : Ξ → 𝔰.FixerFactors → ℂ}
    {q : Ξ → 𝔰.G₁ → ℂ} (hp : Measurable ↿p) (hq : Measurable ↿q) (hq_bdd : ∃ C, ∀ ξ z, ‖q ξ z‖ ≤ C)
    (hp_int : ∀ᵐ x ∂m, Integrable (fun ξ ↦ p ξ x) lam)
    (h_capture : ∀ᵐ x ∂m, ∀ z ∈ frameBox ρ, besselLength (γ * t x * z) ≤ ρ →
      ψ (γ * t x * z) ≠ 0 → χ (t x * z) ≠ 0 → z ∈ A)
    (h_sep : ∀ᵐ x ∂m, ∀ z ∈ A, χ (t x * z) = ∫ ξ, p ξ x * q ξ z ∂lam) :
    X.IsSeparatedCellBound ψ γ ρ χ A ν m t lam p q where
  isCompact := h.isCompact
  measurable := h.measurable
  mem_besselFixer := h.mem_besselFixer
  isProbabilityMeasure := h.isProbabilityMeasure
  isFiniteMeasure := h.isFiniteMeasure
  isL2Contraction := h.isL2Contraction
  measurable_χ := hχ
  bounded_χ := hχ_bdd
  sigmaFinite_lam := inferInstance
  measurable_p := hp
  measurable_q := hq
  bounded_q := hq_bdd
  integrable_p := hp_int
  ae_mem := h_capture
  sep := h_sep

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → BesselSystem 𝔰 b f)

/-- The weighted kernel, for a bounded measurable weight. -/
private lemma integrableOn_smul_piKernel_bdd (σ : FullOrCut) (γ t : ι → 𝔰.G₁)
    {ω : (ι → 𝔰.G₁) → ℂ} (hω : Measurable ω) {c : ℝ} (hω_le : ∀ z, ‖ω z‖ ≤ c)
    {A : Set (ι → 𝔰.G₁)} (hA : IsCompact A) :
    IntegrableOn (fun z : ι → 𝔰.G₁ ↦ ω (t * z) • piKernel X σ γ (t * z)) A := by
  have h_cont : Continuous fun z : ι → 𝔰.G₁ ↦ piKernel X σ γ (t * z) :=
    (continuous_piKernel X σ γ).comp (continuous_const_mul t)
  exact (h_cont.continuousOn.integrableOn_compact hA).bdd_smul c
    (hω.comp (measurable_const_mul t)).aestronglyMeasurable (.of_forall fun z ↦ hω_le _)

/-- Continuity of one entry of the cut kernel `ψ(g s z) W(g s z)_a conj W(s z)_b` in `z`. -/
lemma continuous_cutKernelEntry (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ)) (g s : 𝔰.G₁)
    (i : X.Index × X.Index) : Continuous fun z : 𝔰.G₁ ↦ (ψ (g * s * z) : ℂ) *
      (X.besselFn .full (g * s * z) i.1 * conj (X.besselFn .full (s * z) i.2)) := by
  have hW := (X.besselFn .full).continuous
  have c1 : Continuous fun z : 𝔰.G₁ ↦ g * s * z := continuous_const.mul continuous_id
  have c2 : Continuous fun z : 𝔰.G₁ ↦ s * z := continuous_const.mul continuous_id
  exact (Complex.continuous_ofReal.comp ((ψ.continuous).comp c1)).mul
    (((PiLp.continuous_apply 2 _ i.1).comp (hW.comp c1)).mul
      (Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ i.2).comp (hW.comp c2))))

/-- **One multi-index of separated classes** (Theorem B″ at every place, then the product):
with `Ψ z = ∏_v ψ_v(γ_v z_v)` and `𝒳 z = ∏_v χ_v(z_v)`, the integral of `φ 𝒳 Ψ` times the cut
kernel is at most `∏_v cost_v` plus `∫ ‖φ‖ |𝒳| Ψ ‖K_full − K_cut‖`. The shift is averaged against
`⊗_v m_v` (Cauchy–Schwarz), not chosen: `χ` is not fixer invariant. -/
lemma enorm_integral_smul_piKernel_cut_le_of_isSeparatedCellBound {γ : ι → 𝔰.G₁} {ρ : ι → ℝ}
    (h_radius : ∀ v : ι, b ^ (6 * 𝔰.n + 2) ≤ ρ v)
    {ψ : ι → C(𝔰.G₁, ℝ)} (hψ0 : ∀ v g, 0 ≤ ψ v g) (hψ1 : ∀ v g, ψ v g ≤ 1)
    {χ : ι → 𝔰.G₁ → ℂ} {A : ι → Set 𝔰.G₁} {ν : ι → Measure 𝔰.G₁}
    {m : ι → Measure 𝔰.FixerFactors} {t : ι → 𝔰.FixerFactors → 𝔰.G₁}
    {Ξ : ι → Type} [∀ v, MeasurableSpace (Ξ v)] {lam : ∀ v, Measure (Ξ v)}
    {p : ∀ v, Ξ v → 𝔰.FixerFactors → ℂ} {q : ∀ v, Ξ v → 𝔰.G₁ → ℂ}
    (h_cell : ∀ v, (X v).IsSeparatedCellBound (ψ v) (γ v) (ρ v) (χ v) (A v) (ν v) (m v) (t v)
      (lam v) (p v) (q v))
    {φ : (ι → 𝔰.G₁) → ℂ} (hφ_meas : Measurable φ) (hφ_le : ∀ z : ι → 𝔰.G₁, ‖φ z‖ ≤ 1)
    (hφ_inv : ∀ s z : ι → 𝔰.G₁, (∀ v : ι, s v ∈ besselFixer) → φ (s * z) = φ z)
    (hφ_box : ∀ z : ι → 𝔰.G₁, φ z • piKernel X .cut γ z ≠ 0 → ∀ v : ι, z v ∈ frameBox (ρ v)) :
    let Ψ : (ι → 𝔰.G₁) → ℝ := fun z ↦ ∏ v, ψ v (γ v * z v)
    let 𝒳 : (ι → 𝔰.G₁) → ℂ := fun z ↦ ∏ v, χ v (z v)
    Integrable (fun z ↦ (φ z * 𝒳 z * Ψ z) • piKernel X .cut γ z) ∧
    ‖∫ z, (φ z * 𝒳 z * Ψ z) • piKernel X .cut γ z‖ₑ ≤
      ∏ v, sepCost (m v) (ν v) (lam v) (p v) (q v) +
        ∫⁻ z, ‖φ z‖ₑ * ‖𝒳 z‖ₑ * .ofReal (Ψ z) *
          ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ := by
  intro Ψ 𝒳
  have hΨ_cont : Continuous Ψ := by fun_prop
  have hΨ0 (z) : 0 ≤ Ψ z := prod_nonneg fun v _ ↦ hψ0 v _
  have hΨ1 (z) : Ψ z ≤ 1 := Finset.prod_le_one₀ (fun v _ ↦ hψ0 v _) fun v _ ↦ hψ1 v _
  have ht (v : ι) : Measurable (t v) := (h_cell v).measurable
  have h_prob (v : ι) : IsProbabilityMeasure (m v) := (h_cell v).isProbabilityMeasure
  have h_fin (v : ι) : IsFiniteMeasure (ν v) := (h_cell v).isFiniteMeasure
  have h_sf (v : ι) : SigmaFinite (lam v) := (h_cell v).sigmaFinite_lam
  choose Cχ hCχ using fun v ↦ (h_cell v).bounded_χ
  choose Cq hCq using fun v ↦ (h_cell v).bounded_q
  have h𝒳_meas : Measurable 𝒳 :=
    Finset.measurable_prod _ fun v _ ↦ (h_cell v).measurable_χ.comp (measurable_pi_apply v)
  have h𝒳_le (z : ι → 𝔰.G₁) : ‖𝒳 z‖ ≤ ∏ v, Cχ v := by
    simp only [𝒳, Complex.norm_prod]
    gcongr with v
    exact hCχ v _
  -- The weight `φ 𝒳 Ψ`.
  let ω (z : ι → 𝔰.G₁) : ℂ := φ z * 𝒳 z * Ψ z
  have hω_meas : Measurable ω :=
    (hφ_meas.mul h𝒳_meas).mul (Complex.measurable_ofReal.comp hΨ_cont.measurable)
  have hω_le (z : ι → 𝔰.G₁) : ‖ω z‖ ≤ ∏ v, Cχ v := by
    simp only [ω, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΨ0 z)]
    have hCpos : 0 ≤ ∏ v, Cχ v := (norm_nonneg _).trans (h𝒳_le 1)
    calc ‖φ z‖ * ‖𝒳 z‖ * Ψ z ≤ 1 * (∏ v, Cχ v) * 1 :=
          mul_le_mul (mul_le_mul (hφ_le z) (h𝒳_le z) (norm_nonneg _) zero_le_one) (hΨ1 z)
            (hΨ0 z) (mul_nonneg zero_le_one hCpos)
      _ = _ := by ring
  -- The product kernel and its `L²` contraction.
  let kk (i : ∀ v, (X v).Index × (X v).Index) (x : ι → 𝔰.FixerFactors) (z : ι → 𝔰.G₁) : ℂ :=
    ∏ v : ι, ((ψ v (γ v * t v (x v) * z v) : ℂ) *
      ((X v).besselFn .full (γ v * t v (x v) * z v) (i v).1 * conj
        ((X v).besselFn .full (t v (x v) * z v) (i v).2)))
  have hL2 := IsL2Contraction.pi (X := 𝔰.FixerFactors) (Y := 𝔰.G₁) (m := m)
    (μ := fun v ↦ volume.restrict (A v)) (n := ν) (by fun_prop)
    (fun v i x ↦ ContinuousOn.integrableOn_compact (h_cell v).isCompact
      (continuous_cutKernelEntry (X v) (ψ v) (γ v) (t v x) i).continuousOn)
    (fun v ↦ (h_cell v).isL2Contraction)
  have hkk_meas (i : ∀ v, (X v).Index × (X v).Index) : Measurable ↿(kk i) := by
    simp only [kk]
    fun_prop
  have hkk_int (i : ∀ v, (X v).Index × (X v).Index) (x : ι → 𝔰.FixerFactors) :
      Integrable (kk i x) (Measure.pi fun v ↦ volume.restrict (A v)) :=
    Integrable.fintype_prod_dep (f := fun v (z : 𝔰.G₁) ↦ (ψ v (γ v * t v (x v) * z) : ℂ) *
      ((X v).besselFn .full (γ v * t v (x v) * z) (i v).1 * conj
        ((X v).besselFn .full (t v (x v) * z) (i v).2)))
      fun v ↦ ContinuousOn.integrableOn_compact (h_cell v).isCompact
        (continuous_cutKernelEntry (X v) (ψ v) (γ v) (t v (x v)) (i v)).continuousOn
  -- The product separation.
  let P (ξ : ∀ v, Ξ v) (x : ι → 𝔰.FixerFactors) : ℂ := ∏ v, p v (ξ v) (x v)
  let Q (ξ : ∀ v, Ξ v) (z : ι → 𝔰.G₁) : ℂ := ∏ v, q v (ξ v) (z v)
  have hP_meas : Measurable ↿P := Finset.measurable_prod _ fun v _ ↦ (h_cell v).measurable_p.comp
    (((measurable_pi_apply v).comp measurable_fst).prodMk
      ((measurable_pi_apply v).comp measurable_snd))
  have hQ_meas : Measurable ↿Q := Finset.measurable_prod _ fun v _ ↦ (h_cell v).measurable_q.comp
    (((measurable_pi_apply v).comp measurable_fst).prodMk
      ((measurable_pi_apply v).comp measurable_snd))
  have hQ_le (ξ : ∀ v, Ξ v) (z : ι → 𝔰.G₁) : ‖Q ξ z‖ ≤ ∏ v, Cq v := by
    simp only [Q, Complex.norm_prod]
    gcongr with v
    exact hCq v _ _
  -- Good shifts.
  have h_ae : ∀ᵐ x : ι → 𝔰.FixerFactors ∂Measure.pi m,
      (∀ v : ι, Integrable (fun ξ ↦ p v ξ (x v)) (lam v)) ∧
      (∀ v : ι, ∀ z ∈ frameBox (ρ v), besselLength (γ v * t v (x v) * z) ≤ ρ v →
        ψ v (γ v * t v (x v) * z) ≠ 0 → χ v (t v (x v) * z) ≠ 0 → z ∈ A v) ∧
      (∀ v : ι, ∀ z ∈ A v, χ v (t v (x v) * z) = ∫ ξ, p v ξ (x v) * q v ξ z ∂lam v) := by
    have h1 := ae_pi_le_pi (Filter.eventually_pi fun v ↦ (h_cell v).integrable_p)
    have h2 := ae_pi_le_pi (Filter.eventually_pi fun v ↦ (h_cell v).ae_mem)
    have h3 := ae_pi_le_pi (Filter.eventually_pi fun v ↦ (h_cell v).sep)
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 using ⟨hx1, hx2, hx3⟩
  have hP_int : ∀ᵐ x ∂Measure.pi m, Integrable (fun ξ ↦ P ξ x) (Measure.pi lam) := by
    filter_upwards [h_ae] with x hx
    exact Integrable.fintype_prod_dep (f := fun v ξ ↦ p v ξ (x v)) hx.1
  have h_core := lintegral_enorm_mainVec_le hkk_meas hkk_int hL2 hφ_meas hφ_le hP_meas hQ_meas
    hQ_le hP_int
  have h_cost := sepCostW_pi_le (lam := lam) (m := m) (n := ν)
    (fun v ↦ (h_cell v).measurable_p) (fun v ↦ (h_cell v).measurable_q) hφ_le
  have hA : IsCompact (Set.univ.pi A) := isCompact_univ_pi fun v ↦ (h_cell v).isCompact
  let F (σ : FullOrCut) (z : ι → 𝔰.G₁) :
      EuclideanSpace ℂ (((v : ι) → (X v).Index) × ((v : ι) → (X v).Index)) :=
    ω z • piKernel X σ γ z
  -- At a good shift `x`: support, translation, and the bound by the main vector.
  have h_good (x : ι → 𝔰.FixerFactors)
      (hx : (∀ v : ι, Integrable (fun ξ ↦ p v ξ (x v)) (lam v)) ∧
        (∀ v : ι, ∀ z ∈ frameBox (ρ v), besselLength (γ v * t v (x v) * z) ≤ ρ v →
          ψ v (γ v * t v (x v) * z) ≠ 0 → χ v (t v (x v) * z) ≠ 0 → z ∈ A v) ∧
        (∀ v : ι, ∀ z ∈ A v, χ v (t v (x v) * z) = ∫ ξ, p v ξ (x v) * q v ξ z ∂lam v)) :
      Integrable (F .cut) ∧
      ‖∫ z, F .cut z‖ₑ ≤ ‖mainVec (Measure.pi fun v ↦ volume.restrict (A v)) (Measure.pi lam)
          kk φ P Q x‖ₑ +
        ∫⁻ z, ‖φ z‖ₑ * ‖𝒳 z‖ₑ * .ofReal (Ψ z) *
          ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ := by
    obtain ⟨-, hx_cap, hx_sep⟩ := hx
    set s : ι → 𝔰.G₁ := fun v ↦ t v (x v)
    have hs (v : ι) : s v ∈ besselFixer := (h_cell v).mem_besselFixer (x v)
    have h_supp (z : ι → 𝔰.G₁) (hz : z ∉ Set.univ.pi A) : F .cut (s * z) = 0 := by
      by_contra h_ne
      have h_ne' : φ (s * z) • piKernel X .cut γ (s * z) ≠ 0 := by
        intro h0; apply h_ne
        simp only [F, ω, mul_comm (φ _), mul_assoc, mul_smul, h0, smul_zero]
      have hΨ_ne : Ψ (s * z) ≠ 0 := by
        intro h0; apply h_ne; simp [F, ω, h0]
      have h𝒳_ne : 𝒳 (s * z) ≠ 0 := by
        intro h0; apply h_ne; simp [F, ω, h0]
      refine hz fun v _ ↦ hx_cap v (z v) (fun a ↦ ?_) ?_ ?_ ?_
      · simpa [frameVector_mul_of_mem_besselFixer (hs v)] using hφ_box (s * z) h_ne' v a
      · have h_inCut : InCut (γ v * (s * z) v) b :=
          inCut_of_piKernel_ne_zero X (right_ne_zero_of_smul h_ne') v
        simpa [mul_assoc, s] using h_inCut.trans (h_radius v)
      · have := (prod_ne_zero_iff.1 hΨ_ne) v (mem_univ v)
        simpa [mul_assoc, s, Ψ] using this
      · have := (prod_ne_zero_iff.1 h𝒳_ne) v (mem_univ v)
        simpa [s, 𝒳] using this
    have h_int (σ : FullOrCut) : IntegrableOn (fun z ↦ F σ (s * z)) (Set.univ.pi A) :=
      integrableOn_smul_piKernel_bdd X σ γ s hω_meas hω_le hA
    have h_translate : ∫ z, F .cut z = ∫ z in Set.univ.pi A, F .cut (s * z) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_supp,
        integral_mul_left_eq_self (F .cut) s]
    have h_intF : Integrable (F .cut) := by
      have h1 : Integrable (fun z ↦ F .cut (s * z)) :=
        (h_int .cut).integrable_of_forall_notMem_eq_zero h_supp
      simpa using h1.comp_mul_left s⁻¹
    refine ⟨h_intF, ?_⟩
    -- The main term is the main vector of the abstract bound.
    have h_full : ‖∫ z in Set.univ.pi A, F .full (s * z)‖ₑ ≤
        ‖mainVec (Measure.pi fun v ↦ volume.restrict (A v)) (Measure.pi lam) kk φ P Q x‖ₑ := by
      have h_sepz (z : ι → 𝔰.G₁) (hz : z ∈ Set.univ.pi A) :
          𝒳 (s * z) = ∫ ξ, P ξ x * Q ξ z ∂Measure.pi lam := by
        simp only [𝒳, P, Q, ← Finset.prod_mul_distrib]
        rw [integral_fintype_prod_eq_prod (f := fun v ξ ↦ p v ξ (x v) * q v ξ (z v))]
        exact Finset.prod_congr rfl fun v _ ↦ hx_sep v (z v) (hz v (Set.mem_univ v))
      have h_congr : ∫ z in Set.univ.pi A, F .full (s * z) = ∫ z in Set.univ.pi A,
          (φ z * (∫ ξ, P ξ x * Q ξ z ∂Measure.pi lam) * Ψ (s * z)) • piKernel X .full γ (s * z) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun v ↦ (h_cell v).isCompact.measurableSet)
          fun z hz ↦ by simp only [F, ω, hφ_inv s z hs, h_sepz z hz]
      have h_int' : IntegrableOn (fun z ↦ (φ z * (∫ ξ, P ξ x * Q ξ z ∂Measure.pi lam) *
          Ψ (s * z)) • piKernel X .full γ (s * z)) (Set.univ.pi A) :=
        (h_int .full).congr_fun (fun z hz ↦ by simp only [F, ω, hφ_inv s z hs, h_sepz z hz])
          (MeasurableSet.univ_pi fun v ↦ (h_cell v).isCompact.measurableSet)
      rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, h_congr]
      refine le_of_eq ?_
      rw [RealPlace.euclidean_enorm_sq_eq_sum, RealPlace.euclidean_enorm_sq_eq_sum,
        ← (Equiv.arrowProdEquivProdArrow ..).sum_comp]
      simp only [eval_integral_piLp h_int'.eval_piLp]
      simp [mainVec, Ψ, s, kk, ← restrict_pi_pi, volume_pi, piKernel, mul_assoc,
        Finset.prod_mul_distrib]
    have h_diff : ‖∫ z in Set.univ.pi A, F .full (s * z) - F .cut (s * z)‖ₑ ≤
        ∫⁻ z, ‖φ z‖ₑ * ‖𝒳 z‖ₑ * .ofReal (Ψ z) *
          ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ := by
      rw [← lintegral_mul_left_eq_self _ s]
      refine ((enorm_integral_le_lintegral_enorm _).trans
        (setLIntegral_le_lintegral _ _)).trans_eq ?_
      refine lintegral_congr fun z ↦ ?_
      simp only [F, ω, ← smul_sub, enorm_smul, enorm_mul]
      rw [← ofReal_norm (Ψ (s * z) : ℂ), Complex.norm_real, Real.norm_of_nonneg (hΨ0 _)]
    calc ‖∫ z, F .cut z‖ₑ
      _ = ‖(∫ z in Set.univ.pi A, F .full (s * z)) -
            ∫ z in Set.univ.pi A, F .full (s * z) - F .cut (s * z)‖ₑ := by
        rw [h_translate, integral_sub (h_int .full) (h_int .cut), _root_.sub_sub_cancel]
      _ ≤ _ := enorm_sub_le.trans (add_le_add h_full h_diff)
  obtain ⟨x₀, hx₀⟩ := h_ae.exists
  refine ⟨(h_good x₀ hx₀).1, ?_⟩
  set E := ∫⁻ z, ‖φ z‖ₑ * ‖𝒳 z‖ₑ * .ofReal (Ψ z) * ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ
  have h_mv_meas : AEMeasurable (fun x ↦ ‖mainVec (Measure.pi fun v ↦ volume.restrict (A v))
      (Measure.pi lam) kk φ P Q x‖ₑ) (Measure.pi m) := by
    simp_rw [mainVec, enorm_toLp_eq]
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).pow_const _ |>.aemeasurable
    refine (New.measurable_integral (f := fun (x : ι → 𝔰.FixerFactors) (z : ι → 𝔰.G₁) ↦
      φ z * (∫ ξ, P ξ x * Q ξ z ∂Measure.pi lam) * kk i x z) ?_).eNorm.pow_const 2
    refine ((hφ_meas.comp measurable_snd).mul ?_).mul (hkk_meas i)
    exact New.measurable_integral (f := fun (xz : (ι → 𝔰.FixerFactors) × (ι → 𝔰.G₁))
      (ξ : ∀ v, Ξ v) ↦ P ξ xz.1 * Q ξ xz.2)
      ((hP_meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        (hQ_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  calc ‖∫ z, F .cut z‖ₑ = ∫⁻ _, ‖∫ z, F .cut z‖ₑ ∂Measure.pi m := by simp
    _ ≤ ∫⁻ x, (‖mainVec (Measure.pi fun v ↦ volume.restrict (A v)) (Measure.pi lam)
          kk φ P Q x‖ₑ + E) ∂Measure.pi m := lintegral_mono_ae (h_ae.mono fun x hx ↦ (h_good x hx).2)
    _ = ∫⁻ x, ‖mainVec (Measure.pi fun v ↦ volume.restrict (A v)) (Measure.pi lam)
          kk φ P Q x‖ₑ ∂Measure.pi m + E := by
        rw [lintegral_add_right' _ aemeasurable_const]; simp
    _ ≤ _ := by gcongr; exact h_core.trans h_cost

/-! ### Separated cell covers and the averaged Theorem C -/

/-- **A separated cell cover of the kernel at `γ`** (box-integrated classes,
remainder slot): kernel pieces `cut i ≥ 0` and an **outer piece** `out ≥ 0` with
`out + ∑ cut i = 1` (in the variable `γ z`); the outer piece has no cell, its contribution is the
remainder term of Theorem C. Each cell piece `i` is split into finitely many **classes** `k : T i`
with signed weights `χ ⟨i, k⟩` (in the slice variable `z`, not fixer invariant) that sum to `1`
where the piece and the cut kernel live, with `∑_k |χ| ≤ Λ` (`Λ_abs`). Each class has a separated
bound (`IsSeparatedCellBound`), and `(∑_{classes} cost)² ≤ C`. -/
structure SeparatedCellCover (X : BesselSystem 𝔰 b f) (γ : 𝔰.G₁) (ρ C Λ : ℝ) where
  /-- The index type of the cell pieces. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The cell pieces. -/
  cut : ι → C(𝔰.G₁, ℝ)
  cut_nonneg (i : ι) (g : 𝔰.G₁) : 0 ≤ cut i g
  /-- The outer piece (no cell; remainder slot). -/
  out : C(𝔰.G₁, ℝ)
  out_nonneg (g : 𝔰.G₁) : 0 ≤ out g
  sum_cut (g : 𝔰.G₁) : out g + ∑ i, cut i g = 1
  /-- The classes of each cell piece. -/
  T : ι → Type
  [fintypeT (i : ι) : Fintype (T i)]
  /-- The signed class weights. -/
  χ : (Σ i, T i) → 𝔰.G₁ → ℂ
  sum_χ (i : ι) (z : 𝔰.G₁) : z ∈ frameBox ρ → besselLength (γ * z) ≤ ρ → cut i (γ * z) ≠ 0 →
    ∑ k, χ ⟨i, k⟩ z = 1
  Λ_nonneg : 0 ≤ Λ
  abs_χ (i : ι) (z : 𝔰.G₁) : ∑ k, ‖χ ⟨i, k⟩ z‖ ≤ Λ
  /-- The data of the classes. -/
  A : (Σ i, T i) → Set 𝔰.G₁
  ν : (Σ i, T i) → Measure 𝔰.G₁
  m : (Σ i, T i) → Measure 𝔰.FixerFactors
  t : (Σ i, T i) → 𝔰.FixerFactors → 𝔰.G₁
  Ξ : (Σ i, T i) → Type
  [measurableSpaceΞ (p : Σ i, T i) : MeasurableSpace (Ξ p)]
  lam : (p : Σ i, T i) → Measure (Ξ p)
  sepP : (p : Σ i, T i) → Ξ p → 𝔰.FixerFactors → ℂ
  sepQ : (p : Σ i, T i) → Ξ p → 𝔰.G₁ → ℂ
  bound (p : Σ i, T i) : X.IsSeparatedCellBound (cut p.1) γ ρ (χ p) (A p) (ν p) (m p) (t p)
    (lam p) (sepP p) (sepQ p)
  mass_le : (∑ p, sepCost (m p) (ν p) (lam p) (sepP p) (sepQ p)) ^ 2 ≤ ENNReal.ofReal C

attribute [instance] SeparatedCellCover.fintype SeparatedCellCover.fintypeT
  SeparatedCellCover.measurableSpaceΞ

lemma SeparatedCellCover.cut_le_one {X : BesselSystem 𝔰 b f} {γ : 𝔰.G₁} {ρ C Λ : ℝ}
    (c : X.SeparatedCellCover γ ρ C Λ) (i : c.ι) (g : 𝔰.G₁) : c.cut i g ≤ 1 := by
  have h := c.sum_cut g
  have := Finset.single_le_sum (fun j _ ↦ c.cut_nonneg j g) (Finset.mem_univ i)
  linarith [c.out_nonneg g]

/-- The weight of the outer (remainder) part at the places: `1 − ∏_v (1 − out_v(γ_v z_v))`. -/
def outerWeight (O : ι → C(𝔰.G₁, ℝ)) (γ z : ι → 𝔰.G₁) : ℝ :=
  1 - ∏ v, (1 - O v (γ v * z v))

lemma le_ofReal_sqrt_of_sq_le {a : ℝ≥0∞} {C : ℝ} (h : a ^ 2 ≤ ENNReal.ofReal C) :
    a ≤ ENNReal.ofReal √C := by
  by_cases hC : 0 ≤ C
  · rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt hC]
    exact h
  · rw [ENNReal.ofReal_of_nonpos (not_le.1 hC).le] at h
    have : a = 0 := by simpa using h
    simp [this]

lemma prod_sqrt_le_sqrt_prod (C : ι → ℝ) : ∏ v, √(C v) ≤ √(∏ v, C v) := by
  by_cases h : ∀ v, 0 ≤ C v
  · have h_sq : (∏ v, √(C v)) ^ 2 = ∏ v, C v := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun v _ ↦ Real.sq_sqrt (h v)
    rw [← h_sq, Real.sqrt_sq (Finset.prod_nonneg fun v _ ↦ Real.sqrt_nonneg _)]
  · push_neg at h
    obtain ⟨v, hv⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (Real.sqrt_eq_zero_of_nonpos hv.le)]
    exact Real.sqrt_nonneg _

/-- **The averaged Theorem C.** Let each `X v` have a separated cell cover at `γ v` with
constant `C v` and `Λ_abs = Λ v`, `b ^ (6 n + 2) ≤ ρ v`, and let `φ` be measurable, of modulus at most
`1`, left invariant under the fixer at each place, and such that `φ` times the cut kernel vanishes off
the boxes. Then the Hilbert–Schmidt norm of `∫ φ · W♭(γ z) ⊗ W♭(z)^*` is at most
`(∏_v C v)^(1/2) + (∏_v Λ v) ∫ ‖φ‖ ‖K_full − K_cut‖ + ‖∫ φ R K_cut‖`, with
`R = 1 − ∏_v (1 − out_v(γ_v z_v))` the weight of the outer pieces (the remainder slot). The shift is
averaged per class (Cauchy–Schwarz against `⊗_v m_v`) instead of chosen per multi-index. -/
theorem enorm_integral_piKernel_cut_le_of_separatedCellCover {γ : ι → 𝔰.G₁} {ρ C Λ : ι → ℝ}
    (h_radius : ∀ v : ι, b ^ (6 * 𝔰.n + 2) ≤ ρ v)
    (cov : ∀ v, (X v).SeparatedCellCover (γ v) (ρ v) (C v) (Λ v))
    {φ : (ι → 𝔰.G₁) → ℂ} (hφ_meas : Measurable φ) (hφ_le : ∀ z : ι → 𝔰.G₁, ‖φ z‖ ≤ 1)
    (hφ_inv : ∀ s z : ι → 𝔰.G₁, (∀ v : ι, s v ∈ besselFixer) → φ (s * z) = φ z)
    (hφ_box : ∀ z : ι → 𝔰.G₁, φ z • piKernel X .cut γ z ≠ 0 → ∀ v : ι, z v ∈ frameBox (ρ v)) :
    ‖∫ z, φ z • piKernel X .cut γ z‖ₑ ≤
      .ofReal √(∏ v, C v) +
        .ofReal (∏ v, Λ v) * (∫⁻ z, ‖φ z‖ₑ * ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ) +
      ‖∫ z, (φ z * outerWeight (fun v ↦ (cov v).out) γ z) • piKernel X .cut γ z‖ₑ := by
  let Ψ (j : ∀ v, Σ i, (cov v).T i) (z : ι → 𝔰.G₁) : ℝ := ∏ v, (cov v).cut (j v).1 (γ v * z v)
  let 𝒳 (j : ∀ v, Σ i, (cov v).T i) (z : ι → 𝔰.G₁) : ℂ := ∏ v, (cov v).χ (j v) (z v)
  set R := outerWeight (fun v ↦ (cov v).out) γ
  have h_piece (j : ∀ v, Σ i, (cov v).T i) :=
    enorm_integral_smul_piKernel_cut_le_of_isSeparatedCellBound X h_radius
      (ψ := fun v ↦ (cov v).cut (j v).1) (fun v ↦ (cov v).cut_nonneg _)
      (fun v ↦ (cov v).cut_le_one _) (fun v ↦ (cov v).bound (j v)) hφ_meas hφ_le hφ_inv hφ_box
  -- The partition: cells and the outer part.
  have h_split (z : ι → 𝔰.G₁) : φ z • piKernel X .cut γ z =
      ∑ j, (φ z * 𝒳 j z * Ψ j z) • piKernel X .cut γ z + (φ z * R z) • piKernel X .cut γ z := by
    by_cases h0 : φ z • piKernel X .cut γ z = 0
    · have h_zero (c : ℂ) : (φ z * c) • piKernel X .cut γ z = 0 := by
        rw [mul_comm, mul_smul, h0, smul_zero]
      simp only [h0, mul_assoc (φ z), h_zero, Finset.sum_const_zero, add_zero]
    have hbox := hφ_box z h0
    have hlen (v : ι) : besselLength (γ v * z v) ≤ ρ v :=
      (inCut_of_piKernel_ne_zero X (right_ne_zero_of_smul h0) v).trans (h_radius v)
    have h_place (v : ι) : (((1 - (cov v).out (γ v * z v) : ℝ)) : ℂ) =
        ∑ p : Σ i, (cov v).T i, (cov v).χ p (z v) * ((cov v).cut p.1 (γ v * z v) : ℂ) := by
      rw [Fintype.sum_sigma]
      have h1 : 1 - (cov v).out (γ v * z v) = ∑ i, (cov v).cut i (γ v * z v) := by
        linarith [(cov v).sum_cut (γ v * z v)]
      rw [h1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hc : (cov v).cut i (γ v * z v) = 0
      · simp [hc]
      · show ((cov v).cut i (γ v * z v) : ℂ) =
          ∑ y, (cov v).χ ⟨i, y⟩ (z v) * ((cov v).cut i (γ v * z v) : ℂ)
        rw [← Finset.sum_mul, (cov v).sum_χ i (z v) (hbox v) (hlen v) hc, one_mul]
    have h_sum : ∑ j, 𝒳 j z * (Ψ j z : ℂ) = ((1 - R z : ℝ) : ℂ) := by
      have hR : 1 - R z = ∏ v, (1 - (cov v).out (γ v * z v)) := by
        simp only [R, outerWeight]; ring
      rw [hR, Complex.ofReal_prod]
      simp only [h_place]
      rw [← AvgC.sum_pi_prod_comm]
      simp only [𝒳, Ψ, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    rw [← Finset.sum_smul, ← add_smul]
    congr 1
    have : ∑ j, φ z * 𝒳 j z * (Ψ j z : ℂ) = φ z * ∑ j, 𝒳 j z * (Ψ j z : ℂ) := by
      rw [Finset.mul_sum]; simp only [mul_assoc]
    rw [this, h_sum]
    push_cast
    ring
  have h_cells_int (j : ∀ v, Σ i, (cov v).T i) := (h_piece j).1
  -- The main term.
  have h_main : ∑ j : (∀ v, Σ i, (cov v).T i),
      ∏ v, sepCost ((cov v).m (j v)) ((cov v).ν (j v)) ((cov v).lam (j v)) ((cov v).sepP (j v))
        ((cov v).sepQ (j v)) ≤ .ofReal √(∏ v, C v) := by
    rw [AvgC.sum_pi_prod_comm (fun v (p : Σ i, (cov v).T i) ↦ sepCost ((cov v).m p) ((cov v).ν p)
      ((cov v).lam p) ((cov v).sepP p) ((cov v).sepQ p))]
    calc _ ≤ ∏ v, ENNReal.ofReal √(C v) :=
          Finset.prod_le_prod' fun v _ ↦ le_ofReal_sqrt_of_sq_le (cov v).mass_le
      _ = ENNReal.ofReal (∏ v, √(C v)) :=
          (ENNReal.ofReal_prod_of_nonneg fun v _ ↦ Real.sqrt_nonneg _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (prod_sqrt_le_sqrt_prod C)
  -- The errors.
  have hK : Continuous fun z ↦ piKernel X .full γ z - piKernel X .cut γ z :=
    (continuous_piKernel X .full γ).sub (continuous_piKernel X .cut γ)
  have hχm (v : ι) (p : Σ i, (cov v).T i) : Measurable ((cov v).χ p) :=
    ((cov v).bound p).measurable_χ
  have h_err : ∑ j : (∀ v, Σ i, (cov v).T i),
      ∫⁻ z, ‖φ z‖ₑ * ‖𝒳 j z‖ₑ * .ofReal (Ψ j z) * ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ ≤
      .ofReal (∏ v, Λ v) * ∫⁻ z, ‖φ z‖ₑ * ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ := by
    have hmeas (j : ∀ v, Σ i, (cov v).T i) : Measurable fun z ↦
        ‖φ z‖ₑ * ‖𝒳 j z‖ₑ * ENNReal.ofReal (Ψ j z) *
          ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ := by
      have h𝒳 : Measurable (𝒳 j) := Finset.measurable_prod _ fun v _ ↦
        (hχm v (j v)).comp (measurable_pi_apply v)
      have hΨ : Measurable (Ψ j) := by
        have : Continuous (Ψ j) := by fun_prop
        exact this.measurable
      exact ((hφ_meas.eNorm.mul h𝒳.eNorm).mul (ENNReal.measurable_ofReal.comp hΨ)).mul
        hK.measurable.eNorm
    rw [← lintegral_finsetSum _ fun j _ ↦ hmeas j, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z ↦ ?_
    have h_pt : ∑ j : (∀ v, Σ i, (cov v).T i), ‖𝒳 j z‖ₑ * ENNReal.ofReal (Ψ j z) ≤
        ENNReal.ofReal (∏ v, Λ v) := by
      simp only [𝒳, Ψ, AvgC.enorm_prod_complex,
        ENNReal.ofReal_prod_of_nonneg fun v _ ↦ (cov v).cut_nonneg _ _, ← Finset.prod_mul_distrib]
      rw [AvgC.sum_pi_prod_comm (fun v (p : Σ i, (cov v).T i) ↦
          ‖(cov v).χ p (z v)‖ₑ * ENNReal.ofReal ((cov v).cut p.1 (γ v * z v))),
        ENNReal.ofReal_prod_of_nonneg fun v _ ↦ (cov v).Λ_nonneg]
      refine Finset.prod_le_prod' fun v _ ↦ ?_
      rw [Fintype.sum_sigma]
      calc ∑ i, ∑ k, ‖(cov v).χ ⟨i, k⟩ (z v)‖ₑ * ENNReal.ofReal ((cov v).cut i (γ v * z v))
          ≤ ∑ i, ENNReal.ofReal ((cov v).cut i (γ v * z v)) * ENNReal.ofReal (Λ v) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← Finset.sum_mul, mul_comm]
            gcongr
            calc ∑ k, ‖(cov v).χ ⟨i, k⟩ (z v)‖ₑ
                = ENNReal.ofReal (∑ k, ‖(cov v).χ ⟨i, k⟩ (z v)‖) := by
                  rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ norm_nonneg _]; simp [ofReal_norm]
              _ ≤ _ := ENNReal.ofReal_le_ofReal ((cov v).abs_χ i (z v))
        _ = ENNReal.ofReal (∑ i, (cov v).cut i (γ v * z v)) * ENNReal.ofReal (Λ v) := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (cov v).cut_nonneg _ _]
        _ ≤ 1 * ENNReal.ofReal (Λ v) := by
            gcongr
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            linarith [(cov v).sum_cut (γ v * z v), (cov v).out_nonneg (γ v * z v)]
        _ = _ := one_mul _
    calc ∑ j : (∀ v, Σ i, (cov v).T i), ‖φ z‖ₑ * ‖𝒳 j z‖ₑ * ENNReal.ofReal (Ψ j z) *
          ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ
        = ‖φ z‖ₑ * (∑ j : (∀ v, Σ i, (cov v).T i), ‖𝒳 j z‖ₑ * ENNReal.ofReal (Ψ j z)) *
          ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          simp only [mul_assoc]
      _ ≤ ‖φ z‖ₑ * ENNReal.ofReal (∏ v, Λ v) * ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ := by
          gcongr
      _ = _ := by ring
  by_cases hR_int : Integrable (fun z ↦ (φ z * R z) • piKernel X .cut γ z)
  · have h_cells : Integrable fun z ↦ ∑ j, (φ z * 𝒳 j z * Ψ j z) • piKernel X .cut γ z :=
      integrable_finsetSum _ fun j _ ↦ h_cells_int j
    rw [funext h_split, integral_add h_cells hR_int,
      integral_finsetSum _ fun j _ ↦ h_cells_int j]
    calc _ ≤ ∑ j, ‖∫ z, (φ z * 𝒳 j z * Ψ j z) • piKernel X .cut γ z‖ₑ +
          ‖∫ z, (φ z * R z) • piKernel X .cut γ z‖ₑ :=
          (enorm_add_le _ _).trans (add_le_add (enorm_sum_le _ _) le_rfl)
      _ ≤ ∑ j, (∏ v, sepCost ((cov v).m (j v)) ((cov v).ν (j v)) ((cov v).lam (j v))
            ((cov v).sepP (j v)) ((cov v).sepQ (j v)) +
            ∫⁻ z, ‖φ z‖ₑ * ‖𝒳 j z‖ₑ * .ofReal (Ψ j z) *
              ‖piKernel X .full γ z - piKernel X .cut γ z‖ₑ) +
          ‖∫ z, (φ z * R z) • piKernel X .cut γ z‖ₑ := by
          gcongr with j
          exact (h_piece j).2
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (add_le_add h_main h_err) le_rfl
  · have h_not : ¬ Integrable (fun z ↦ φ z • piKernel X .cut γ z) := fun h ↦ hR_int (by
      have h_eq : (fun z ↦ (φ z * R z) • piKernel X .cut γ z) = fun z ↦ φ z • piKernel X .cut γ z -
          ∑ j, (φ z * 𝒳 j z * Ψ j z) • piKernel X .cut γ z :=
        funext fun z ↦ by rw [h_split z]; abel
      rw [h_eq]
      exact h.sub (integrable_finsetSum _ fun j _ ↦ h_cells_int j))
    rw [integral_undef h_not, eNorm_zero]
    positivity

/-- **The averaged Theorem C for the pairing kernel** `W♭(y) ⊗ W♭(γ⁻¹ y)^*`, with separated covers at
`γ⁻¹` (as `enorm_integral_pairKernel_cut_le_of_cellCover`). -/
theorem enorm_integral_pairKernel_cut_le_of_separatedCellCover {γ : ι → 𝔰.G₁} {ρ C Λ : ι → ℝ}
    (h_radius : ∀ v : ι, b ^ (6 * 𝔰.n + 2) ≤ ρ v)
    (cov : ∀ v, (X v).SeparatedCellCover (γ v)⁻¹ (ρ v) (C v) (Λ v))
    {φ : (ι → 𝔰.G₁) → ℂ} (hφ_meas : Measurable φ) (hφ_le : ∀ y : ι → 𝔰.G₁, ‖φ y‖ ≤ 1)
    (hφ_inv : ∀ s y : ι → 𝔰.G₁, (∀ v : ι, s v ∈ besselFixer) → φ (s * y) = φ y)
    (hφ_box : ∀ y : ι → 𝔰.G₁, φ y • pairKernel X .cut γ y ≠ 0 → ∀ v : ι, y v ∈ frameBox (ρ v)) :
    ‖∫ y : ι → 𝔰.G₁, φ y • pairKernel X .cut γ y‖ₑ ≤
      .ofReal √(∏ v, C v) +
        .ofReal (∏ v, Λ v) *
          (∫⁻ y : ι → 𝔰.G₁, ‖φ y‖ₑ * ‖pairKernel X .full γ y - pairKernel X .cut γ y‖ₑ) +
      ‖∫ y, (φ y * outerWeight (fun v ↦ (cov v).out) γ⁻¹ y) • pairKernel X .cut γ y‖ₑ := by
  let T := adjointIsometry ((v : ι) → (X v).Index)
  have h_kernel (σ : FullOrCut) (y : ι → 𝔰.G₁) : pairKernel X σ γ y = T (piKernel X σ γ⁻¹ y) := by
    ext
    simp [T, adjointIsometry, pairKernel, piKernel]
    exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
  have h_adjoint (c : (ι → 𝔰.G₁) → ℂ) (y : ι → 𝔰.G₁) :
      c y • pairKernel X .cut γ y = T (conj (c y) • piKernel X .cut γ⁻¹ y) := by
    ext; simp [h_kernel, T, adjointIsometry]
  have h_bound := enorm_integral_piKernel_cut_le_of_separatedCellCover X (γ := γ⁻¹)
    (φ := fun y ↦ conj (φ y)) h_radius cov (Complex.continuous_conj.measurable.comp hφ_meas)
    (by simpa using hφ_le) (fun s y hs ↦ by rw [hφ_inv s y hs])
    fun y hy ↦ hφ_box y (by rwa [h_adjoint φ, _root_.map_ne_zero_iff T T.injective])
  have h_rem : ‖∫ y, (φ y * outerWeight (fun v ↦ (cov v).out) γ⁻¹ y) • pairKernel X .cut γ y‖ₑ =
      ‖∫ y, (conj (φ y) * outerWeight (fun v ↦ (cov v).out) γ⁻¹ y) •
        piKernel X .cut γ⁻¹ y‖ₑ := by
    simp only [h_adjoint (fun y ↦ φ y * outerWeight (fun v ↦ (cov v).out) γ⁻¹ y)]
    rw [T.integral_comp_comm, T.eNorm_map]
    simp
  simp only [h_adjoint φ]
  rw [T.integral_comp_comm, T.eNorm_map, h_rem]
  simpa only [h_kernel, ← map_sub, T.eNorm_map, RCLike.eNorm_conj] using h_bound

/-! ### Theorem B″ from Theorem A -/

section TheoremB

variable (X : BesselSystem 𝔰 b f)

/-- **Theorem B″ for one class, from the column bound**
(`isSeparatedCellBound_of_columns`): the column bound of Theorem A for `F = ψ W` at the section, with
capture where `χ (t x z) ≠ 0` and a separation of `χ`, gives a separated class with `m = μ[|𝔅]` and
`ν = (μ 𝔅)⁻¹ K · 1_A ‖W‖² dvol`. The `L²` contraction is the one of
`New.BesselSystem.isCutCellBound_of_columns` (the weight is arbitrary there). -/
theorem isSeparatedCellBound_of_columns {ψ : C(𝔰.G₁, ℝ)} (hψ_inv : besselS.FixesLeft ψ)
    (hψ_le : ∀ g, |ψ g| ≤ 1) {γ s : 𝔰.G₁} {Z : 𝔰.FrameMatrix} (hs : s ∈ besselS)
    {t : 𝔰.FixerFactors → 𝔰.G₁} (ht_meas : Measurable t) (ht : ∀ x, t x ∈ besselFixer)
    (h_shift : ∀ x, γ * t x = s * (gramSection Z * 𝔰.fixerShift x))
    {ρ c : ℝ} {A : Set 𝔰.G₁} (hA : IsCompact A) {𝔅 : Set 𝔰.FixerFactors}
    (h𝔅0 : 𝔰.fixerMeasure c 𝔅 ≠ 0) (h𝔅top : 𝔰.fixerMeasure c 𝔅 ≠ ⊤) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h_bound : ∀ β : 𝔰.G₁ → ℂ, Measurable β → Integrable β → Function.support β ⊆ A →
      ∫⁻ x in 𝔅, ‖∫ y : 𝔰.G₁, β y • X.pieceFn ψ (gramSection Z * 𝔰.fixerShift x * y)‖ₑ ^ 2
        ∂𝔰.fixerMeasure c ≤ K * ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2)
    {χ : 𝔰.G₁ → ℂ} (hχ : Measurable χ) (hχ_bdd : ∃ C, ∀ z, ‖χ z‖ ≤ C) {Ξ : Type}
    [MeasurableSpace Ξ] {lam : Measure Ξ} [SigmaFinite lam] {p : Ξ → 𝔰.FixerFactors → ℂ}
    {q : Ξ → 𝔰.G₁ → ℂ} (hp : Measurable ↿p) (hq : Measurable ↿q) (hq_bdd : ∃ C, ∀ ξ z, ‖q ξ z‖ ≤ C)
    (hp_int : ∀ᵐ x ∂(𝔰.fixerMeasure c)[|𝔅], Integrable (fun ξ ↦ p ξ x) lam)
    (h_capture : ∀ᵐ x ∂(𝔰.fixerMeasure c)[|𝔅], ∀ z ∈ frameBox ρ,
      besselLength (γ * t x * z) ≤ ρ → ψ (γ * t x * z) ≠ 0 → χ (t x * z) ≠ 0 → z ∈ A)
    (h_sep : ∀ᵐ x ∂(𝔰.fixerMeasure c)[|𝔅], ∀ z ∈ A, χ (t x * z) = ∫ ξ, p ξ x * q ξ z ∂lam) :
    X.IsSeparatedCellBound ψ γ ρ χ A
      (((𝔰.fixerMeasure c 𝔅)⁻¹ * K) •
        volume.withDensity fun y : 𝔰.G₁ ↦ A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2)
      ((𝔰.fixerMeasure c)[|𝔅]) t lam p q :=
  .of_isCutCellBound (τ := ∅) (X.isCutCellBound_of_columns hψ_inv hψ_le hs ht_meas ht h_shift hA
    h𝔅0 h𝔅top hK h_bound (.of_forall fun _ _ _ _ _ h ↦ absurd h (Set.notMem_empty _)))
    hχ hχ_bdd hp hq hq_bdd hp_int h_capture h_sep

end TheoremB

/-! ### Separated covers with lift data (Theorems A and B″ on every class) -/

/-- **A separated cover with lift data**: the general-lift cover `New.BesselSystem.CellLiftCoverGen`
with orbit types replaced by signed classes (`χ`, `∑_k χ = 1` where the piece lives, `∑_k |χ| ≤ Λ`),
an outer piece `out` with no cell, and per class a separation `χ (t x z) = ∫ p ξ x q ξ z dλ` and
capture where `χ (t x z) ≠ 0`. The lift fields ((H-der), (H-box), weight domain, radii) are those of
`CellLiftCoverGen`, so Theorem A applies per class (`isSeparatedCellBound_of_lift`). -/
structure SepLiftCover (X : BesselSystem 𝔰 b f) (γ : 𝔰.G₁) (ρ Λ : ℝ) where
  /-- The cell pieces. -/
  ι : Type
  [fintype : Fintype ι]
  cut : ι → C(𝔰.G₁, ℝ)
  cut_nonneg (i : ι) (g : 𝔰.G₁) : 0 ≤ cut i g
  /-- The outer piece (remainder slot). -/
  out : C(𝔰.G₁, ℝ)
  out_nonneg (g : 𝔰.G₁) : 0 ≤ out g
  sum_cut (g : 𝔰.G₁) : out g + ∑ i, cut i g = 1
  cut_fixes (i : ι) : besselS.FixesLeft (cut i)
  /-- The classes of each piece and their signed weights. -/
  T : ι → Type
  [fintypeT (i : ι) : Fintype (T i)]
  χ : (Σ i, T i) → 𝔰.G₁ → ℂ
  measurable_χ (p : Σ i, T i) : Measurable (χ p)
  bounded_χ (p : Σ i, T i) : ∃ C, ∀ z, ‖χ p z‖ ≤ C
  sum_χ (i : ι) (z : 𝔰.G₁) : z ∈ frameBox ρ → besselLength (γ * z) ≤ ρ → cut i (γ * z) ≠ 0 →
    ∑ k, χ ⟨i, k⟩ z = 1
  Λ_nonneg : 0 ≤ Λ
  abs_χ (i : ι) (z : 𝔰.G₁) : ∑ k, ‖χ ⟨i, k⟩ z‖ ≤ Λ
  /-- The shift data. -/
  Z : (Σ i, T i) → 𝔰.FrameMatrix
  s : (Σ i, T i) → 𝔰.G₁
  s_mem (p : Σ i, T i) : s p ∈ besselS
  t : (Σ i, T i) → 𝔰.FixerFactors → 𝔰.G₁
  t_meas (p : Σ i, T i) : Measurable (t p)
  t_mem (p : Σ i, T i) (x : 𝔰.FixerFactors) : t p x ∈ besselFixer
  shift_eq (p : Σ i, T i) (x : 𝔰.FixerFactors) :
    γ * t p x = s p * (gramSection (Z p) * 𝔰.fixerShift x)
  /-- The fixer-factor set (the base `𝔅` of the class) and its measure. -/
  c : (Σ i, T i) → ℝ
  𝔅 : (Σ i, T i) → Set 𝔰.FixerFactors
  measurableSet_𝔅 (p : Σ i, T i) : MeasurableSet (𝔅 p)
  𝔅_ne_zero (p : Σ i, T i) : 𝔰.fixerMeasure (c p) (𝔅 p) ≠ 0
  𝔅_ne_top (p : Σ i, T i) : 𝔰.fixerMeasure (c p) (𝔅 p) ≠ ⊤
  /-- The weight domain. -/
  A : (Σ i, T i) → Set 𝔰.G₁
  isCompact_A (p : Σ i, T i) : IsCompact (A p)
  R_A : (Σ i, T i) → ℝ
  R : (Σ i, T i) → 𝔰.ConvolutionDerivIndex → ℝ
  R_pos (p : Σ i, T i) (l : 𝔰.ConvolutionDerivIndex) : 0 < R p l
  g₀ : (Σ i, T i) → 𝔰.G₁
  A_norm (p : Σ i, T i) (y : 𝔰.G₁) (hy : y ∈ A p) :
    ‖((g₀ p)⁻¹ * y : 𝔰.G₁).val.val‖ ≤ R_A p
  A_rad (p : Σ i, T i) (y : 𝔰.G₁) (hy : y ∈ A p) (l : 𝔰.ConvolutionDerivIndex) :
    ‖((g₀ p)⁻¹ * y)⁻¹.val l.1.1 l.2.2‖ * ‖((g₀ p)⁻¹ * y).val l.2.1 l.1.2‖ ≤ R p l ^ 2
  /-- The general lift (Theorem A). -/
  Lf : (Σ i, T i) → (𝔰.FrameCoord → ℝ) → 𝔰.FixerFactors → 𝔰.G₁
  Lf_meas (p : Σ i, T i) : Measurable ↿(Lf p)
  Lf_zero (p : Σ i, T i) (ω : 𝔰.FixerFactors) :
    Lf p 0 ω = gramSection (Z p) * 𝔰.fixerShift ω * g₀ p
  ε : (Σ i, T i) → 𝔰.FrameCoord → ℝ
  ε_pos (p : Σ i, T i) (d : 𝔰.FrameCoord) : 0 < ε p d
  ε_le (p : Σ i, T i) (d : 𝔰.FrameCoord) : ε p d ≤ 1
  𝔵 : (Σ i, T i) → 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ
  nbhd : (Σ i, T i) → Set (𝔰.FrameCoord → ℝ)
  isOpen_nbhd (p : Σ i, T i) : IsOpen (nbhd p)
  box_subset (p : Σ i, T i) : Set.Icc 0 (ε p) ⊆ nbhd p
  der (p : Σ i, T i) : ∀ ω ∈ 𝔅 p, ∀ d x t', Function.update x d t' ∈ nbhd p →
    ∃ A' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
      HasDerivAt (fun s' : ℝ ↦ ((Lf p (Function.update x d s') ω : 𝔰.G₁) :
        Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
        ((Lf p (Function.update x d t') ω : 𝔰.G₁) * A') t' ∧
      ∀ d' c', ‖A' d' c'‖ ≤ 𝔵 p d d' c'
  𝔳 : (Σ i, T i) → ℝ≥0∞
  𝔳_ne_top (p : Σ i, T i) : 𝔳 p ≠ ⊤
  box (p : Σ i, T i) : ∀ w : 𝔰.G₁ → ℝ≥0∞, Measurable w → besselS.FixesLeft w →
    ∫⁻ x in Set.Icc 0 (ε p), ∫⁻ ω in 𝔅 p, w (Lf p x ω) ∂𝔰.fixerMeasure (c p) ≤
      𝔳 p * ∫⁻ g, w g ∂besselQuotMeasure
  /-- The separation of each class. -/
  Ξ : (Σ i, T i) → Type
  [measurableSpaceΞ (p : Σ i, T i) : MeasurableSpace (Ξ p)]
  lam : (p : Σ i, T i) → Measure (Ξ p)
  [sigmaFinite_lam (p : Σ i, T i) : SigmaFinite (lam p)]
  sepP : (p : Σ i, T i) → Ξ p → 𝔰.FixerFactors → ℂ
  sepQ : (p : Σ i, T i) → Ξ p → 𝔰.G₁ → ℂ
  measurable_sepP (p : Σ i, T i) : Measurable ↿(sepP p)
  measurable_sepQ (p : Σ i, T i) : Measurable ↿(sepQ p)
  bounded_sepQ (p : Σ i, T i) : ∃ C, ∀ ξ z, ‖sepQ p ξ z‖ ≤ C
  integrable_sepP (p : Σ i, T i) :
    ∀ᵐ x ∂(𝔰.fixerMeasure (c p))[|𝔅 p], Integrable (fun ξ ↦ sepP p ξ x) (lam p)
  /-- (capture) where the class weight lives. -/
  capture (p : Σ i, T i) : ∀ᵐ x ∂(𝔰.fixerMeasure (c p))[|𝔅 p], ∀ z ∈ frameBox ρ,
    besselLength (γ * t p x * z) ≤ ρ → cut p.1 (γ * t p x * z) ≠ 0 → χ p (t p x * z) ≠ 0 →
      z ∈ A p
  /-- (separation) -/
  sep (p : Σ i, T i) : ∀ᵐ x ∂(𝔰.fixerMeasure (c p))[|𝔅 p], ∀ z ∈ A p,
    χ p (t p x * z) = ∫ ξ, sepP p ξ x * sepQ p ξ z ∂lam p

attribute [instance] SepLiftCover.fintype SepLiftCover.fintypeT SepLiftCover.measurableSpaceΞ
  SepLiftCover.sigmaFinite_lam

namespace SepLiftCover

variable {X : BesselSystem 𝔰 b f} {γ : 𝔰.G₁} {ρ Λ : ℝ} (cv : X.SepLiftCover γ ρ Λ)

lemma cut_abs_le_one (i : cv.ι) (g : 𝔰.G₁) : |cv.cut i g| ≤ 1 := by
  rw [abs_of_nonneg (cv.cut_nonneg i g)]
  have h := cv.sum_cut g
  have := Finset.single_le_sum (fun j _ ↦ cv.cut_nonneg j g) (Finset.mem_univ i)
  linarith [cv.out_nonneg g]

/-- The bounding measure of Theorem B″ for the class `p` (as `CellLiftCoverGen.measB`). -/
def measB (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞)
    (p : Σ i, cv.T i) : Measure 𝔰.G₁ :=
  ((𝔰.fixerMeasure (cv.c p) (cv.𝔅 p))⁻¹ *
      liftConst (cv.𝔳 p) (cv.ε p) (cv.R p) (cv.𝔵 p) (B p) (𝔇 p)) •
    volume.withDensity fun y : 𝔰.G₁ ↦ (cv.A p).indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2

/-- The total constant `(∑_classes cost)²` (Theorem B″ costs, `sepCost`). -/
def massSq (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ p, sepCost ((𝔰.fixerMeasure (cv.c p))[|cv.𝔅 p]) (cv.measB B 𝔇 p) (cv.lam p) (cv.sepP p)
    (cv.sepQ p)) ^ 2

/-- The bounding measure of the class `p` with the letter part replaced by its (LB) bound with the
explicit constant (`New.RealPlace.LetterData.const`). -/
def reducedMeasB (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞)
    (L : ∀ p, RealPlace.LetterData ρ (cv.R_A p) (cv.R p) (cv.𝔵 p)) (p : Σ i, cv.T i) :
    Measure 𝔰.G₁ :=
  ((𝔰.fixerMeasure (cv.c p) (cv.𝔅 p))⁻¹ *
      (cv.𝔳 p * ENNReal.ofReal ((L p).const (cv.ε p) (B p)) * 𝔇 p)) •
    volume.withDensity fun y : 𝔰.G₁ ↦ (cv.A p).indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2

/-- The reduced Theorem B″ constant: the costs with the reduced class measures. -/
def reducedMassSq (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞)
    (L : ∀ p, RealPlace.LetterData ρ (cv.R_A p) (cv.R p) (cv.𝔵 p)) : ℝ≥0∞ :=
  (∑ p, sepCost ((𝔰.fixerMeasure (cv.c p))[|cv.𝔅 p]) (cv.reducedMeasB B 𝔇 L p) (cv.lam p)
    (cv.sepP p) (cv.sepQ p)) ^ 2

lemma measB_le_reducedMeasB (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞)
    (L : ∀ p, RealPlace.LetterData ρ (cv.R_A p) (cv.R p) (cv.𝔵 p)) (p : Σ i, cv.T i) :
    cv.measB B 𝔇 p ≤ cv.reducedMeasB B 𝔇 L p := by
  refine Measure.le_iff'.2 fun s ↦ ?_
  simp only [measB, reducedMeasB, Measure.smul_apply, smul_eq_mul]
  gcongr
  exact (L p).liftConst_le (B p) (cv.ε_pos p)

lemma sepCost_mono_measure {X' Y Ξ' : Type*} [MeasurableSpace X'] [MeasurableSpace Y]
    [MeasurableSpace Ξ'] (m : Measure X') {n n' : Measure Y} (h : n ≤ n') (lam : Measure Ξ')
    (p : Ξ' → X' → ℂ) (q : Ξ' → Y → ℂ) : sepCost m n lam p q ≤ sepCost m n' lam p q := by
  refine lintegral_mono fun ξ ↦ ?_
  gcongr

/-- **The letter part discharged on the separated layer**: the Theorem B″ constant is at most the
reduced one. -/
theorem massSq_le_reducedMassSq (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ)
    (𝔇 : (Σ i, cv.T i) → ℝ≥0∞) (L : ∀ p, RealPlace.LetterData ρ (cv.R_A p) (cv.R p) (cv.𝔵 p)) :
    cv.massSq B 𝔇 ≤ cv.reducedMassSq B 𝔇 L := by
  unfold massSq reducedMassSq
  gcongr with p
  exact sepCost_mono_measure _ (cv.measB_le_reducedMeasB B 𝔇 L p) _ _ _

/-- **Theorems A and B″ on every class**: Theorem A (`lintegral_lift_integral_le_gen`) through
`isCutCellBound_of_lift_translate` (with the empty orbit type, so only its `L²` contraction is used),
then the separated class. -/
def toSeparatedCellCover (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞)
    (h𝔇 : ∀ p, 𝔇 p ≠ ⊤)
    (hS : ∀ p, HasSchurBoundPerLetterOn (cv.R_A p) (X.pieceFn (cv.cut p.1)) X.rep (B p) (𝔇 p))
    {C : ℝ} (hC : cv.massSq B 𝔇 ≤ ENNReal.ofReal C) : X.SeparatedCellCover γ ρ C Λ where
  ι := cv.ι
  cut := cv.cut
  cut_nonneg := cv.cut_nonneg
  out := cv.out
  out_nonneg := cv.out_nonneg
  sum_cut := cv.sum_cut
  T := cv.T
  χ := cv.χ
  sum_χ := cv.sum_χ
  Λ_nonneg := cv.Λ_nonneg
  abs_χ := cv.abs_χ
  A := cv.A
  ν := cv.measB B 𝔇
  m p := (𝔰.fixerMeasure (cv.c p))[|cv.𝔅 p]
  t := cv.t
  Ξ := cv.Ξ
  lam := cv.lam
  sepP := cv.sepP
  sepQ := cv.sepQ
  bound p := .of_isCutCellBound (τ := ∅)
    (X.isCutCellBound_of_lift_translate (cv.cut_fixes p.1) (cv.cut_abs_le_one p.1)
      (cv.s_mem p) (cv.t_meas p) (cv.t_mem p) (cv.shift_eq p) (cv.isCompact_A p)
      (cv.measurableSet_𝔅 p) (cv.𝔅_ne_zero p) (cv.𝔅_ne_top p) (h𝔇 p) (hS p) (cv.g₀ p)
      (cv.Lf_meas p) (cv.Lf_zero p) (cv.ε_pos p) (cv.ε_le p) (cv.isOpen_nbhd p)
      (cv.box_subset p) (cv.der p) (cv.𝔳_ne_top p) (cv.box p) (cv.R_pos p) (cv.A_norm p)
      (cv.A_rad p) (.of_forall fun _ _ _ _ _ h ↦ absurd h (Set.notMem_empty _)))
    (cv.measurable_χ p) (cv.bounded_χ p) (cv.measurable_sepP p) (cv.measurable_sepQ p)
    (cv.bounded_sepQ p) (cv.integrable_sepP p) (cv.capture p) (cv.sep p)
  mass_le := hC

end SepLiftCover

/-! ### Sanity check: general-lift cell covers are separated covers with lift data -/

end BesselSystem

/-! ### At the filling -/

namespace Filling

open RealPlace

variable {𝔰 : Shape}

variable {E : Type} [Field E] [CMType E] (S : Filling E 𝔰)

/-- **Separated covers at the filling** with constants `C`, `Λ_abs = Λ` and outer pieces `O`: at every
infinite place, every `γ` with `0 < gramDiscReal` and every `y` with `y`, `γ⁻¹ y` in the boxes, a
separated cover of the kernel at `γ` with outer piece `O v γ`. -/
def HasSeparatedCellCovers (C Λ : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ)
    (O : NumberField.InfinitePlace E → 𝔰.G₁ → C(𝔰.G₁, ℝ)) : Prop :=
  ∀ (v : NumberField.InfinitePlace E) {γ y : 𝔰.G₁}, 0 < gramDiscReal (realFrameGram γ) →
    y ∈ frameBox S.frameBoxRadius → γ⁻¹ * y ∈ frameBox S.frameBoxRadius →
    ∃ cov : (S.besselSystem v).SeparatedCellCover γ S.frameBoxRadius (C v γ) (Λ v γ),
      cov.out = O v γ

/-- **The averaged one-pairing bound** (the consumer form of the averaged Theorem C): as
`HasOpenCellPairing`, with the error term multiplied by `∏_v Λ_v` and the remainder term of the outer
pieces `O`. -/
def HasOpenCellPairingAvg (pairingSq Λ : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ)
    (O : NumberField.InfinitePlace E → 𝔰.G₁ → C(𝔰.G₁, ℝ)) : Prop :=
  ∀ {γ y' : NumberField.InfinitePlace E → 𝔰.G₁},
    (∀ v, 0 < gramDiscReal (realFrameGram (γ v))) →
    (∀ v, y' v ∈ frameBox S.frameBoxRadius) → (∀ v, (γ v)⁻¹ * y' v ∈ frameBox S.frameBoxRadius) →
    ∀ {φ : (NumberField.InfinitePlace E → 𝔰.G₁) → ℂ}, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
    (∀ s y : NumberField.InfinitePlace E → 𝔰.G₁, (∀ v, s v ∈ besselFixer) → φ (s * y) = φ y) →
    (∀ y, φ y • BesselSystem.pairKernel S.besselSystem .cut γ y ≠ 0 →
      ∀ v, y v ∈ frameBox S.frameBoxRadius) →
    ‖∫ y, φ y • BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ ≤
      .ofReal √(∏ v, pairingSq v (γ v)) +
        .ofReal (∏ v, Λ v (γ v)) * (∫⁻ y, ‖φ y‖ₑ * ‖BesselSystem.pairKernel S.besselSystem .full γ y -
          BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ) +
      ‖∫ y, (φ y * BesselSystem.outerWeight (fun v ↦ O v (γ v)) γ⁻¹ y) •
        BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ

/-- **The averaged Theorem C at the filling**: separated covers give the averaged pairing bound, with
the constants at `γ⁻¹`. -/
theorem HasSeparatedCellCovers.hasOpenCellPairingAvg {C Λ : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ}
    {O : NumberField.InfinitePlace E → 𝔰.G₁ → C(𝔰.G₁, ℝ)} (h : S.HasSeparatedCellCovers C Λ O) :
    S.HasOpenCellPairingAvg (fun v γ ↦ C v γ⁻¹) (fun v γ ↦ Λ v γ⁻¹) (fun v γ ↦ O v γ⁻¹) := by
  intro γ y h_disc hy hγy φ hφ_meas hφ_le hφ_inv hφ_box
  classical
  have hcov (v : NumberField.InfinitePlace E) :=
    h v (γ := (γ v)⁻¹) (y := (γ v)⁻¹ * y v)
      (by rw [gramDiscReal_realFrameGram_inv]; exact h_disc v) (hγy v) (by simpa using hy v)
  let cov (v : NumberField.InfinitePlace E) := (hcov v).choose
  have h_out (v : NumberField.InfinitePlace E) : (cov v).out = O v (γ v)⁻¹ := (hcov v).choose_spec
  have h_bound := BesselSystem.enorm_integral_pairKernel_cut_le_of_separatedCellCover
    S.besselSystem (fun _ ↦ S.pow_le_frameBoxRadius) cov hφ_meas hφ_le hφ_inv hφ_box
  simp only [h_out] at h_bound
  exact h_bound

end Filling

/-! ### The restated slice-mass hypothesis -/

namespace Strip34

open Data RealPlace

/-- **The slice-mass hypothesis against the separated layer**: at every datum of the profile
`strip34`, every place, every `γ` with `0 < 𝗀` and `y`, `γ⁻¹ y` in the boxes, there is a separated
cover with lift data (`New.BesselSystem.SepLiftCover`: signed box-indexed classes with `Λ_abs ≤ Λ`,
the outer piece `O`, Theorem A data per class, separation and capture per class) by `κ`-admissible
pieces, whose total Theorem B″ constant `(∑_classes cost)²` with the Theorem A constants of `κ` is at
most the `n³` constant `pairingBoundSq₃`. `Λ` and `O` are parameters, not existential: the consumer
must absorb `∏_v Λ_v` (`b^{k³f}`) and bound the outer remainder. On paper this is the mass argument (Theorem 4.3̂,
classes `(Λ, σ)`, `Λ_abs ≤ (4e)^{m̂}`; Theorem B″). -/
def SliceMassAvgHypothesis (κ : SchurConstants)
    (Λ : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ)
    (O : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ →
      C(D.shape.G₁, ℝ)) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    ∀ (v : NumberField.InfinitePlace D.E) {γ y : D.shape.G₁},
      0 < RealPlace.gramDiscReal (realFrameGram γ) →
      y ∈ frameBox D.filling.frameBoxRadius → γ⁻¹ * y ∈ frameBox D.filling.frameBoxRadius →
      ∃ cv : (D.filling.besselSystem v).SepLiftCover γ D.filling.frameBoxRadius (Λ P D v γ),
        cv.out = O P D v γ ∧ (∀ p, κ.piece P D v (cv.cut p.1) (cv.R_A p)) ∧
        ∃ L : ∀ p, RealPlace.LetterData D.filling.frameBoxRadius (cv.R_A p) (cv.R p) (cv.𝔵 p),
          cv.reducedMassSq (fun p ↦ κ.B P D v (cv.cut p.1) (cv.R_A p))
              (fun p ↦ κ.𝔇 P D v (cv.cut p.1) (cv.R_A p)) L ≤
            ENNReal.ofReal (pairingBoundSq₃ γ (D.filling.besselSystem v).deg
              D.filling.frameBoxRadius (Fintype.card (D.filling.besselSystem v).Index))

/-- The separated-cover hypothesis at `strip34`, with constant `pairingBoundSq₃`. -/
def SeparatedCoverHypothesis
    (Λ : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ)
    (O : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ →
      C(D.shape.G₁, ℝ)) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    D.filling.HasSeparatedCellCovers (fun v γ ↦ pairingBoundSq₃ γ (D.filling.besselSystem v).deg
      D.filling.frameBoxRadius (Fintype.card (D.filling.besselSystem v).Index)) (Λ P D) (O P D)

/-- **The averaged Theorem C at `strip34`**: separated covers give the averaged pairing bound with the
`n³` constant, `Λ` and the outer pieces at `γ⁻¹`. -/
theorem openCellAvg_of {Λ O} (h : SeparatedCoverHypothesis Λ O) (P : Parameters) (D : Data P)
    (hD : D.profile = .strip34) :
    D.filling.HasOpenCellPairingAvg (fun v γ ↦ pairingBoundSq₃ γ (D.filling.besselSystem v).deg
        D.filling.frameBoxRadius (Fintype.card (D.filling.besselSystem v).Index))
      (fun v γ ↦ Λ P D v γ⁻¹) (fun v γ ↦ O P D v γ⁻¹) := by
  intro γ y h1 h2 h3 φ a b c d
  have := Filling.HasSeparatedCellCovers.hasOpenCellPairingAvg _ (h P D hD) h1 h2 h3 a b c d
  simpa only [Filling.pairingBoundSq₃_inv] using this

/-! ### The averaged bundle -/

/-- **The bound on `Λ_abs`**: `0 ≤ Λ_v ≤ b ^ (k²)` at every place. On paper
`Λ_abs ≤ (4e)^{m̂}`, and `(4e)^{m̂} ≤ b ^ (k²)` as `b ≥ 1000` and
`m̂ ≤ k²`. The ledger absorbs `∏_v Λ_v ≤ b ^ (k² f)` into the slack `b ^ (k³ f)` of the cut error
(`New.Filling.IsNear.two_mul_pow_mul_inv_pow_le_orbitBound`). -/
def LamBoundHypothesis
    (Λ : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    ∀ (v : NumberField.InfinitePlace D.E) (g : D.shape.G₁),
      0 ≤ Λ P D v g ∧ Λ P D v g ≤ D.filling.b ^ (D.shape.k ^ 2)

/-- **The outer-tail input**: the remainder term of the averaged Theorem C (outer pieces `O` at
`γ⁻¹`) is at most half of the `n³` pairing constant. On paper this is the `SchurLeOn` tail bound for
the outer piece with the tail-aware constants `κ⋆ᵗ`; the passage
from `SchurLeOn` to this pairing-level bound is not formalised. -/
def OuterTailHypothesis
    (O : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ →
      C(D.shape.G₁, ℝ)) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    D.filling.HasRemainderBound (fun v γ ↦ pairingBoundSq₃ γ (D.filling.besselSystem v).deg
        D.filling.frameBoxRadius (Fintype.card (D.filling.besselSystem v).Index))
      (fun γ y ↦ BesselSystem.outerWeight (fun v ↦ O P D v (γ v)⁻¹) γ⁻¹ y)

lemma outerTailHypothesis_zero : OuterTailHypothesis (fun _ _ _ _ ↦ 0) := by
  intro P D hD γ y _ _ _ φ _ _ _ _
  simp [BesselSystem.outerWeight]

end Strip34

end New
