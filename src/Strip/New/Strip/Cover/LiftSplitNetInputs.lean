module

public import Strip.New.Strip.Cover.LiftSplitNet
public import Strip.New.Strip.Cover.TubeSlice

set_option autoImplicit false

/-! # Inputs of `split_of_loewnerNet`

* **hKA, option (b)** (`hKA_of_fixer_slice`): if every `y ∈ A` lies in a σ-level tube and in
  `frameBox ρ₁`, and is a fixer translate `y = f z` of a slice point `z ∈ sliceFix γ r₀`, then
  `det dualGram y ≤ exp K` with `K = log (max 1 (C_{ρ₁}·B·T⁶(r₀+1)^{63ϱ+43}))`.
* **card_le** (`exists_loewnerNet_slack`): at `K = log x` with `1 ≤ x ≤ T⁶ρ^{eK}` and
  `ϱ + ϱ² + 2ϱ·eK ≤ 192n²`, `exists_loewnerNet` gives a net of size `≤ T^{3928n}ρ^{192n²}`
  (ϱ!, `(⌊K/η⌋+2)^ϱ` and `(128ϱ/7)^{ϱ(ϱ−1)}` absorbed into ρ via `1000n² ≤ ρ`).
* **Both together** (`netInputs_of_fixer_slice`): with `1 ≤ ρ₁ ≤ ρ`, `r₀+1 ≤ ρ` and the Levi ball
  bound `B ≤ ρ^{eL}`, `eL ≤ 26ϱ+145`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-- **card_le in slack form** from `exists_loewnerNet`. -/
theorem exists_loewnerNet_slack (hT : 1 ≤ T D γ) {x : ℝ} (hx1 : 1 ≤ x) {eK : ℕ}
    (hx : x ≤ T D γ ^ 6 * ρ D ^ eK)
    (hfit : D.shape.ϱ + D.shape.ϱ ^ 2 + 2 * D.shape.ϱ * eK ≤ 192 * n D ^ 2) :
    ∃ N : Finset Mϱ, LoewnerNet D.shape.ϱ (Real.log x) N ∧
      (N.card : ℝ) ≤ T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2) := by
  set m := D.shape.ϱ with hm
  have hK0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨N, hN, hc⟩ := exists_loewnerNet m hK0
  refine ⟨N, hN, hc.trans ?_⟩
  have hρ := one_le_ρ D
  have hnρ := n_sq_le_ρ (D := D)
  have hn : (n D : ℝ) = (m : ℝ) + 1 := by rw [n_eq]; push_cast; rfl
  rw [hn] at hnρ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h5 : 5 * (m : ℝ) ≤ ρ D := by nlinarith
  have h128 : 128 * (m : ℝ) / 7 ≤ ρ D := by nlinarith
  have hη := loewnerEta_ge
  have hfl : ((⌊Real.log x / loewnerEta⌋₊ : ℕ) : ℝ) + 2 ≤ 5 * x := by
    have h0 : 0 ≤ Real.log x / loewnerEta := div_nonneg hK0 loewnerEta_pos.le
    have a := Nat.floor_le h0
    have b : Real.log x / loewnerEta ≤ Real.log x / (1 / 4) :=
      div_le_div_of_nonneg_left hK0 (by norm_num) hη
    have c := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
    have e : Real.log x / (1 / 4) = 4 * Real.log x := by ring
    linarith
  have hexp : Real.exp (((m - 1 : ℕ) : ℝ) * Real.log x) ≤ x ^ m := by
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
    exact pow_le_pow_right₀ hx1 (Nat.sub_le m 1)
  have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hmm : m * (m - 1) ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hp128 : (128 * (m : ℝ) / 7) ^ (m * (m - 1)) ≤ ρ D ^ (m ^ 2) :=
    (pow_le_pow_left₀ (by positivity) h128 _).trans (pow_le_pow_right₀ hρ hmm)
  have hT0 : (0 : ℝ) ≤ T D γ := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  calc (m.factorial : ℝ) * ((⌊Real.log x / loewnerEta⌋₊ : ℝ) + 2) ^ m *
        (128 * m / 7 : ℝ) ^ (m * (m - 1)) * Real.exp ((m - 1 : ℕ) * Real.log x)
      ≤ (m : ℝ) ^ m * (5 * x) ^ m * ρ D ^ (m ^ 2) * x ^ m := by gcongr
    _ = (5 * (m : ℝ)) ^ m * ρ D ^ (m ^ 2) * x ^ (2 * m) := by ring
    _ ≤ ρ D ^ m * ρ D ^ (m ^ 2) * (T D γ ^ 6 * ρ D ^ eK) ^ (2 * m) := by gcongr
    _ = T D γ ^ (12 * m) * ρ D ^ (m + m ^ 2 + 2 * m * eK) := by ring
    _ ≤ T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2) := by
        have e1 : 12 * m ≤ 3928 * n D := by rw [n_eq]; omega
        exact mul_le_mul (pow_le_pow_right₀ hT e1) (pow_le_pow_right₀ hρ hfit)
          (by positivity) (by positivity)

/-! ### The capture-shaped tube -/

section TubeCap

open ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

/-- **`tubeCap`**: the closure of `base⁻¹ · Ω`, the base being `{(t x)⁻¹ : x ∈ 𝔅}`. -/
def tubeCap (t : X → D.shape.G₁) (𝔅 : Set X) (Ω : Set D.shape.G₁) : Set D.shape.G₁ :=
  closure (Set.image2 (· * ·) ((fun x ↦ (t x)⁻¹) '' 𝔅) Ω)

/-- **`tube_of_tubeCap`**: the capture holds for `tubeCap` (conditioned measure). -/
theorem tube_of_tubeCap {μ : MeasureTheory.Measure X} {𝔅 : Set X}
    (h𝔅 : MeasurableSet 𝔅) (t : X → D.shape.G₁) (Ω : Set D.shape.G₁) :
    ∀ᵐ x ∂μ[|𝔅], ∀ z, t x * z ∈ Ω → z ∈ tubeCap t 𝔅 Ω := by
  have h := tube_of_capture (μ := μ) h𝔅 t (Ω := Ω) (Kt := Ω)
    (Bf := (fun x ↦ (t x)⁻¹) '' 𝔅) subset_rfl (fun x hx ↦ ⟨x, hx, rfl⟩)
  have h' := MeasureTheory.Measure.ae_smul_measure h (μ 𝔅)⁻¹
  filter_upwards [h'] with x hx z hz using subset_closure (hx z hz)

/-- A `det dualGram` bound on `base⁻¹ · Ω` passes to `tubeCap`. -/
theorem det_dualGram_le_tubeCap {t : X → D.shape.G₁} {𝔅 : Set X} {Ω : Set D.shape.G₁} {c : ℝ}
    (h : ∀ x ∈ 𝔅, ∀ z ∈ Ω, (dualGram ((t x)⁻¹ * z)).det.re ≤ c) :
    ∀ y ∈ tubeCap t 𝔅 Ω, (dualGram y).det.re ≤ c := by
  have hcl : IsClosed {y : D.shape.G₁ | (dualGram y).det.re ≤ c} :=
    isClosed_le (Complex.continuous_re.comp continuous_dualGram.matrix_det) continuous_const
  refine fun y hy ↦ closure_minimal ?_ hcl hy
  rintro _ ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩
  exact h x hx z hz

end TubeCap

/-! ### The tubeCap net at `eK = 81ϱ+53` (`det_dualGram_le_of_base_slice_num`) -/

variable {v : NumberField.InfinitePlace D.E}

end New.Strip34.Cover
