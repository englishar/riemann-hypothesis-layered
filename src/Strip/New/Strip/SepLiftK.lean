module

public import Strip.New.Strip.SepLiftClasses

set_option autoImplicit false

/-! # The scalar-`K` separated layer (option (a), parallel structures)

* `HBound X ψ Z c 𝔅 A K`: Theorem A's operator bound `T_A : L²(A) → L²(𝔅, μ_c)`, `‖T_A‖² ≤ K`.
* `hBound_of_lift_translate`: the existing proof (`lintegral_lift_integral_le_gen`, translate by
  `g₀`) as a standalone `HBound` with `K = liftConst`.
* **`SepLiftCoverK`**: `SepLiftCover` with the chart (Lf, ε, 𝔵, R, 𝔳, …) replaced by a constant
  `Kc p B 𝔇` and the bound `hbound` for every admissible Schur datum.
* `SepLiftCoverK.toSeparatedCellCover` via `isSeparatedCellBound_of_columns`.
* **`SepLiftCover.toK`**: the one-line adapter from the chart form.
* `SliceMassAvgHypothesisK`, `separatedCoverHypothesis_of_K`, `sliceMassAvgK_of_sliceMassAvg`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ProbabilityTheory Measure

namespace New

open Matrix.Norms.L2Operator

namespace BesselSystem

open RealPlace AvgC

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- Theorem A's operator bound with constant `K`. -/
def HBound (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ)) (Z : 𝔰.FrameMatrix) (c : ℝ)
    (𝔅 : Set 𝔰.FixerFactors) (A : Set 𝔰.G₁) (K : ℝ≥0∞) : Prop :=
  ∀ β : 𝔰.G₁ → ℂ, Measurable β → Integrable β → Function.support β ⊆ A →
    ∫⁻ x in 𝔅, ‖∫ y : 𝔰.G₁, β y • X.pieceFn ψ (gramSection Z * 𝔰.fixerShift x * y)‖ₑ ^ 2
      ∂𝔰.fixerMeasure c ≤ K * ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2

/-- **Theorem A as an `HBound`** (the body of `isCutCellBound_of_lift_translate`). -/
theorem hBound_of_lift_translate (X : BesselSystem 𝔰 b f) {ψ : C(𝔰.G₁, ℝ)} {Z : 𝔰.FrameMatrix}
    {c : ℝ} {A : Set 𝔰.G₁} {𝔅 : Set 𝔰.FixerFactors} (h𝔅 : MeasurableSet 𝔅)
    {R_A : ℝ} {B : 𝔰.EntryIndex → ℝ} {𝔇 : ℝ≥0∞}
    (hS : HasSchurBoundPerLetterOn R_A (X.pieceFn ψ) X.rep B 𝔇) (g₀ : 𝔰.G₁)
    {Lf : (𝔰.FrameCoord → ℝ) → 𝔰.FixerFactors → 𝔰.G₁} (hLf : Measurable ↿Lf)
    (hLf_zero : ∀ ω, Lf 0 ω = gramSection Z * 𝔰.fixerShift ω * g₀)
    {ε : 𝔰.FrameCoord → ℝ} (hε : ∀ d, 0 < ε d) (hε_le : ∀ d, ε d ≤ 1)
    {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {U' : Set (𝔰.FrameCoord → ℝ)} (hU' : IsOpen U') (h_box_sub : Set.Icc 0 ε ⊆ U')
    (h_der : ∀ ω ∈ 𝔅, ∀ d x t', Function.update x d t' ∈ U' →
      ∃ A' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ,
        HasDerivAt (fun s' : ℝ ↦ ((Lf (Function.update x d s') ω : 𝔰.G₁) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          ((Lf (Function.update x d t') ω : 𝔰.G₁) * A') t' ∧ ∀ d' c', ‖A' d' c'‖ ≤ 𝔵 d d' c')
    {𝔳 : ℝ≥0∞} (h_box : ∀ w : 𝔰.G₁ → ℝ≥0∞, Measurable w → besselS.FixesLeft w →
      ∫⁻ x in Set.Icc 0 ε, ∫⁻ ω in 𝔅, w (Lf x ω) ∂𝔰.fixerMeasure c ≤
        𝔳 * ∫⁻ g, w g ∂besselQuotMeasure)
    {R : 𝔰.ConvolutionDerivIndex → ℝ} (hR : ∀ l, 0 < R l)
    (hA_norm : ∀ y ∈ A, ‖((g₀⁻¹ * y : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ R_A)
    (hA_rad : ∀ y ∈ A, ∀ l : 𝔰.ConvolutionDerivIndex,
      ‖(g₀⁻¹ * y)⁻¹.val l.1.1 l.2.2‖ * ‖(g₀⁻¹ * y).val l.2.1 l.1.2‖ ≤ R l ^ 2) :
    X.HBound ψ Z c 𝔅 A (liftConst 𝔳 ε R 𝔵 B 𝔇) := by
  intro β hβ hβ_int hβ_supp
  set β' : 𝔰.G₁ → ℂ := fun y ↦ β (g₀ * y)
  have hβ' : Measurable β' := hβ.comp (measurable_const_mul g₀)
  have hβ'_int : Integrable β' := hβ_int.comp_mul_left g₀
  have hsupp : ∀ y, β' y ≠ 0 → g₀ * y ∈ A := fun y hy ↦ hβ_supp hy
  have hinv : ∀ y, g₀⁻¹ * (g₀ * y) = y := fun y ↦ by group
  have := lintegral_lift_integral_le_gen hS hLf hε hε_le h𝔅 hU' h_box_sub h_der h_box hR hβ'
    hβ'_int (fun y hy ↦ by simpa [hinv] using hA_norm _ (hsupp y hy))
    (fun y hy ↦ by simpa [hinv] using hA_rad _ (hsupp y hy))
  simp_rw [hLf_zero] at this
  have e1 : ∀ ω, ∫ y : 𝔰.G₁, β' y • X.pieceFn ψ (gramSection Z * 𝔰.fixerShift ω * g₀ * y) =
      ∫ y : 𝔰.G₁, β y • X.pieceFn ψ (gramSection Z * 𝔰.fixerShift ω * y) := fun ω ↦ by
    simp only [β', mul_assoc]
    exact integral_mul_left_eq_self
      (fun y ↦ β y • X.pieceFn ψ (gramSection Z * (𝔰.fixerShift ω * y))) g₀
  have e2 : ∫⁻ y : 𝔰.G₁, ‖β' y‖ₑ ^ 2 = ∫⁻ y : 𝔰.G₁, ‖β y‖ₑ ^ 2 :=
    lintegral_mul_left_eq_self (fun y ↦ ‖β y‖ₑ ^ 2) g₀
  simp_rw [e1, e2] at this
  simpa only [liftConst, mul_assoc] using this

/-- **The scalar-`K` separated lift cover**: `SepLiftCover` with the chart replaced by a constant
`Kc p B 𝔇` and Theorem A's operator bound `hbound` for every admissible Schur datum. -/
structure SepLiftCoverK (X : BesselSystem 𝔰 b f) (γ : 𝔰.G₁) (ρ Λ : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  cut : ι → C(𝔰.G₁, ℝ)
  cut_nonneg (i : ι) (g : 𝔰.G₁) : 0 ≤ cut i g
  out : C(𝔰.G₁, ℝ)
  out_nonneg (g : 𝔰.G₁) : 0 ≤ out g
  sum_cut (g : 𝔰.G₁) : out g + ∑ i, cut i g = 1
  cut_fixes (i : ι) : besselS.FixesLeft (cut i)
  T : ι → Type
  [fintypeT (i : ι) : Fintype (T i)]
  χ : (Σ i, T i) → 𝔰.G₁ → ℂ
  measurable_χ (p : Σ i, T i) : Measurable (χ p)
  bounded_χ (p : Σ i, T i) : ∃ C, ∀ z, ‖χ p z‖ ≤ C
  sum_χ (i : ι) (z : 𝔰.G₁) : z ∈ frameBox ρ → besselLength (γ * z) ≤ ρ → cut i (γ * z) ≠ 0 →
    ∑ k, χ ⟨i, k⟩ z = 1
  Λ_nonneg : 0 ≤ Λ
  abs_χ (i : ι) (z : 𝔰.G₁) : ∑ k, ‖χ ⟨i, k⟩ z‖ ≤ Λ
  Z : (Σ i, T i) → 𝔰.FrameMatrix
  s : (Σ i, T i) → 𝔰.G₁
  s_mem (p : Σ i, T i) : s p ∈ besselS
  t : (Σ i, T i) → 𝔰.FixerFactors → 𝔰.G₁
  t_meas (p : Σ i, T i) : Measurable (t p)
  t_mem (p : Σ i, T i) (x : 𝔰.FixerFactors) : t p x ∈ besselFixer
  shift_eq (p : Σ i, T i) (x : 𝔰.FixerFactors) :
    γ * t p x = s p * (gramSection (Z p) * 𝔰.fixerShift x)
  c : (Σ i, T i) → ℝ
  𝔅 : (Σ i, T i) → Set 𝔰.FixerFactors
  measurableSet_𝔅 (p : Σ i, T i) : MeasurableSet (𝔅 p)
  𝔅_ne_zero (p : Σ i, T i) : 𝔰.fixerMeasure (c p) (𝔅 p) ≠ 0
  𝔅_ne_top (p : Σ i, T i) : 𝔰.fixerMeasure (c p) (𝔅 p) ≠ ⊤
  A : (Σ i, T i) → Set 𝔰.G₁
  isCompact_A (p : Σ i, T i) : IsCompact (A p)
  /-- The Schur radius of the class. -/
  R_A : (Σ i, T i) → ℝ
  /-- **The class constant** of Theorem A. -/
  Kc : (Σ i, T i) → (𝔰.EntryIndex → ℝ) → ℝ≥0∞ → ℝ≥0∞
  /-- **Theorem A's operator bound** for every admissible Schur datum at `R_A`. -/
  hbound (p : Σ i, T i) (B : 𝔰.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) (h𝔇 : 𝔇 ≠ ⊤)
    (hS : HasSchurBoundPerLetterOn (R_A p) (X.pieceFn (cut p.1)) X.rep B 𝔇) :
    Kc p B 𝔇 ≠ ⊤ ∧ X.HBound (cut p.1) (Z p) (c p) (𝔅 p) (A p) (Kc p B 𝔇)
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
  capture (p : Σ i, T i) : ∀ᵐ x ∂(𝔰.fixerMeasure (c p))[|𝔅 p], ∀ z ∈ frameBox ρ,
    besselLength (γ * t p x * z) ≤ ρ → cut p.1 (γ * t p x * z) ≠ 0 → χ p (t p x * z) ≠ 0 →
      z ∈ A p
  sep (p : Σ i, T i) : ∀ᵐ x ∂(𝔰.fixerMeasure (c p))[|𝔅 p], ∀ z ∈ A p,
    χ p (t p x * z) = ∫ ξ, sepP p ξ x * sepQ p ξ z ∂lam p

attribute [instance] SepLiftCoverK.fintype SepLiftCoverK.fintypeT SepLiftCoverK.measurableSpaceΞ
  SepLiftCoverK.sigmaFinite_lam

namespace SepLiftCoverK

variable {X : BesselSystem 𝔰 b f} {γ : 𝔰.G₁} {ρ Λ : ℝ} (cv : X.SepLiftCoverK γ ρ Λ)

lemma cut_abs_le_one (i : cv.ι) (g : 𝔰.G₁) : |cv.cut i g| ≤ 1 := by
  rw [abs_of_nonneg (cv.cut_nonneg i g)]
  have h := cv.sum_cut g
  have := Finset.single_le_sum (fun j _ ↦ cv.cut_nonneg j g) (Finset.mem_univ i)
  linarith [cv.out_nonneg g]

/-- The Theorem B″ measure of class `p` with the constant `Kc`. -/
def measB (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞)
    (p : Σ i, cv.T i) : Measure 𝔰.G₁ :=
  ((𝔰.fixerMeasure (cv.c p) (cv.𝔅 p))⁻¹ * cv.Kc p (B p) (𝔇 p)) •
    volume.withDensity fun y : 𝔰.G₁ ↦ (cv.A p).indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2

/-- `(∑ cost)²`. -/
def massSq (B : (Σ i, cv.T i) → 𝔰.EntryIndex → ℝ) (𝔇 : (Σ i, cv.T i) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ p, sepCost ((𝔰.fixerMeasure (cv.c p))[|cv.𝔅 p]) (cv.measB B 𝔇 p) (cv.lam p) (cv.sepP p)
    (cv.sepQ p)) ^ 2

/-- **Theorem B″ on every class from `hbound`** (`isSeparatedCellBound_of_columns`). -/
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
  bound p := X.isSeparatedCellBound_of_columns (cv.cut_fixes p.1) (cv.cut_abs_le_one p.1)
    (cv.s_mem p) (cv.t_meas p) (cv.t_mem p) (cv.shift_eq p) (cv.isCompact_A p)
    (cv.𝔅_ne_zero p) (cv.𝔅_ne_top p) (cv.hbound p (B p) (𝔇 p) (h𝔇 p) (hS p)).1
    (cv.hbound p (B p) (𝔇 p) (h𝔇 p) (hS p)).2
    (cv.measurable_χ p) (cv.bounded_χ p) (cv.measurable_sepP p) (cv.measurable_sepQ p)
    (cv.bounded_sepQ p) (cv.integrable_sepP p) (cv.capture p) (cv.sep p)
  mass_le := hC

end SepLiftCoverK

namespace SepLiftCover

variable {X : BesselSystem 𝔰 b f} {γ : 𝔰.G₁} {ρ Λ : ℝ} (cv : X.SepLiftCover γ ρ Λ)

/-- **The adapter**: a chart-form cover is a scalar-`K` cover with `Kc = liftConst`. -/
def toK : X.SepLiftCoverK γ ρ Λ where
  ι := cv.ι
  cut := cv.cut
  cut_nonneg := cv.cut_nonneg
  out := cv.out
  out_nonneg := cv.out_nonneg
  sum_cut := cv.sum_cut
  cut_fixes := cv.cut_fixes
  T := cv.T
  χ := cv.χ
  measurable_χ := cv.measurable_χ
  bounded_χ := cv.bounded_χ
  sum_χ := cv.sum_χ
  Λ_nonneg := cv.Λ_nonneg
  abs_χ := cv.abs_χ
  Z := cv.Z
  s := cv.s
  s_mem := cv.s_mem
  t := cv.t
  t_meas := cv.t_meas
  t_mem := cv.t_mem
  shift_eq := cv.shift_eq
  c := cv.c
  𝔅 := cv.𝔅
  measurableSet_𝔅 := cv.measurableSet_𝔅
  𝔅_ne_zero := cv.𝔅_ne_zero
  𝔅_ne_top := cv.𝔅_ne_top
  A := cv.A
  isCompact_A := cv.isCompact_A
  R_A := cv.R_A
  Kc p B 𝔇 := liftConst (cv.𝔳 p) (cv.ε p) (cv.R p) (cv.𝔵 p) B 𝔇
  hbound p _B _𝔇 h𝔇 hS := ⟨liftConst_ne_top (cv.𝔳_ne_top p) _ _ _ _ h𝔇,
    X.hBound_of_lift_translate (cv.measurableSet_𝔅 p) hS (cv.g₀ p) (cv.Lf_meas p) (cv.Lf_zero p)
      (cv.ε_pos p) (cv.ε_le p) (cv.isOpen_nbhd p) (cv.box_subset p) (cv.der p) (cv.box p)
      (cv.R_pos p) (cv.A_norm p) (cv.A_rad p)⟩
  Ξ := cv.Ξ
  lam := cv.lam
  sepP := cv.sepP
  sepQ := cv.sepQ
  measurable_sepP := cv.measurable_sepP
  measurable_sepQ := cv.measurable_sepQ
  bounded_sepQ := cv.bounded_sepQ
  integrable_sepP := cv.integrable_sepP
  capture := cv.capture
  sep := cv.sep

end SepLiftCover

end BesselSystem

namespace Strip34

/-- **The scalar-`K` slice-mass hypothesis.** -/
def SliceMassAvgHypothesisK (κ : SchurConstants)
    (Λ : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ)
    (O : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ →
      C(D.shape.G₁, ℝ)) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    ∀ (v : NumberField.InfinitePlace D.E) {γ y : D.shape.G₁},
      0 < RealPlace.gramDiscReal (realFrameGram γ) →
      y ∈ frameBox D.filling.frameBoxRadius → γ⁻¹ * y ∈ frameBox D.filling.frameBoxRadius →
      ∃ cv : (D.filling.besselSystem v).SepLiftCoverK γ D.filling.frameBoxRadius (Λ P D v γ),
        cv.out = O P D v γ ∧ (∀ p, κ.piece P D v (cv.cut p.1) (cv.R_A p)) ∧
          cv.massSq (fun p ↦ κ.B P D v (cv.cut p.1) (cv.R_A p))
              (fun p ↦ κ.𝔇 P D v (cv.cut p.1) (cv.R_A p)) ≤
            ENNReal.ofReal (pairingBoundSq₃ γ (D.filling.besselSystem v).deg
              D.filling.frameBoxRadius (Fintype.card (D.filling.besselSystem v).Index))

/-- **Theorems A and B″ from the scalar-`K` input.** -/
theorem separatedCoverHypothesis_of_K (κ : SchurConstants) {Λ O}
    (hS : SchurPerLetterHypothesis κ) (h : SliceMassAvgHypothesisK κ Λ O) :
    SeparatedCoverHypothesis Λ O := by
  intro P D hD v γ y hγ hy hγy
  obtain ⟨cv, hO, hp, hm⟩ := h P D hD v hγ hy hγy
  exact ⟨cv.toSeparatedCellCover _ _ (fun p ↦ (hS P D hD v _ _ (hp p)).1)
    (fun p ↦ (hS P D hD v _ _ (hp p)).2) hm, hO⟩

end Strip34

/-! ### Batch 2: the scalar-`K` bundle, ledger and the 3/4 theorem -/

namespace Strip34

/-- **The averaged bundle, scalar-`K` geometric input.** -/
structure HypothesesAvgK : Prop where
  split : ∃ (Λhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E →
      C(D.shape.G₁, ℝ) → D.shape.EntryIndex → ℝ) (N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ)
    (Λ : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ)
    (O : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ →
      C(D.shape.G₁, ℝ)),
    RemainderConstHypothesis N ∧ SliceMassAvgHypothesisK (flSchurConstants Λhat N) Λ O ∧
      LamBoundHypothesis Λ ∧ OuterTailHypothesis O

theorem HypothesesAvgK.ledger (h : HypothesesAvgK) : LedgerHypothesis := by
  obtain ⟨Λhat, N, Λ, O, hN, hSM, hΛ, hO⟩ := h.split
  have hsep := separatedCoverHypothesis_of_K _ (schurPerLetterHypothesis_flSchurConstants Λhat N
    (schurSpectralHypothesis_of_core isotypicCoreHypothesis hN)) hSM
  intro P D hD
  have h1 : D.filling.HasOpenCellPairingRem
      (fun v γ ↦ pairingBoundSq₃ γ (D.filling.besselSystem v).deg D.filling.frameBoxRadius
        (Fintype.card (D.filling.besselSystem v).Index)) (fun v γ ↦ Λ P D v γ⁻¹)
      (fun γ y ↦ BesselSystem.outerWeight (fun v ↦ O P D v (γ v)⁻¹) γ⁻¹ y) := by
    intro γ y a b c φ d e f g
    exact openCellAvg_of hsep P D hD a b c d e f g
  have h2 : ∀ v g, 0 ≤ Λ P D v g⁻¹ := fun v g ↦ (hΛ P D hD v g⁻¹).1
  have h3 : ∀ v g, Λ P D v g⁻¹ ≤ D.filling.b ^ (D.shape.k ^ 2) := fun v g ↦ (hΛ P D hD v g⁻¹).2
  have h4 : D.filling.HasRemainderBound
      (fun v γ ↦ pairingBoundSq₃ γ (D.filling.besselSystem v).deg D.filling.frameBoxRadius
        (Fintype.card (D.filling.besselSystem v).Index))
      (fun γ y ↦ BesselSystem.outerWeight (fun v ↦ O P D v (γ v)⁻¹) γ⁻¹ y) := by
    intro γ y a b c φ d e f g
    exact hO P D hD a b c d e f g
  exact ⟨Filling.OpenCellLedger.ofPairingRem₃ D.filling (fun v γ ↦ Λ P D v γ⁻¹)
    (fun γ y ↦ BesselSystem.outerWeight (fun v ↦ O P D v (γ v)⁻¹) γ⁻¹ y) h1 h4 h2 h3⟩

/-- **ζ ≠ 0 on `Re s > 3/4`** from the scalar-`K` bundle. -/
theorem riemannZeta_ne_zero_three_quarters_avgK (hyp : HypothesesAvgK) (s : ℂ)
    (hs : 3 / 4 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_three_quarters_of_ledger hyp.ledger s hs

theorem dirichletL_ne_zero_three_quarters_avgK (h : HypothesesAvgK) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      3 / 4 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  dirichletL_ne_zero_three_quarters_of_ledger h.ledger

end Strip34

/-! ### Batch 3: cut-free classes with a scalar `K` -/

open Matrix.Norms.L2Operator

namespace BesselSystem

open RealPlace AvgC

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- **`SepLiftClasses` with the chart replaced by `Kc`/`hbound`** (for every admissible cut). -/
structure SepLiftClassesK (X : BesselSystem 𝔰 b f) (γ : 𝔰.G₁) (ρ Λ : ℝ) where
  K : Type
  [fintypeK : Fintype K]
  χ : K → 𝔰.G₁ → ℂ
  measurable_χ (k : K) : Measurable (χ k)
  bounded_χ (k : K) : ∃ C, ∀ z, ‖χ k z‖ ≤ C
  sum_χ (z : 𝔰.G₁) : z ∈ frameBox ρ → besselLength (γ * z) ≤ ρ → ∑ k, χ k z = 1
  Λ_nonneg : 0 ≤ Λ
  abs_χ (z : 𝔰.G₁) : ∑ k, ‖χ k z‖ ≤ Λ
  Z : K → 𝔰.FrameMatrix
  s : K → 𝔰.G₁
  s_mem (k : K) : s k ∈ besselS
  t : K → 𝔰.FixerFactors → 𝔰.G₁
  t_meas (k : K) : Measurable (t k)
  t_mem (k : K) (x : 𝔰.FixerFactors) : t k x ∈ besselFixer
  shift_eq (k : K) (x : 𝔰.FixerFactors) :
    γ * t k x = s k * (gramSection (Z k) * 𝔰.fixerShift x)
  c : K → ℝ
  𝔅 : K → Set 𝔰.FixerFactors
  measurableSet_𝔅 (k : K) : MeasurableSet (𝔅 k)
  𝔅_ne_zero (k : K) : 𝔰.fixerMeasure (c k) (𝔅 k) ≠ 0
  𝔅_ne_top (k : K) : 𝔰.fixerMeasure (c k) (𝔅 k) ≠ ⊤
  A : K → Set 𝔰.G₁
  isCompact_A (k : K) : IsCompact (A k)
  R_A : K → ℝ
  Kc : K → (𝔰.EntryIndex → ℝ) → ℝ≥0∞ → ℝ≥0∞
  hbound (k : K) (ψ : C(𝔰.G₁, ℝ)) (B : 𝔰.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) (h𝔇 : 𝔇 ≠ ⊤)
    (hS : HasSchurBoundPerLetterOn (R_A k) (X.pieceFn ψ) X.rep B 𝔇) :
    Kc k B 𝔇 ≠ ⊤ ∧ X.HBound ψ (Z k) (c k) (𝔅 k) (A k) (Kc k B 𝔇)
  Ξ : K → Type
  [measurableSpaceΞ (k : K) : MeasurableSpace (Ξ k)]
  lam : (k : K) → Measure (Ξ k)
  [sigmaFinite_lam (k : K) : SigmaFinite (lam k)]
  sepP : (k : K) → Ξ k → 𝔰.FixerFactors → ℂ
  sepQ : (k : K) → Ξ k → 𝔰.G₁ → ℂ
  measurable_sepP (k : K) : Measurable ↿(sepP k)
  measurable_sepQ (k : K) : Measurable ↿(sepQ k)
  bounded_sepQ (k : K) : ∃ C, ∀ ξ z, ‖sepQ k ξ z‖ ≤ C
  integrable_sepP (k : K) :
    ∀ᵐ x ∂(𝔰.fixerMeasure (c k))[|𝔅 k], Integrable (fun ξ ↦ sepP k ξ x) (lam k)
  capture (k : K) : ∀ᵐ x ∂(𝔰.fixerMeasure (c k))[|𝔅 k], ∀ z ∈ frameBox ρ,
    besselLength (γ * t k x * z) ≤ ρ → χ k (t k x * z) ≠ 0 → z ∈ A k
  sep (k : K) : ∀ᵐ x ∂(𝔰.fixerMeasure (c k))[|𝔅 k], ∀ z ∈ A k,
    χ k (t k x * z) = ∫ ξ, sepP k ξ x * sepQ k ξ z ∂lam k

attribute [instance] SepLiftClassesK.fintypeK SepLiftClassesK.measurableSpaceΞ
  SepLiftClassesK.sigmaFinite_lam

namespace SepLiftClassesK

variable {X : BesselSystem 𝔰 b f} {γ : 𝔰.G₁} {ρ Λ : ℝ} (cl : X.SepLiftClassesK γ ρ Λ)

/-- The cost of class `k` with the constant `Kc`. -/
def cost (k : cl.K) (B : 𝔰.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) : ℝ≥0∞ :=
  sepCost ((𝔰.fixerMeasure (cl.c k))[|cl.𝔅 k])
    (((𝔰.fixerMeasure (cl.c k) (cl.𝔅 k))⁻¹ * cl.Kc k B 𝔇) •
      volume.withDensity fun y : 𝔰.G₁ ↦ (cl.A k).indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2)
    (cl.lam k) (cl.sepP k) (cl.sepQ k)

/-- The cover of a partition of unity by admissible cuts. -/
def toSepLiftCoverK {ι : Type} [Fintype ι] (cut : ι → C(𝔰.G₁, ℝ))
    (h0 : ∀ i g, 0 ≤ cut i g) (h1 : ∀ g, ∑ i, cut i g = 1)
    (hfix : ∀ i, besselS.FixesLeft (cut i)) : X.SepLiftCoverK γ ρ Λ where
  ι := ι
  cut := cut
  cut_nonneg := h0
  out := 0
  out_nonneg _ := le_rfl
  sum_cut g := by simpa using h1 g
  cut_fixes := hfix
  T _ := cl.K
  χ p := cl.χ p.2
  measurable_χ p := cl.measurable_χ p.2
  bounded_χ p := cl.bounded_χ p.2
  sum_χ _ z hz hl _ := cl.sum_χ z hz hl
  Λ_nonneg := cl.Λ_nonneg
  abs_χ _ z := cl.abs_χ z
  Z p := cl.Z p.2
  s p := cl.s p.2
  s_mem p := cl.s_mem p.2
  t p := cl.t p.2
  t_meas p := cl.t_meas p.2
  t_mem p := cl.t_mem p.2
  shift_eq p := cl.shift_eq p.2
  c p := cl.c p.2
  𝔅 p := cl.𝔅 p.2
  measurableSet_𝔅 p := cl.measurableSet_𝔅 p.2
  𝔅_ne_zero p := cl.𝔅_ne_zero p.2
  𝔅_ne_top p := cl.𝔅_ne_top p.2
  A p := cl.A p.2
  isCompact_A p := cl.isCompact_A p.2
  R_A p := cl.R_A p.2
  Kc p := cl.Kc p.2
  hbound p B 𝔇 h𝔇 hS := cl.hbound p.2 (cut p.1) B 𝔇 h𝔇 hS
  Ξ p := cl.Ξ p.2
  measurableSpaceΞ p := cl.measurableSpaceΞ p.2
  lam p := cl.lam p.2
  sigmaFinite_lam p := cl.sigmaFinite_lam p.2
  sepP p := cl.sepP p.2
  sepQ p := cl.sepQ p.2
  measurable_sepP p := cl.measurable_sepP p.2
  measurable_sepQ p := cl.measurable_sepQ p.2
  bounded_sepQ p := cl.bounded_sepQ p.2
  integrable_sepP p := cl.integrable_sepP p.2
  sep p := cl.sep p.2
  capture p := by
    filter_upwards [cl.capture p.2] with x hx z hz hl _ hχ
    exact hx z hz hl hχ

end SepLiftClassesK

end BesselSystem

namespace Strip34

/-- **The class-data input, scalar-`K` form.** -/
def ClassDataHypothesisK (κ : SchurConstants)
    (Λ : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ) : Prop :=
  ∀ (P : Parameters) (D : Data P), D.profile = .strip34 →
    ∀ (v : NumberField.InfinitePlace D.E) {γ y : D.shape.G₁},
      0 < RealPlace.gramDiscReal (realFrameGram γ) → y ∈ frameBox D.filling.frameBoxRadius →
      γ⁻¹ * y ∈ frameBox D.filling.frameBoxRadius →
      ∃ (cl : (D.filling.besselSystem v).SepLiftClassesK γ D.filling.frameBoxRadius (Λ P D v γ))
        (ι : Type) (_ : Fintype ι) (cut : ι → C(D.shape.G₁, ℝ)),
        (∀ i g, 0 ≤ cut i g) ∧ (∀ g, ∑ i, cut i g = 1) ∧ (∀ i, besselS.FixesLeft (cut i)) ∧
        (∀ i k, κ.piece P D v (cut i) (cl.R_A k)) ∧
        (∑ i, ∑ k, cl.cost k (κ.B P D v (cut i) (cl.R_A k)) (κ.𝔇 P D v (cut i) (cl.R_A k))) ^ 2 ≤
          ENNReal.ofReal (pairingBoundSq₃ γ (D.filling.besselSystem v).deg
            D.filling.frameBoxRadius (Fintype.card (D.filling.besselSystem v).Index))

theorem sliceMassAvgK_of_classDataK (κ : SchurConstants) {Λ}
    (h : ClassDataHypothesisK κ Λ) : SliceMassAvgHypothesisK κ Λ (fun _ _ _ _ ↦ 0) := by
  intro P D hD v γ y hγ hy hγy
  obtain ⟨cl, ι, _, cut, h0, h1, hfix, hp, hm⟩ := h P D hD v hγ hy hγy
  refine ⟨cl.toSepLiftCoverK cut h0 h1 hfix, rfl, fun p ↦ hp p.1 p.2, ?_⟩
  refine le_trans (le_of_eq ?_) hm
  unfold BesselSystem.SepLiftCoverK.massSq
  congr 1
  exact Fintype.sum_sigma _

theorem hypothesesAvgK_of_classDataK
    {Λhat : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E →
      C(D.shape.G₁, ℝ) → D.shape.EntryIndex → ℝ} {N : ∀ (P : Parameters) (D : Data P), ℝ → ℝ}
    {Λ : ∀ (P : Parameters) (D : Data P), NumberField.InfinitePlace D.E → D.shape.G₁ → ℝ}
    (hN : RemainderConstHypothesis N) (hC : ClassDataHypothesisK (flSchurConstants Λhat N) Λ)
    (hΛ : LamBoundHypothesis Λ) : HypothesesAvgK :=
  ⟨⟨Λhat, N, Λ, fun _ _ _ _ ↦ 0, hN, sliceMassAvgK_of_classDataK _ hC, hΛ,
    outerTailHypothesis_zero⟩⟩

end Strip34

end New
