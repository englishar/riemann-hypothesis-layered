module

public import Strip.New.Strip.Cover.AssemblyK
public import Strip.New.Strip.Cover.HBoundPartition
public import Strip.New.Strip.Cover.LiftCell

set_option autoImplicit false

/-! # Split class lifts

* **`ClassLiftCore`**: the chart data of one piece `A_j` of a class (a `ClassLift` without the
  shift, the tube and the mass row). `ClassLiftCore.hBound`: Theorem A on the piece, with
  `K_j = 𝔳_j · const_j · 𝔇`, for every Schur datum at any radius `≥ R_A_j`.
* **`ClassLiftSplit`**: one shift/base/tube, a finite family of cores whose pieces partition `A`.
* **`ClassLiftSplit.toClassLiftK`**: `Kc = Σ_j 𝔳_j·const_j·𝔇` via `h_bound_of_partition`; the
  integrability inputs `hF`, `hTm` of the partition lemma are *proved* (`integrable_smul_pieceFn`,
  `aestronglyMeasurable_integral_pieceFn`) from compactness of `A` and continuity of `pieceFn`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Finset ProbabilityTheory Measure

namespace New.BesselSystem

open Matrix.Norms.L2Operator RealPlace AvgC

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- `hF` for `pieceFn`: `β` integrable and supported in a compact set. -/
lemma integrable_smul_pieceFn (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ)) (g : 𝔰.G₁)
    {K : Set 𝔰.G₁} (hK : IsCompact K) (β : 𝔰.G₁ → ℂ) (hβ : Measurable β) (hβi : Integrable β)
    (hs : Function.support β ⊆ K) :
    Integrable (fun y ↦ β y • X.pieceFn ψ (g * y)) := by
  have hc : Continuous fun y : 𝔰.G₁ ↦ X.pieceFn ψ (g * y) :=
    (X.pieceFn ψ).continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.mono' (hβi.norm.mul_const M)
    (hβ.aestronglyMeasurable.smul hc.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  by_cases hy : β y = 0
  · simp [hy]
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM y (hs hy)) (norm_nonneg _)

/-- `hTm` for `pieceFn`: joint measurability and `integral_prod_right'`. -/
lemma aestronglyMeasurable_integral_pieceFn (X : BesselSystem 𝔰 b f) (ψ : C(𝔰.G₁, ℝ))
    (Z : 𝔰.FrameMatrix) (μ : Measure 𝔰.FixerFactors) (β : 𝔰.G₁ → ℂ) (hβ : Measurable β) :
    AEStronglyMeasurable (fun x ↦ ∫ y : 𝔰.G₁, β y •
      X.pieceFn ψ (gramSection Z * 𝔰.fixerShift x * y)) μ :=
  ((((hβ.comp measurable_snd).smul
    ((X.pieceFn ψ).continuous.measurable.comp
      ((measurable_const.mul (𝔰.measurable_fixerShift.comp measurable_fst)).mul
        measurable_snd))).stronglyMeasurable.integral_prod_right'
          (ν := (volume : Measure 𝔰.G₁))).measurable).aestronglyMeasurable

/-- **`HBound` over a partition** of a compact `A` into measurable disjoint pieces:
`K = Σ_j K_j` (`h_bound_of_partition`, with `hF`/`hTm` proved above). -/
theorem HBound.of_partition (X : BesselSystem 𝔰 b f) {ψ : C(𝔰.G₁, ℝ)} {Z : 𝔰.FrameMatrix}
    {c : ℝ} {𝔅 : Set 𝔰.FixerFactors} {A : Set 𝔰.G₁} (hA : IsCompact A) {ι : Type*} [Fintype ι]
    (Aj : ι → Set 𝔰.G₁) (hmeas : ∀ j, MeasurableSet (Aj j))
    (hdisj : Pairwise fun i j ↦ Disjoint (Aj i) (Aj j)) (hsub : ∀ j, Aj j ⊆ A)
    (hcov : A ⊆ ⋃ j, Aj j) (K : ι → ℝ≥0∞) (hK : ∀ j, X.HBound ψ Z c 𝔅 (Aj j) (K j)) :
    X.HBound ψ Z c 𝔅 A (∑ j, K j) := by
  intro β hβ hβi hs
  exact New.Strip34.Cover.h_bound_of_partition (μ := (𝔰.fixerMeasure c).restrict 𝔅)
    (ν := (volume : Measure 𝔰.G₁))
    (fun x y ↦ X.pieceFn ψ (gramSection Z * 𝔰.fixerShift x * y)) Aj
    (fun x β' hβ' hβ'i hs' ↦ X.integrable_smul_pieceFn ψ (gramSection Z * 𝔰.fixerShift x) hA
      β' hβ' hβ'i (hs'.trans (Set.iUnion_subset hsub)))
    (fun β' hβ' _ _ ↦ X.aestronglyMeasurable_integral_pieceFn ψ Z _ β' hβ')
    hmeas hdisj K (fun j β' hβ' hβ'i hs' ↦ hK j β' hβ' hβ'i hs') β hβ hβi (hs.trans hcov)

end New.BesselSystem

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace New.AvgC
open Matrix.Norms.L2Operator RealPlace AvgC

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}

/-- **The chart data of one piece** of a class (shared `Z`, `c`, `𝔅`). -/
structure ClassLiftCore (D : Data P) (Z : D.shape.FrameMatrix) (c : ℝ)
    (𝔅 : Set D.shape.FixerFactors) where
  A : Set D.shape.G₁
  measurableSet_A : MeasurableSet A
  R_A : ℝ
  R : D.shape.ConvolutionDerivIndex → ℝ
  R_pos (l : D.shape.ConvolutionDerivIndex) : 0 < R l
  g₀ : D.shape.G₁
  A_norm (y : D.shape.G₁) (hy : y ∈ A) : ‖(g₀⁻¹ * y : D.shape.G₁).val.val‖ ≤ R_A
  A_rad (y : D.shape.G₁) (hy : y ∈ A) (l : D.shape.ConvolutionDerivIndex) :
    ‖(g₀⁻¹ * y)⁻¹.val l.1.1 l.2.2‖ * ‖(g₀⁻¹ * y).val l.2.1 l.1.2‖ ≤ R l ^ 2
  Lf : (D.shape.FrameCoord → ℝ) → D.shape.FixerFactors → D.shape.G₁
  Lf_meas : Measurable ↿Lf
  Lf_zero (ω : D.shape.FixerFactors) : Lf 0 ω = gramSection Z * D.shape.fixerShift ω * g₀
  ε : D.shape.FrameCoord → ℝ
  ε_pos (d : D.shape.FrameCoord) : 0 < ε d
  ε_le (d : D.shape.FrameCoord) : ε d ≤ 1
  𝔵 : D.shape.FrameCoord → D.shape.BesselIndex → D.shape.BesselIndex → ℝ
  nbhd : Set (D.shape.FrameCoord → ℝ)
  isOpen_nbhd : IsOpen nbhd
  box_subset : Set.Icc 0 ε ⊆ nbhd
  der : ∀ ω ∈ 𝔅, ∀ d x t', Function.update x d t' ∈ nbhd →
    ∃ A' : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ,
      HasDerivAt (fun s' : ℝ ↦ ((Lf (Function.update x d s') ω : D.shape.G₁) :
        Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ))
        ((Lf (Function.update x d t') ω : D.shape.G₁) * A') t' ∧
      ∀ d' c', ‖A' d' c'‖ ≤ 𝔵 d d' c'
  𝔳 : ℝ≥0∞
  𝔳_ne_top : 𝔳 ≠ ⊤
  box : ∀ w : D.shape.G₁ → ℝ≥0∞, Measurable w → besselS.FixesLeft w →
    ∫⁻ x in Set.Icc 0 ε, ∫⁻ ω in 𝔅, w (Lf x ω) ∂D.shape.fixerMeasure c ≤
      𝔳 * ∫⁻ g, w g ∂besselQuotMeasure
  letters : RealPlace.LetterData D.filling.frameBoxRadius R_A R 𝔵

/-- The piece constant `K_j = 𝔳_j · const_j · 𝔇`. -/
def ClassLiftCore.Kc {Z : D.shape.FrameMatrix} {c : ℝ} {𝔅 : Set D.shape.FixerFactors}
    (C : ClassLiftCore D Z c 𝔅) (B : D.shape.EntryIndex → ℝ) (𝔇 : ℝ≥0∞) : ℝ≥0∞ :=
  C.𝔳 * ENNReal.ofReal (C.letters.const C.ε B) * 𝔇

lemma ClassLiftCore.Kc_ne_top {Z : D.shape.FrameMatrix} {c : ℝ} {𝔅 : Set D.shape.FixerFactors}
    (C : ClassLiftCore D Z c 𝔅) (B : D.shape.EntryIndex → ℝ) {𝔇 : ℝ≥0∞} (h𝔇 : 𝔇 ≠ ⊤) :
    C.Kc B 𝔇 ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top C.𝔳_ne_top ENNReal.ofReal_ne_top) h𝔇

/-- **Theorem A on one piece**, for a Schur datum at any radius `R' ≥ R_A_j` (the Schur
condition is monotone in the radius: `HasSchurBoundPerLetterOn.mono`). -/
theorem ClassLiftCore.hBound {Z : D.shape.FrameMatrix} {c : ℝ} {𝔅 : Set D.shape.FixerFactors}
    (h𝔅 : MeasurableSet 𝔅) (C : ClassLiftCore D Z c 𝔅) {ψ : C(D.shape.G₁, ℝ)}
    {R' : ℝ} (hR : C.R_A ≤ R') {B : D.shape.EntryIndex → ℝ} {𝔇 : ℝ≥0∞}
    (hS : HasSchurBoundPerLetterOn R' ((D.filling.besselSystem v).pieceFn ψ)
      (D.filling.besselSystem v).rep B 𝔇) :
    (D.filling.besselSystem v).HBound ψ Z c 𝔅 C.A (C.Kc B 𝔇) :=
  HBound.mono ((D.filling.besselSystem v).hBound_of_lift_translate h𝔅 (hS.mono hR) C.g₀
    C.Lf_meas C.Lf_zero C.ε_pos C.ε_le C.isOpen_nbhd C.box_subset C.der C.box C.R_pos C.A_norm
    C.A_rad) (C.letters.liftConst_le B C.ε_pos)


/-- **A piece core from a rotated cell** (pieces-agent convention, hphi 427d84a48: every piece of
a class has `Z₀ = gsMat B.Z` and `𝔅 = twistBase (kTw B) S`; the eigenframe `ℓ(U₀_j)` sits in
`κm`, so it only enters through `g₀ = ℓ(U₀_j)`). The density `c` is rewritten via `hc`
(e.g. `RotCell.gramDiscReal_Z`: `𝗀` is rotation invariant). -/
def ClassLiftCore.ofRotCell {Z : D.shape.FrameMatrix} {c : ℝ} {𝔅 : Set D.shape.FixerFactors}
    (C : RotCell D.shape) (hZ : C.Z₀ = Z) (h𝔅 : C.𝔅 = 𝔅) (hc : C.c = c)
    (A : Set D.shape.G₁) (hA : MeasurableSet A) (R_A : ℝ) (R : D.shape.ConvolutionDerivIndex → ℝ)
    (R_pos : ∀ l, 0 < R l)
    (A_norm : ∀ y ∈ A, ‖((leviElement C.U₀)⁻¹ * y : D.shape.G₁).val.val‖ ≤ R_A)
    (A_rad : ∀ y ∈ A, ∀ l : D.shape.ConvolutionDerivIndex,
      ‖((leviElement C.U₀)⁻¹ * y)⁻¹.val l.1.1 l.2.2‖ * ‖((leviElement C.U₀)⁻¹ * y).val l.2.1 l.1.2‖ ≤
        R l ^ 2)
    (letters : RealPlace.LetterData D.filling.frameBoxRadius R_A R C.𝔵) :
    ClassLiftCore D Z c 𝔅 := by
  subst hZ h𝔅 hc
  exact
  { A := A
    measurableSet_A := hA
    R_A := R_A
    R := R
    R_pos := R_pos
    g₀ := leviElement C.U₀
    A_norm := A_norm
    A_rad := A_rad
    Lf := C.Lf
    Lf_meas := C.Lf_meas
    Lf_zero := C.Lf_zero
    ε := C.ε
    ε_pos := C.ε_pos
    ε_le := C.ε_le
    𝔵 := C.𝔵
    nbhd := C.nbhd
    isOpen_nbhd := C.isOpen_nbhd
    box_subset := C.box_subset
    der := C.der
    𝔳 := C.𝔳
    𝔳_ne_top := C.𝔳_ne_top
    box := C.box
    letters := letters }

/-- **A class lift split into pieces**: one shift/base/tube, a finite family of piece cores with
disjoint measurable pieces covering `A`, every piece radius below the class radius `R_A`
(the class radius is any common upper bound, e.g. `max_j R_A_j`), and the combined mass row with
`Kc = Σ_j K_j`. -/
structure ClassLiftSplit (D : Data P) (v : NumberField.InfinitePlace D.E) (γ : D.shape.G₁)
    (Ω : Set D.shape.G₁) where
  Z : D.shape.FrameMatrix
  s : D.shape.G₁
  s_mem : s ∈ besselS
  t : D.shape.FixerFactors → D.shape.G₁
  t_meas : Measurable t
  t_mem (x : D.shape.FixerFactors) : t x ∈ besselFixer
  shift_eq (x : D.shape.FixerFactors) : γ * t x = s * (gramSection Z * D.shape.fixerShift x)
  c : ℝ
  𝔅 : Set D.shape.FixerFactors
  measurableSet_𝔅 : MeasurableSet 𝔅
  𝔅_ne_zero : D.shape.fixerMeasure c 𝔅 ≠ 0
  𝔅_ne_top : D.shape.fixerMeasure c 𝔅 ≠ ⊤
  A : Set D.shape.G₁
  isCompact_A : IsCompact A
  tube : ∀ᵐ x ∂(D.shape.fixerMeasure c)[|𝔅], ∀ z, t x * z ∈ Ω → z ∈ A
  ι : Type
  [fintype : Fintype ι]
  core : ι → ClassLiftCore D Z c 𝔅
  piece_disj : Pairwise fun i j ↦ Disjoint (core i).A (core j).A
  piece_sub (j : ι) : (core j).A ⊆ A
  piece_cover : A ⊆ ⋃ j, (core j).A
  R_A : ℝ
  core_R_A_le (j : ι) : (core j).R_A ≤ R_A
  one_le_R_A : 1 ≤ R_A
  R_A_le : R_A ≤ Rmax D γ
  /-- **(LB)·(MB) combined** with `Kc = Σ_j K_j`. -/
  mass_le (B : D.shape.EntryIndex → ℝ) (Bmax : ℝ) (hB : ∀ l, |B l| ≤ Bmax) (𝔇 : ℝ≥0∞) :
    (D.shape.fixerMeasure c 𝔅)⁻¹ * (∑ j, (core j).Kc B 𝔇) *
      tubeMeas (D.filling.besselSystem v) A 1 .univ ≤
      ENNReal.ofReal (TubeMassBound D v γ) * ENNReal.ofReal (LiftBound D γ Bmax) * 𝔇

attribute [instance] ClassLiftSplit.fintype

/-- **`ClassLiftSplit → ClassLiftK`**: `Kc = Σ_j 𝔳_j·const_j·𝔇` by `h_bound_of_partition`. -/
def ClassLiftSplit.toClassLiftK {Ω : Set D.shape.G₁} (L : ClassLiftSplit D v γ Ω) :
    ClassLiftK D v γ Ω where
  Z := L.Z
  s := L.s
  s_mem := L.s_mem
  t := L.t
  t_meas := L.t_meas
  t_mem := L.t_mem
  shift_eq := L.shift_eq
  c := L.c
  𝔅 := L.𝔅
  measurableSet_𝔅 := L.measurableSet_𝔅
  𝔅_ne_zero := L.𝔅_ne_zero
  𝔅_ne_top := L.𝔅_ne_top
  A := L.A
  isCompact_A := L.isCompact_A
  R_A := L.R_A
  one_le_R_A := L.one_le_R_A
  R_A_le := L.R_A_le
  Kc B 𝔇 := ∑ j, (L.core j).Kc B 𝔇
  hbound ψ B 𝔇 h𝔇 hS := by
    refine ⟨ENNReal.sum_ne_top.2 fun j _ ↦ (L.core j).Kc_ne_top B h𝔇, ?_⟩
    exact BesselSystem.HBound.of_partition _ L.isCompact_A (fun j ↦ (L.core j).A)
      (fun j ↦ (L.core j).measurableSet_A) L.piece_disj L.piece_sub L.piece_cover _
      fun j ↦ (L.core j).hBound L.measurableSet_𝔅 (L.core_R_A_le j) hS
  tube := L.tube
  mass_le := L.mass_le

end New.Strip34.Cover
