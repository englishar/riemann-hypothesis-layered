module

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
import Strip.Lib.General.Analysis.GaussianIntegral
public import Strip.New.Strip.LetterBudget
import Strip.New.Strip.Letters
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Algebra.Group.Basic

set_option autoImplicit false

/-!
# The eigenbasis rotation in the reordered cover (stage 1 of the 3/4 port)

on a sub-piece with matrix `Q = U₀ diag(λ) U₀ᴴ`, the lift is
`Σ′ = Σ · ℓ₀`, `ℓ₀ = ℓ(U₀)`, with the chart rotated by `U₀`, and the weight is translated by `ℓ₀`
(`g₀ = ℓ₀` in `New.BesselSystem.CellLiftCoverGen`).

Here the rotated chart is the standard chart at the rotated base point `Z = Z₀ · leviFrame U₀`
(`Z₀` the cell's base point; `Z (1 + E) = Z₀ (1 + D E D⁻¹) D` with `D = leviFrame U₀`, so the
coordinates of `E` are those of `D E D⁻¹`, the `α`-block `1 + U₀ E′ U₀ᴴ`). The two sections
`γ_{Z₀} ℓ₀` and `γ_Z` have the same frame Gram matrix, so they differ by fixer elements on both sides
(`exists_rotData`): `s₁ γ_Z f₁ = γ_{Z₀} ℓ₀`. The rotated lift is

  `rotLift (x, ω) = s₁ · γ_{Y⊥(x)} n(β x) (f₁ ℓ₀⁻¹ k_ω ℓ₀) ℓ(α x)`,

with `rotLift (0, ω) = γ_{Z₀} k_ω ℓ₀` (`rotLift_zero`), (H-der) with the **standard** letter
`parabLetter (α, β)` at `Z` (`der_rotLift_split`: the letters are in the eigenframe, the `α`-letter of
the coordinate `(j, i)` is `ξ(α⁻¹ e_j e_iᵀ)`, column index `i` only), and (H-box) with the same
constant as the unrotated lift at `Z` (`hBox_rotLift`). `RotReorderedCellLiftCover` is the cover;
`toGen` has `g₀ = ℓ₀`. The eigen-column envelope of the translated weight is
`sq_norm_rot_eStar_le`: `|((ℓ₀⁻¹ y)⁻¹)_{a, e*_i}|² ≤ λ_i` when `Γ*(y)ᴴ Γ*(y) ≤ Q`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Fintype Set Function Norms.L2Operator

open scoped ComplexOrder MatrixOrder

namespace New

namespace RealPlace

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-! ## The fixer is normalised by the Levi factor -/

lemma mem_besselFixer_of_mul_frameCols {f : 𝔰.G₁} (hf : f.val.val * 𝔰.frameCols = 𝔰.frameCols) :
    f ∈ besselFixer := by
  simpa [besselFixer, Subgroup.mem_subgroupOf, Matrix.one_apply, inclMatrix, ← ext_iff,
    Matrix.mul_apply] using hf

/-- `ℓ(U)⁻¹ k ℓ(U)` is in the fixer for `k` in the fixer (Lemma 6.1). -/
lemma leviElement_conj_mem_besselFixer (U : GL (Fin 𝔰.ϱ) ℂ) {k : 𝔰.G₁} (hk : k ∈ besselFixer) :
    (leviElement U)⁻¹ * k * leviElement U ∈ besselFixer := by
  refine mem_besselFixer_of_mul_frameCols ?_
  have hl : ((leviElement U : 𝔰.G₁) : 𝕄) * 𝔰.frameCols = 𝔰.frameCols * leviFrame U := by
    rw [val_leviElement]; exact leviMatrix_mul_frameCols U
  have hk' := mul_frameCols_of_mem_besselFixer hk
  have hl' : (((leviElement U)⁻¹ : 𝔰.G₁) : 𝕄) * 𝔰.frameCols * leviFrame U = 𝔰.frameCols := by
    rw [Matrix.mul_assoc, ← hl, ← Matrix.mul_assoc, val_inv_mul_val, Matrix.one_mul]
  change (((leviElement U)⁻¹ : 𝔰.G₁) : 𝕄) * (k : 𝕄) * ((leviElement U : 𝔰.G₁) : 𝕄) *
    𝔰.frameCols = 𝔰.frameCols
  rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, Matrix.mul_assoc _ (k : 𝕄), hk', hl']

/-- `|det U| = 1` for a unitary `U`. -/
lemma norm_det_eq_one_of_unitary {U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hU : Uᴴ * U = 1) :
    ‖U.det‖ = 1 := by
  have h := congrArg det hU
  rw [det_mul, det_conjTranspose, det_one] at h
  have h3 : ((Complex.normSq U.det : ℝ) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]; exact h
  have h2 : ‖U.det‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast h3
  have := norm_nonneg U.det
  nlinarith [sq_nonneg (‖U.det‖ - 1)]

/-! ## The rotated lift -/

/-- The conjugated fixer factor `ℓ₀⁻¹ k_ω ℓ₀`. -/
def conjShift (U : GL (Fin 𝔰.ϱ) ℂ) (ω : 𝔰.FixerFactors) : 𝔰.G₁ :=
  (leviElement U)⁻¹ * 𝔰.fixerShift ω * leviElement U

lemma conjShift_mem (U : GL (Fin 𝔰.ϱ) ℂ) (ω : 𝔰.FixerFactors) : conjShift U ω ∈ besselFixer :=
  leviElement_conj_mem_besselFixer U (fixerShift_mem_besselFixer ω)

/-- **The rotated reordered lift** `s₁ γ_{Z(1+E)M⁻¹} n(β) (f₁ ℓ₀⁻¹ k_ω ℓ₀) ℓ(α)`. -/
def rotLift (Z : 𝔰.FrameMatrix) (s₁ f₁ : 𝔰.G₁) (U : GL (Fin 𝔰.ϱ) ℂ)
    (α : (𝔰.FrameCoord → ℝ) → GL (Fin 𝔰.ϱ) ℂ) (β : (𝔰.FrameCoord → ℝ) → Fin 𝔰.ϱ → ℂ)
    (x : 𝔰.FrameCoord → ℝ) (ω : 𝔰.FixerFactors) : 𝔰.G₁ :=
  s₁ * (gramSection (Z * (1 + frameCoordEquiv 𝔰 x) * (parabFrame (α x) (β x))⁻¹) *
    liftColumn (β x) * (f₁ * conjShift U ω) * leviElement (α x))

/-- `rotLift (0, ω) = γ_{Z₀} k_ω ℓ₀` (the `Lf_zero` field with `g₀ = ℓ₀`). -/
lemma rotLift_zero {Z Z₀ : 𝔰.FrameMatrix} {s₁ f₁ : 𝔰.G₁} {U : GL (Fin 𝔰.ϱ) ℂ}
    (hrot : s₁ * gramSection Z * f₁ = gramSection Z₀ * leviElement U)
    {α : (𝔰.FrameCoord → ℝ) → GL (Fin 𝔰.ϱ) ℂ} {β : (𝔰.FrameCoord → ℝ) → Fin 𝔰.ϱ → ℂ}
    (hα : α 0 = 1) (hβ : β 0 = 0) (ω : 𝔰.FixerFactors) :
    rotLift Z s₁ f₁ U α β 0 ω = gramSection Z₀ * 𝔰.fixerShift ω * leviElement U := by
  simp only [rotLift, hα, hβ, map_zero, add_zero, Matrix.mul_one, parabFrame_one_zero, inv_one,
    liftColumn_zero, leviElement_one, mul_one, conjShift]
  calc s₁ * (gramSection Z * (f₁ * ((leviElement U)⁻¹ * 𝔰.fixerShift ω * leviElement U)))
      = s₁ * gramSection Z * f₁ * (leviElement U)⁻¹ * 𝔰.fixerShift ω * leviElement U := by group
    _ = _ := by rw [hrot]; group

/-- **(H-der) for the rotated lift, split form**: the letter is the standard `parabLetter (α, β)`
at the rotated base `Z` (the eigenframe), and any `𝔵` with
`‖h‖² P⁴³ ‖∂_d Y⊥‖ + |ξ_d(d′, c)| ≤ 𝔵 d d′ c` works, `h = n(β) (f₁ ℓ₀⁻¹ k_ω ℓ₀) ℓ(α)`. -/
theorem der_rotLift_split (Z : 𝔰.FrameMatrix) (s₁ : 𝔰.G₁) {f₁ : 𝔰.G₁} (hf₁ : f₁ ∈ besselFixer)
    (U : GL (Fin 𝔰.ϱ) ℂ) {α : (𝔰.FrameCoord → ℝ) → GL (Fin 𝔰.ϱ) ℂ}
    {β : (𝔰.FrameCoord → ℝ) → Fin 𝔰.ϱ → ℂ} {U' : Set (𝔰.FrameCoord → ℝ)} (hU' : IsOpen U')
    (hα : ∀ y ∈ U', (α y : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = blockCLM (1 + frameCoordEquiv 𝔰 y))
    (hβ : ∀ y ∈ U', β y = columnCLM (frameCoordEquiv 𝔰 y))
    (hu : ∀ y ∈ U', IsUnit (1 + topPart (frameCoordEquiv 𝔰 y)))
    {P : ℝ} (hP : 8 ≤ P) (h_cell : ∀ y ∈ U', IsBoundedInCell (perpChart Z y) P)
    {𝔅 : Set 𝔰.FixerFactors} {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    (h𝔵 : ∀ ω ∈ 𝔅, ∀ d, ∀ y ∈ U', ∀ d' c',
      ‖((liftColumn (β y) * (f₁ * conjShift U ω) * leviElement (α y) : 𝔰.G₁) : 𝕄)‖ ^ 2 *
          (P ^ 43 * ‖perpChartDeriv Z y d‖) +
        ‖parabLetter (α y) (β y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
          (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ ≤ 𝔵 d d' c') :
    ∀ ω ∈ 𝔅, ∀ d x t', update x d t' ∈ U' →
      ∃ A' : 𝕄,
        HasDerivAt (fun s' : ℝ ↦ ((rotLift Z s₁ f₁ U α β (update x d s') ω : 𝔰.G₁) : 𝕄))
          ((rotLift Z s₁ f₁ U α β (update x d t') ω : 𝔰.G₁) * A') t' ∧
        ∀ d' c', ‖A' d' c'‖ ≤ 𝔵 d d' c' := by
  intro ω hω d x t ht
  set y := update x d t with hy
  have hKm : f₁ * conjShift U ω ∈ besselFixer := mul_mem hf₁ (conjShift_mem U ω)
  have hup : HasDerivAt (fun s ↦ update x d s) (Pi.single d 1) t := hasDerivAt_update x d t
  have hev : ∀ᶠ s in nhds t, update x d s ∈ U' :=
    (continuous_const.update d continuous_id).continuousAt.preimage_mem_nhds (hU'.mem_nhds ht)
  have hF : HasDerivAt (fun s ↦ frameCoordEquiv 𝔰 (update x d s))
      (frameCoordEquiv 𝔰 (Pi.single d 1)) t :=
    (frameCoordEquiv 𝔰).hasFDerivAt.comp_hasDerivAt t hup
  have hp : HasDerivAt (fun s ↦ perpChart Z (update x d s)) (perpChartDeriv Z y d) t :=
    hasDerivAt_perpChart Z hF (topPartCLM.hasFDerivAt.comp_hasDerivAt t hF) (by simpa using hu y ht)
  have ha : HasDerivAt (fun s ↦ (α (update x d s) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))
      (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) t := by
    have h := blockCLM.hasFDerivAt.comp_hasDerivAt t (hF.const_add 1)
    refine h.congr_of_eventuallyEq (hev.mono fun s hs ↦ ?_)
    simp [hα _ hs]
  have hb : HasDerivAt (fun s ↦ β (update x d s))
      (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) t := by
    have h := columnCLM.hasFDerivAt.comp_hasDerivAt t hF
    refine h.congr_of_eventuallyEq (hev.mono fun s hs ↦ ?_)
    simp [hβ _ hs]
  obtain ⟨X, hXn, hA⟩ := exists_hasLogDerivAt_parabLift_split hKm hP hp (h_cell y ht) hb ha
  have hA' := hA.const_mul s₁
  have hrw : ∀ z ∈ U', ∀ ω', rotLift Z s₁ f₁ U α β z ω' =
      s₁ * (gramSection (perpChart Z z) * liftColumn (β z) * (f₁ * conjShift U ω') *
        leviElement (α z)) := by
    intro z hz ω'
    rw [rotLift, perpChart, parabFrame_eq_one_add_topPart (hα z hz) (hβ z hz)]
  have e : ∀ᶠ s in nhds t, ((rotLift Z s₁ f₁ U α β (update x d s) ω : 𝔰.G₁) : 𝕄) =
      ((s₁ * (gramSection (perpChart Z (update x d s)) * liftColumn (β (update x d s)) *
        (f₁ * conjShift U ω) * leviElement (α (update x d s))) : 𝔰.G₁) : 𝕄) :=
    hev.mono fun s hs ↦ by rw [hrw _ hs]
  have hD := (show HasLogDerivAt _ _ t from hA')
  unfold HasLogDerivAt at hD
  simp only [← hy] at hD
  rw [← hrw y ht] at hD
  refine ⟨_, hD.congr_of_eventuallyEq e, fun d' c' ↦ ?_⟩
  calc _ ≤ ‖(((liftColumn (β y) * (f₁ * conjShift U ω) * leviElement (α y))⁻¹ : 𝔰.G₁) * X *
            ((liftColumn (β y) * (f₁ * conjShift U ω) * leviElement (α y) : 𝔰.G₁) : 𝕄)) d' c'‖ +
          ‖parabLetter (α y) (β y) (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
            (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ := by
        rw [Matrix.add_apply]; exact norm_add_le _ _
    _ ≤ _ := add_le_add ((norm_apply_le_l2_opNorm _ _ _).trans
          ((norm_conj_val_le _ X).trans (by gcongr))) le_rfl
    _ ≤ 𝔵 d d' c' := h𝔵 ω hω d y ht d' c'

/-- **(H-box) for the rotated lift**: the same constant as the unrotated reordered lift at the
rotated base `Z = diag(a) κ` (the fibre integral only sees the frame Gram matrix, `ℓ₀` costs
`|det U₀|^{2k+2ϱ} = 1`). -/
theorem hBox_rotLift {a : Fin (𝔰.ϱ + 1) → ℝ} (ha : ∀ i, 0 < a i) {κ : 𝔰.FrameMatrix}
    (hκ : κ * κᴴ = 1) (hZ : diagonal (fun i ↦ (a i : ℂ)) * κ ∈ 𝔰.openCell)
    {ε : 𝔰.FrameCoord → ℝ} (h_all : 16 * ((𝔰.ϱ : ℝ) + 1) * ∑ d, ε d ≤ 1)
    (h_last : (∑ b, (ε (0, 𝔰.top, b) + ε (1, 𝔰.top, b))) *
        (16 / 15 * ‖(diagonal (fun i ↦ (a i : ℂ)) * κ)⁻¹‖) ≤
      oneSubNormSqInvCorner (diagonal (fun i ↦ (a i : ℂ)) * κ) / 12)
    {s₁ f₁ : 𝔰.G₁} (hs₁ : s₁ ∈ besselFixer) (hf₁ : f₁ ∈ besselFixer)
    (U : GL (Fin 𝔰.ϱ) ℂ) (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1)
    (α : (𝔰.FrameCoord → ℝ) → GL (Fin 𝔰.ϱ) ℂ) (β : (𝔰.FrameCoord → ℝ) → Fin 𝔰.ϱ → ℂ)
    {J : ENNReal} (hJ_top : J ≠ ⊤)
    (hJ : ∀ x ∈ Set.Icc 0 ε,
      ENNReal.ofReal (‖((α x : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) ≤ J)
    (𝔅 : Set 𝔰.FixerFactors) (w : 𝔰.G₁ → ENNReal) (hw : Measurable w)
    (hw_inv : besselS.FixesLeft w) :
    ∫⁻ x in Set.Icc 0 ε, ∫⁻ ω in 𝔅,
        w (rotLift (diagonal (fun i ↦ (a i : ℂ)) * κ) s₁ f₁ U α β x ω)
        ∂𝔰.fixerMeasure (gramDiscReal (diagonal (fun i ↦ (a i : ℂ)) * κ) / 2) ≤
      J * (ENNReal.ofReal ((‖(diagonal (fun i ↦ (a i : ℂ)) * κ).det‖ ^ (2 * (𝔰.ϱ + 1)))⁻¹) *
        ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
          Real.pi * (a p.1.2 / (7 * ((𝔰.ϱ : ℝ) + 1) * a p.1.1)) ^ 2)) *
        ∫⁻ γ : 𝔰.G₁, w γ ∂besselQuotMeasure := by
  set Z := diagonal (fun i ↦ (a i : ℂ)) * κ with hZ_def
  set c := gramDiscReal Z / 2
  set σ₀ : (𝔰.FrameCoord → ℝ) → 𝔰.G₁ := fun x ↦
    gramSection (Z * (1 + frameCoordEquiv 𝔰 x) * (parabFrame (α x) (β x))⁻¹) *
      liftColumn (β x) * f₁ with hσ₀
  have hdetU : ENNReal.ofReal (‖((U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)).det‖ ^ (2 * 𝔰.k + 2 * 𝔰.ϱ)) =
      1 := by
    rw [norm_det_eq_one_of_unitary hU, one_pow, ENNReal.ofReal_one]
  -- pointwise in `x`: drop `s₁`, enlarge `𝔅`, move `ℓ₀` through `k_ω`
  have hpt : ∀ x, ∫⁻ ω in 𝔅, w (rotLift Z s₁ f₁ U α β x ω) ∂𝔰.fixerMeasure c ≤
      ∫⁻ ω, w (σ₀ x * 𝔰.fixerShift ω * leviElement (α x)) ∂𝔰.fixerMeasure c := by
    intro x
    have e1 : ∀ ω, w (rotLift Z s₁ f₁ U α β x ω) =
        w (σ₀ x * (leviElement U)⁻¹ * (𝔰.fixerShift ω * leviElement U) * leviElement (α x)) := by
      intro ω
      simp only [rotLift, conjShift, σ₀]
      rw [hw_inv _ (mem_besselS_of_mem_besselFixer hs₁)]
      congr 1; group
    have hL := lintegral_fixerMeasure_mul_leviElement U c
      (w := fun g ↦ w (σ₀ x * (leviElement U)⁻¹ * g * leviElement (α x)))
      (hw.comp ((measurable_const_mul _).mul_const _))
    rw [hdetU, one_mul] at hL
    calc _ ≤ ∫⁻ ω, w (rotLift Z s₁ f₁ U α β x ω) ∂𝔰.fixerMeasure c :=
          setLIntegral_le_lintegral _ _
      _ = _ := by
          rw [lintegral_congr fun ω ↦ e1 ω, hL]
          refine lintegral_congr fun ω ↦ ?_
          simp only [mul_assoc, inv_mul_cancel_left]
  have hbox := hBox_reordered (σ₀ := σ₀) measurableSet_Icc hJ_top hJ Set.univ hw (𝔳 :=
      ENNReal.ofReal ((‖Z.det‖ ^ (2 * (𝔰.ϱ + 1)))⁻¹) *
        ENNReal.ofReal (∏ p : {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2},
          Real.pi * (a p.1.2 / (7 * ((𝔰.ϱ : ℝ) + 1) * a p.1.1)) ^ 2)) (c := c) (by
    have h := hBox_chart_lift ha hκ hZ h_all h_last
      (σ := fun x ↦ σ₀ x * leviElement (α x)) (fun x hx ↦ ?_) Set.univ w hw hw_inv
    · simpa only [Measure.restrict_univ] using h
    · have hY := (chart_mem_openCell hZ h_all h_last hx).1
      have e2 : σ₀ x * leviElement (α x) =
          gramSection (Z * (1 + frameCoordEquiv 𝔰 x) * (parabFrame (α x) (β x))⁻¹) * f₁ *
            liftColumn (β x) * leviElement (α x) := by
        simp only [σ₀, mul_assoc, liftColumn_mul_of_mem_besselFixer hf₁]
      rw [e2, realFrameGram_mul_liftColumn_mul_leviElement,
        (realFrameGram_mul_of_mem_besselFixer _ hf₁).2, ← realFrameGram_mul_liftColumn_mul_leviElement]
      exact realFrameGram_parabLift hY _ _)
  simp only [Measure.restrict_univ] at hbox
  calc _ ≤ ∫⁻ x in Set.Icc 0 ε, ∫⁻ ω, w (σ₀ x * 𝔰.fixerShift ω * leviElement (α x))
        ∂𝔰.fixerMeasure c := lintegral_mono fun x ↦ hpt x
    _ ≤ _ := hbox

/-! ## The eigen-column envelope of the translated weight -/

/-! ## The last row of the chart, and `𝗀` under the rotation -/

section LastRow

lemma frameCoordEquiv_single_castSucc_eq_zero {d : 𝔰.FrameCoord} (hd : lastRow 𝔰 d)
    (i : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    frameCoordEquiv 𝔰 (Pi.single d 1) (Fin.castSucc i) b = 0 := by
  have h : (Fin.castSucc i, b) ≠ d.2 := fun h ↦
    Fin.castSucc_ne_last i ((congrArg Prod.fst h).trans hd)
  simp [frameCoordEquiv_single_apply, h]

lemma blockCLM_single_lastRow {d : 𝔰.FrameCoord} (hd : lastRow 𝔰 d) :
    blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) = 0 := by
  ext i j
  exact frameCoordEquiv_single_castSucc_eq_zero hd i _

lemma columnCLM_single_lastRow {d : 𝔰.FrameCoord} (hd : lastRow 𝔰 d) :
    columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)) = 0 := by
  funext i
  exact frameCoordEquiv_single_castSucc_eq_zero hd i _

lemma parabLetter_zero (a : GL (Fin 𝔰.ϱ) ℂ) (b : Fin 𝔰.ϱ → ℂ) : parabLetter a b 0 0 = 0 := by
  have hv : colVec (0 : Fin 𝔰.ϱ → ℂ) = 0 := by ext; simp [colVec]
  simp [parabLetter, colLie, colP, colQ, leviLie, hv]

/-- **The L3b section-derivative bound on the last row**:
at a last-row coordinate the letter `ξ_d` vanishes, and the (H-der) lower bound of the envelope is
at most `‖h‖² P⁴³ ‖Z‖ ‖M⁻¹‖` (`∂_d Y⊥ = Z F(e_d) M⁻¹`, `norm_perpChartDeriv_last_le`). This is the
last-row envelope `𝔵_⊥` charged as `𝔎_⊥ = perpConst` in `LetterData`. -/
lemma lastRow_envelope_le (Z : 𝔰.FrameMatrix) (y : 𝔰.FrameCoord → ℝ) {d : 𝔰.FrameCoord}
    (hd : lastRow 𝔰 d) (h : 𝕄) (a : GL (Fin 𝔰.ϱ) ℂ) (b : Fin 𝔰.ϱ → ℂ) {P : ℝ} (hP : 0 ≤ P)
    (d' c' : 𝔰.BesselIndex) :
    ‖h‖ ^ 2 * (P ^ 43 * ‖perpChartDeriv Z y d‖) +
        ‖parabLetter a b (columnCLM (frameCoordEquiv 𝔰 (Pi.single d 1)))
          (blockCLM (frameCoordEquiv 𝔰 (Pi.single d 1))) d' c'‖ ≤
      ‖h‖ ^ 2 * (P ^ 43 * (‖Z‖ * ‖(1 + topPart (frameCoordEquiv 𝔰 y))⁻¹‖)) := by
  rw [columnCLM_single_lastRow hd, blockCLM_single_lastRow hd, parabLetter_zero]
  simp only [Matrix.zero_apply, norm_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_perpChartDeriv_last_le Z y hd) (by positivity)) (sq_nonneg _)

lemma leviFrame_last_apply (V : GL (Fin 𝔰.ϱ) ℂ) (k : Fin (𝔰.ϱ + 1)) :
    leviFrame V (Fin.last 𝔰.ϱ) k = if k = Fin.last 𝔰.ϱ then 1 else 0 := by
  have hne (m : Fin 𝔰.ϱ) : (Fin.last 𝔰.ϱ = Fin.castSucc m) ↔ False :=
    ⟨fun h ↦ Fin.castSucc_ne_last m h.symm, False.elim⟩
  cases k using Fin.lastCases <;>
    simp [leviFrame, inclMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_ne_last, hne]

lemma leviFrame_mul_apply_last (V : GL (Fin 𝔰.ϱ) ℂ) (W : 𝔰.FrameMatrix) (j : Fin (𝔰.ϱ + 1)) :
    (leviFrame V * W) (Fin.last 𝔰.ϱ) j = W (Fin.last 𝔰.ϱ) j := by
  simp [Matrix.mul_apply, leviFrame_last_apply]

lemma leviFrame_one : leviFrame (1 : GL (Fin 𝔰.ϱ) ℂ) = 1 := by
  simp [leviFrame]

lemma leviFrame_inv_eq (V : GL (Fin 𝔰.ϱ) ℂ) : (leviFrame V)⁻¹ = leviFrame V⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [leviFrame_mul, mul_inv_cancel, leviFrame_one])

lemma invCorner_mul_leviFrame (Z : 𝔰.FrameMatrix) (V : GL (Fin 𝔰.ϱ) ℂ) :
    invCorner (Z * leviFrame V) = invCorner Z := by
  rw [invCorner, Matrix.mul_inv_rev, leviFrame_inv_eq, leviFrame_mul_apply_last]
  rfl

lemma leviFrame_conjTranspose (U : GL (Fin 𝔰.ϱ) ℂ)
    (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1) : (leviFrame U)ᴴ = leviFrame U⁻¹ := by
  have hinv : ((U⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = (U : Matrix _ _ ℂ)ᴴ :=
    Units.inv_eq_of_mul_eq_one_left hU
  simp [leviFrame, conjTranspose_add, conjTranspose_mul, Matrix.mul_assoc, hinv, conjTranspose_sub]

lemma norm_det_leviFrame (U : GL (Fin 𝔰.ϱ) ℂ)
    (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1) : ‖(leviFrame U).det‖ = 1 := by
  have h : (leviFrame U * (leviFrame U)ᴴ).det = 1 := by
    rw [leviFrame_conjTranspose U hU, leviFrame_mul, mul_inv_cancel, leviFrame_one, det_one]
  rw [det_mul, det_conjTranspose] at h
  change _ * (starRingEnd ℂ) _ = 1 at h
  rw [Complex.mul_conj'] at h
  have h2 : ‖(leviFrame U).det‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- **`𝗀(Z₀ D) = 𝗀(Z₀)`** for the rotation `D = leviFrame U₀` (`U₀` unitary): `|det D| = 1` and
`D⁻¹ = leviFrame U₀⁻¹` has last row `e_lastᵀ`, so `invCorner` is unchanged. So the capture radius
`c = 𝗀(Z)/2` of the rotated cover is that of the unrotated base. -/
theorem gramDiscReal_mul_leviFrame {Z : 𝔰.FrameMatrix} (hdet : Z.det ≠ 0) (U : GL (Fin 𝔰.ϱ) ℂ)
    (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1) :
    gramDiscReal (Z * leviFrame U) = gramDiscReal Z := by
  have hD := det_leviFrame_ne_zero U
  rw [gramDiscReal_eq_norm_det_sq_mul (by rw [det_mul]; exact mul_ne_zero hdet hD),
    gramDiscReal_eq_norm_det_sq_mul hdet, det_mul, norm_mul, norm_det_leviFrame U hU, mul_one]
  unfold oneSubNormSqInvCorner
  rw [invCorner_mul_leviFrame]

/-- The rotation keeps the open cell: `Z₀ D ∈ Ω ↔ Z₀ ∈ Ω`. -/
lemma mul_leviFrame_mem_openCell_iff {Z : 𝔰.FrameMatrix} (U : GL (Fin 𝔰.ϱ) ℂ)
    (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1) :
    Z * leviFrame U ∈ 𝔰.openCell ↔ Z ∈ 𝔰.openCell := by
  simp only [mem_openCell, invCorner_mul_leviFrame, det_mul, mul_ne_zero_iff,
    det_leviFrame_ne_zero U, ne_eq, not_false_eq_true, and_true]

end LastRow

/-! ## Equivariance of the section under the Levi frame -/

section SectionEquivariance

open Fin

lemma leviFrame_mul_diagLast (U : GL (Fin 𝔰.ϱ) ℂ) (x : ℂ) :
    leviFrame U * diagLast (𝔰 := 𝔰) x = diagLast x * leviFrame U := by
  ext i j
  cases i using lastCases <;> cases j using lastCases <;>
    simp [leviFrame, diagLast, inclMatrix, Matrix.mul_apply, Matrix.one_apply, diagonal_apply,
      castSucc_ne_last, (castSucc_ne_last _).symm]

lemma dualFrameCols_conj_mul_self : 𝔰.dualFrameColsᴴ * 𝔰.dualFrameCols = 1 := by
  ext i j
  cases i using lastCases <;> cases j using lastCases <;>
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, castSucc_ne_last,
      (castSucc_ne_last _).symm]

lemma frameCols_conj_mul_dual : 𝔰.frameColsᴴ * 𝔰.dualFrameCols = 0 := by
  ext i j
  cases i using lastCases <;> cases j using lastCases <;>
    simp [inclMatrix, Matrix.mul_apply, castSucc_ne_last, (castSucc_ne_last _).symm]

lemma leviMatrix_eq_frame {U : GL (Fin 𝔰.ϱ) ℂ}
    (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1) :
    leviMatrix U = 1 + 𝔰.frameCols * (leviFrame U - 1) * 𝔰.frameColsᴴ +
      𝔰.dualFrameCols * (leviFrame U - 1) * 𝔰.dualFrameColsᴴ := by
  have hinv : ((U⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = (U : Matrix _ _ ℂ)ᴴ :=
    Units.inv_eq_of_mul_eq_one_left hU
  ext i j
  rcases i with a | k | a <;> rcases j with b | l | b <;>
    simp [leviMatrix, leviFrame, hinv, Matrix.mul_apply, inclMatrix, Matrix.one_apply,
      Shape.besselFrame, Matrix.sub_apply, Fin.sum_univ_castSucc, castSucc_ne_last,
      (castSucc_ne_last _).symm]

private lemma sectionMatrix_mul_aux (Z D E : 𝔰.FrameMatrix) (hDE : D * E = 1) (hED : E * D = 1)
    (hDh : Dᴴ = E) (hcD : ∀ x : ℂ, D * diagLast (𝔰 := 𝔰) x = diagLast x * D)
    (hcE : ∀ x : ℂ, E * diagLast (𝔰 := 𝔰) x = diagLast x * E)
    (hc1 : invCorner (Z * D) = invCorner Z) :
    sectionMatrix (Z * D) (Z * D)ᴴ = sectionMatrix Z Zᴴ *
      (1 + 𝔰.frameCols * (D - 1) * 𝔰.frameColsᴴ + 𝔰.dualFrameCols * (D - 1) * 𝔰.dualFrameColsᴴ) := by
  have hDi : D⁻¹ = E := Matrix.inv_eq_right_inv hDE
  have hEi : E⁻¹ = D := Matrix.inv_eq_right_inv hED
  have hZD : (Z * D)ᴴ = E * Zᴴ := by rw [conjTranspose_mul, hDh]
  have hinv1 : (Z * D)⁻¹ = E * Z⁻¹ := by rw [Matrix.mul_inv_rev, hDi]
  have hinv2 : (E * Zᴴ)⁻¹ = Zᴴ⁻¹ * D := by rw [Matrix.mul_inv_rev, hEi]
  have hc2 : invCorner (E * Zᴴ) = invCorner Zᴴ := by
    rw [← hZD, invCorner_conjTranspose, invCorner_conjTranspose, hc1]
  have hmid : D * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * E = 1 - diagLast 2⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hcD, Matrix.sub_mul, Matrix.mul_assoc, hDE, Matrix.mul_one]
  have hmid' : E * (1 - diagLast (𝔰 := 𝔰) 2⁻¹) * D = 1 - diagLast 2⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hcE, Matrix.sub_mul, Matrix.mul_assoc, hED, Matrix.mul_one]
  have h0 : E * (diagLast (𝔰 := 𝔰) 0 - 1) * D = diagLast 0 - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hcE, Matrix.sub_mul, Matrix.mul_assoc, hED, Matrix.mul_one]
  have hY1 : sectionCoeff (Z * D) (Z * D)ᴴ = sectionCoeff Z Zᴴ := by
    have hin : diagLast 0 * (Zᴴ⁻¹ * D) * (1 - diagLast 2⁻¹) * (E * Z⁻¹) * diagLast 2 =
        diagLast (𝔰 := 𝔰) 0 * Zᴴ⁻¹ * (1 - diagLast 2⁻¹) * Z⁻¹ * diagLast 2 := by
      conv_rhs => rw [← hmid]
      simp only [Matrix.mul_assoc]
    rw [sectionCoeff, sectionCoeff, hZD, hinv1, hinv2, hin]
  have hY2 : sectionCoeff (E * Zᴴ) (Z * D) = E * sectionCoeff Zᴴ Z * D := by
    have hin : diagLast 0 * (E * Z⁻¹) * (1 - diagLast 2⁻¹) * (Zᴴ⁻¹ * D) * diagLast 2 =
        E * (diagLast (𝔰 := 𝔰) 0 * Z⁻¹ * (1 - diagLast 2⁻¹) * Zᴴ⁻¹ * diagLast 2) * D := by
      simp only [Matrix.mul_assoc]
      rw [← hcD, ← Matrix.mul_assoc (diagLast 0) E, ← hcE]
      simp only [Matrix.mul_assoc]
    rw [sectionCoeff, sectionCoeff, hinv1, hinv2, hin,
      Matrix.mul_sub E (diagLast 0 - 1) (diagLast 0 * Z⁻¹ * (1 - diagLast 2⁻¹) * Zᴴ⁻¹ * diagLast 2),
      Matrix.sub_mul (E * (diagLast 0 - 1)), h0]
  have hS : sectionFrame (Z * D) (Z * D)ᴴ = sectionFrame Z Zᴴ * D := by
    rw [sectionFrame, sectionFrame, hY1, hZD, hc1, hc2, ← Matrix.mul_assoc]
  have hs : invCorner (Z * D) * invCorner (Z * D)ᴴ = invCorner Z * invCorner Zᴴ := by
    rw [invCorner_conjTranspose, invCorner_conjTranspose, hc1]
  rw [sectionMatrix, sectionMatrix, hS, hs, hZD, hY2, hinv2]
  set d := diagLast (𝔰 := 𝔰) (1 - invCorner Z * invCorner Zᴴ).sqrt⁻¹
  have hDd (X : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) : D * (d * X) = d * (D * X) := by
    rw [← Matrix.mul_assoc, hcD, Matrix.mul_assoc]
  have hDE' (X : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) : D * (E * X) = X := by
    rw [← Matrix.mul_assoc, hDE, Matrix.one_mul]
  have hFF (X : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) : 𝔰.frameColsᴴ * (𝔰.frameCols * X) = X := by
    rw [← Matrix.mul_assoc, conjTranspose_frameCols_mul_self, Matrix.one_mul]
  have hGG (X : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) :
      𝔰.dualFrameColsᴴ * (𝔰.dualFrameCols * X) = X := by
    rw [← Matrix.mul_assoc, dualFrameCols_conj_mul_self, Matrix.one_mul]
  have hFG (X : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) :
      𝔰.frameColsᴴ * (𝔰.dualFrameCols * X) = 0 := by
    rw [← Matrix.mul_assoc, frameCols_conj_mul_dual, Matrix.zero_mul]
  have hGF (X : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ) :
      𝔰.dualFrameColsᴴ * (𝔰.frameCols * X) = 0 := by
    rw [← Matrix.mul_assoc, ← conjTranspose_conjTranspose 𝔰.frameCols, ← conjTranspose_mul,
      frameCols_conj_mul_dual, conjTranspose_zero, Matrix.zero_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_one, Matrix.one_mul, hFF, hGG, hFG, hGF, hDE', hDd, Matrix.mul_zero, Matrix.zero_mul]
  abel

/-- **Equivariance of the section under the Levi frame**: for unitary `U`,
`sectionMatrix (Z D) (Z D)ᴴ = sectionMatrix Z Zᴴ · ℓ(U)`, `D = leviFrame U`. -/
theorem sectionMatrix_mul_leviFrame (Z : 𝔰.FrameMatrix) {U : GL (Fin 𝔰.ϱ) ℂ}
    (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1) :
    sectionMatrix (Z * leviFrame U) (Z * leviFrame U)ᴴ = sectionMatrix Z Zᴴ * leviMatrix U := by
  rw [leviMatrix_eq_frame hU]
  exact sectionMatrix_mul_aux Z (leviFrame U) (leviFrame U⁻¹)
    (by rw [leviFrame_mul, mul_inv_cancel, leviFrame_one])
    (by rw [leviFrame_mul, inv_mul_cancel, leviFrame_one]) (leviFrame_conjTranspose U hU)
    (leviFrame_mul_diagLast U) (leviFrame_mul_diagLast U⁻¹) (invCorner_mul_leviFrame Z U)

/-- **`γ_{Z D} = γ_Z ℓ(U)`** for `Z ∈ Ω`, `D = leviFrame U`, `U` unitary. -/
theorem gramSection_mul_leviFrame {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {U : GL (Fin 𝔰.ϱ) ℂ}
    (hU : (U : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * U = 1) :
    gramSection (Z * leviFrame U) = gramSection Z * leviElement U := by
  have hZD : Z * leviFrame U ∈ 𝔰.openCell := (mul_leviFrame_mem_openCell_iff U hU).2 hZ
  apply Subtype.ext; apply Units.ext
  change ((gramSection (Z * leviFrame U) : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) =
    ((gramSection Z : GL 𝔰.BesselIndex ℂ) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * leviMatrix U
  rw [coe_gramSection hZD, coe_gramSection hZ, sectionMatrix_mul_leviFrame Z hU]

end SectionEquivariance

/-! ## Norm bounds for the lift element -/

local notation "𝕃" => Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ

lemma norm_one_fin_le : ‖(1 : 𝕃)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin 𝔰.ϱ) with h | h
  · simp [Subsingleton.elim (1 : 𝕃) 0]
  · rw [norm_one]

lemma leviMatrix_inv_mul (α : GL (Fin 𝔰.ϱ) ℂ) : leviMatrix α⁻¹ * leviMatrix α = 1 := by
  have h1 := GL_inv_mul α
  have h2 : ((α : 𝕃))ᴴ * ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃)ᴴ = 1 := by
    rw [← conjTranspose_mul, h1, conjTranspose_one]
  have h2' : ((α : 𝕃))ᴴ * ((α : 𝕃)⁻¹)ᴴ = 1 := by
    rw [← Matrix.coe_units_inv]; exact h2
  simp [leviMatrix, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
    Matrix.add_mul, inclMatrix_gram_mul_eq_self, inclMatrix_gram_mul_eq_zero]
  rw [← Matrix.mul_assoc ((α : 𝕃))ᴴ, h2', Matrix.one_mul]
  abel

lemma leviElement_inv (α : GL (Fin 𝔰.ϱ) ℂ) : (leviElement α)⁻¹ = leviElement α⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  refine Subtype.ext (Units.ext ?_)
  exact leviMatrix_inv_mul α

lemma norm_fin_unitary_le {U : 𝕃} (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h : ‖U‖ * ‖U‖ = ‖(1 : 𝕃)‖ := by rw [← hU, l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg U, norm_one_fin_le (𝔰 := 𝔰)]

lemma norm_leviMatrix_le (α : GL (Fin 𝔰.ϱ) ℂ) :
    ‖leviMatrix α‖ ≤ 1 + ‖(α : 𝕃) - 1‖ + ‖((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃) - 1‖ := by
  unfold leviMatrix
  have hd : ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃)ᴴ - 1 = (((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃) - 1)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one]
  rw [hd]
  grw [norm_add_le, norm_add_le, norm_one,
    norm_conj_le norm_isotropicCols_le (by rw [l2_opNorm_conjTranspose]; exact norm_isotropicCols_le),
    norm_conj_le norm_dualCols_le (by rw [l2_opNorm_conjTranspose]; exact norm_dualCols_le),
    l2_opNorm_conjTranspose]

lemma GL_inv_eq_conjTranspose {U : GL (Fin 𝔰.ϱ) ℂ} (hU : (U : 𝕃)ᴴ * U = 1) :
    ((U⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃) = (U : 𝕃)ᴴ := by
  calc ((U⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃) = (U : 𝕃)ᴴ * U * ((U⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃) := by
        rw [hU, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, GL_mul_inv, Matrix.mul_one]

/-- `‖ℓ(U)‖ ≤ 5` for unitary `U`. -/
lemma norm_leviMatrix_unitary_le {U : GL (Fin 𝔰.ϱ) ℂ} (hU : (U : 𝕃)ᴴ * U = 1) :
    ‖leviMatrix U‖ ≤ 5 := by
  have hU' : (U : 𝕃) * (U : 𝕃)ᴴ = 1 := mul_eq_one_comm.1 hU
  have h1 := norm_fin_unitary_le hU
  have h2 : ‖((U⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃)‖ ≤ 1 := by
    rw [GL_inv_eq_conjTranspose hU, l2_opNorm_conjTranspose]; exact h1
  have h0 := norm_one_fin_le (𝔰 := 𝔰)
  grw [norm_leviMatrix_le, norm_sub_le, norm_sub_le, h1, h2, h0]
  norm_num

/-- `‖ℓ(U)⁻¹‖ ≤ 5` for unitary `U`. -/
lemma norm_leviElement_inv_unitary_le {U : GL (Fin 𝔰.ϱ) ℂ} (hU : (U : 𝕃)ᴴ * U = 1) :
    ‖(((leviElement U)⁻¹ : 𝔰.G₁) : 𝕄)‖ ≤ 5 := by
  rw [leviElement_inv]
  refine norm_leviMatrix_unitary_le ?_
  rw [GL_inv_eq_conjTranspose hU, conjTranspose_conjTranspose]
  exact mul_eq_one_comm.1 hU

/-- `‖n(β)‖ ≤ 1 + 2‖β‖ + ‖β‖²/2`. -/
lemma norm_colN_le (β : Fin 𝔰.ϱ → ℂ) :
    ‖colN β‖ ≤ 1 + 2 * ‖colVec β‖ + ‖colVec β‖ ^ 2 / 2 := by
  unfold colN
  have h1 := norm_colP_le β; have h2 := norm_colQ_le β
  have hn : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  grw [norm_add_le, norm_add_le, norm_add_le, norm_one, norm_smul, hn, l2_opNorm_mul,
    l2_opNorm_conjTranspose, h1, h2]
  nlinarith [norm_nonneg (colVec β)]

/-- The entry sum of the chart coordinates. -/
def entrySum (y : 𝔰.FrameCoord → ℝ) : ℝ := ∑ a, ∑ b, ‖frameCoordEquiv 𝔰 y a b‖

lemma entrySum_le (y : 𝔰.FrameCoord → ℝ) : entrySum y ≤ ∑ d, |y d| := by
  unfold entrySum
  calc ∑ a, ∑ b, ‖frameCoordEquiv 𝔰 y a b‖ ≤ ∑ a, ∑ b, (|y (0, a, b)| + |y (1, a, b)|) := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [frameCoordEquiv_apply]
        grw [norm_add_le, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = ∑ d, |y d| := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_prod_type,
          Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_add_distrib

lemma sum_castSucc_le {f : Fin (𝔰.ϱ + 1) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin 𝔰.ϱ, f (Fin.castSucc i) ≤ ∑ i, f i := by
  rw [Fin.sum_univ_castSucc]; linarith [hf (Fin.last _)]

lemma norm_blockCLM_le (y : 𝔰.FrameCoord → ℝ) :
    ‖blockCLM (frameCoordEquiv 𝔰 y)‖ ≤ entrySum y := by
  grw [l2_opNorm_le_sum_norm]
  unfold entrySum
  refine le_trans ?_ (sum_castSucc_le fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact Finset.sum_le_sum fun a _ ↦ sum_castSucc_le (f := fun b ↦ ‖frameCoordEquiv 𝔰 y _ b‖)
    fun _ ↦ norm_nonneg _

lemma norm_colVec_le_sum (β : Fin 𝔰.ϱ → ℂ) : ‖colVec β‖ ≤ ∑ i, ‖β i‖ := by
  have h : colVec β = ∑ i, single i () (β i) := by
    ext i u; simp [colVec, Matrix.sum_apply, single_apply]
  rw [h]
  grw [norm_sum_le]
  simp only [l2_opNorm_single, le_refl]

lemma norm_colVec_columnCLM_le (y : 𝔰.FrameCoord → ℝ) :
    ‖colVec (columnCLM (frameCoordEquiv 𝔰 y))‖ ≤ entrySum y := by
  grw [norm_colVec_le_sum]
  unfold entrySum
  refine le_trans ?_ (sum_castSucc_le fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact Finset.single_le_sum (f := fun b ↦ ‖frameCoordEquiv 𝔰 y (Fin.castSucc a) b‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (Fin.last _))

lemma blockCLM_one : blockCLM (1 : 𝔰.FrameMatrix) = 1 := by
  ext i j
  change (1 : 𝔰.FrameMatrix) (Fin.castSucc i) (Fin.castSucc j) = (1 : 𝕃) i j
  simp [Matrix.one_apply]

/-- **The Levi factor on a small chart**: `‖α - 1‖ ≤ δ` gives `‖ℓ(α)‖ ≤ 1 + δ + δ/(1-δ)`. -/
lemma norm_leviMatrix_of_le {α : GL (Fin 𝔰.ϱ) ℂ} {δ : ℝ} (h : ‖(α : 𝕃) - 1‖ ≤ δ) (hδ : δ < 1) :
    ‖leviMatrix α‖ ≤ 1 + δ + δ / (1 - δ) := by
  set X : 𝕃 := ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : 𝕃)
  set B : 𝕃 := (α : 𝕃) - 1
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h
  have hXB : X - 1 = -(X * B) := by
    have := GL_inv_mul α
    simp only [B, Matrix.mul_sub, Matrix.mul_one]; rw [this]; abel
  have hX : ‖X‖ ≤ 1 + ‖X‖ * δ := by
    calc ‖X‖ = ‖1 + (X - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : 𝕃)‖ + ‖X * B‖ := by rw [hXB]; grw [norm_add_le, norm_neg]
      _ ≤ 1 + ‖X‖ * δ := by grw [norm_one_fin_le, l2_opNorm_mul, h]
  have hX' : ‖X‖ ≤ 1 / (1 - δ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hXm : ‖X - 1‖ ≤ δ / (1 - δ) := by
    rw [hXB, norm_neg]
    grw [l2_opNorm_mul, hX', h]
    rw [div_mul_eq_mul_div, one_mul]
  grw [norm_leviMatrix_le, h, hXm]

end RealPlace

/-! ## The rotated cover -/

end New
