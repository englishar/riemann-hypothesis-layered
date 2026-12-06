module

public import Strip.New.Strip.Cover.ClassSatDet
public import Strip.New.Strip.Cover.LiftSplitNetInputs
public import Strip.New.Strip.Cover.LiftSplitChart

set_option autoImplicit false

/-! # `split_of_tubeCap86`: the tubeCap net at `eK = 86ϱ+56` (Theorem A exponent)

Copy of `capExp`/`capNet`/`split_of_tubeCap` with `capExp86 = T⁶ρ^{86ϱ+56}`, which is what
`det_dualGram_le_of_base_slice_num1` delivers; the net count fits via `fit_arith86`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-- `T⁶ρ^{86ϱ+56}`, the Theorem A per-point determinant bound. -/
@[irreducible] def capExp86 (D : Data P) (γ : D.shape.G₁) : ℝ :=
  T D γ ^ 6 * ρ D ^ (86 * D.shape.ϱ + 56)

lemma capExp86_eq : capExp86 D γ = T D γ ^ 6 * ρ D ^ (86 * D.shape.ϱ + 56) := by
  unfold capExp86; rfl

lemma one_le_capExp86 (hT : 1 ≤ T D γ) : 1 ≤ capExp86 D γ :=
  capExp86_eq (D := D) (γ := γ) ▸
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT) (one_le_pow₀ (one_le_ρ D))

lemma exists_capNet86 (hT : 1 ≤ T D γ) :
    ∃ N : Finset Mϱ, LoewnerNet D.shape.ϱ (Real.log (capExp86 D γ)) N ∧
      (N.card : ℝ) ≤ T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2) :=
  exists_loewnerNet_slack hT (one_le_capExp86 hT) capExp86_eq.le
    (by rw [n_eq]; exact fit_arith86 _)

/-- The tubeCap Löwner net at `κ = log(T⁶ρ^{86ϱ+56})`. -/
def capNet86 (hT : 1 ≤ T D γ) : Finset Mϱ := (exists_capNet86 hT).choose

lemma capNet86_net (hT : 1 ≤ T D γ) :
    LoewnerNet D.shape.ϱ (Real.log (capExp86 D γ)) (capNet86 hT) :=
  (exists_capNet86 hT).choose_spec.1

lemma capNet86_card (hT : 1 ≤ T D γ) :
    ((capNet86 hT).card : ℝ) ≤ T D γ ^ (3928 * n D) * ρ D ^ (192 * n D ^ 2) :=
  (exists_capNet86 hT).choose_spec.2

/-- The enumeration of `capNet86`. -/
def capE86 (hT : 1 ≤ T D γ) : Fin (capNet86 hT).card ≃ capNet86 hT :=
  (capNet86 hT).equivFin.symm

variable {v : NumberField.InfinitePlace D.E}

/-- **`split_of_loewnerNet` over tubeCap at eK = 86ϱ+56** (Theorem A). Same named inputs as
`split_of_tubeCapK` (class-chart base `chartBase Q Rw RS`), with `hΩdet` against `capExp86`. -/
def split_of_tubeCap86 (hT : 1 ≤ T D γ) (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    {Ω : Set D.shape.G₁} (s : D.shape.G₁) (s_mem : s ∈ besselS)
    (t : D.shape.FixerFactors → D.shape.G₁) (t_meas : Measurable t)
    (t_mem : ∀ x, t x ∈ besselFixer)
    (shift_eq : ∀ x, γ * t x = s * (gramSection (gsMat B.Z) * D.shape.fixerShift x))
    {Q : Mϱ} (hQ : IsUnit Q.det) {Rw RS : ℝ} (hw : 0 < Rw) (hs : 0 < RS)
    (hA : IsCompact (tubeCap t (twistBase (kTw B) (chartBase (D := D) Q Rw RS)) Ω))
    (hΩdet : ∀ x ∈ twistBase (kTw B) (chartBase (D := D) Q Rw RS), ∀ z ∈ Ω,
      (dualGram ((t x)⁻¹ * z)).det.re ≤ capExp86 D γ)
    (RA : ℝ) (one_le_RA : 1 ≤ RA) (RA_le : RA ≤ T D γ ^ 9)
    (A_norm : ∀ j, ∀ y ∈ tubeCap t (twistBase (kTw B) (chartBase (D := D) Q Rw RS)) Ω,
      ‖((leviElement (netU (capNet86_net hT) (capE86 hT) j))⁻¹ * y : D.shape.G₁).val.val‖ ≤ RA)
    (hAρ : tubeCap t (twistBase (kTw B) (chartBase (D := D) Q Rw RS)) Ω ⊆ frameBox (ρ D))
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (KB : ℝ) (hKn : ∀ ω ∈ twistBase (kTw B) (chartBase (D := D) Q Rw RS),
      ‖((ω.2 : D.shape.G₁) : Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ)‖ ≤ KB)
    (hK0 : 0 ≤ KB) (hK : KB ≤ T D γ ^ 9 * ρ D ^ (4 * n D))
    (hZ : ∀ j, ‖(netCell' B hB (capNet86_net hT) (capE86 hT) hent (isCompact_chartBase hQ Rw RS)
      (volume_chartBase_ne_zero Q hw hs) KB hKn j).Z‖ ≤
      2 * (T D γ * ρ D ^ (4 * n D)))
    {eT eρ : ℕ} (heT : 2 * n D * eT ≤ 1000 * n D) (heρ : 2 * n D * eρ ≤ 200 * n D ^ 2)
    (hdet : ∀ j, (1 + netQ (capE86 hT) j).det.re ≤ T D γ ^ eT * ρ D ^ eρ)
    (tubeMass_le : ∀ j, (D.shape.fixerMeasure (netC B) (twistBase (kTw B) (chartBase (D := D) Q Rw RS)))⁻¹ *
      (netCell' B hB (capNet86_net hT) (capE86 hT) hent (isCompact_chartBase hQ Rw RS)
      (volume_chartBase_ne_zero Q hw hs) KB hKn j).toRotCell.𝔳 *
        tubeMeas (D.filling.besselSystem v) (tubeCap t (twistBase (kTw B) (chartBase (D := D) Q Rw RS)) Ω)
          1 .univ ≤ ENNReal.ofReal (TubeMassBound D v γ)) :
    ClassLiftK D v γ Ω :=
  split_of_loewnerNet hT B hB s s_mem t t_meas t_mem shift_eq (isCompact_chartBase hQ Rw RS)
    (volume_chartBase_ne_zero Q hw hs) _ hA
    (tube_of_tubeCap (measurableSet_twistBase (kTw B) (isCompact_chartBase hQ Rw RS)) t Ω)
    (capNet86_net hT) (capE86 hT)
    (fun y hy ↦ (det_dualGram_le_tubeCap hΩdet y hy).trans
      (Real.exp_log (lt_of_lt_of_le one_pos (one_le_capExp86 hT))).symm.le)
    (capNet86_card hT) RA one_le_RA RA_le A_norm hAρ hent KB hKn hK0 hK hZ heT heρ hdet tubeMass_le

end New.Strip34.Cover
