module

public import Strip.New.Strip.Cover.CanonicalZ0Lift
public import Strip.New.Strip.Cover.ClassSatSplit
public import Strip.New.Strip.Cover.ClassSatDec

set_option autoImplicit false

/-! # Final integration, lift side: the canonical lift on the class-chart base

The canonical-base lift of `CanonicalZ0Lift` (`γ_{Z₀}`, `k₀ = kTw = 1`, `t = fixerShift`), moved
from the raw `baseBall` onto the class-chart base `chartBase Q R_w R_S` and onto the Theorem A
exponent (`split_of_tubeCap86`, `capExp86 = T⁶ρ^{86ϱ+56}`). `R_w`, `R_S` are symbolic.

* `chartBase_frob`: the Frobenius bounds of the chart base (`a = chartRw`, `b = chartRS`);
* `chartK Q R_w R_S = 1 + 2·chartRw + chartRS`, `hKn_canonZ0_chart`;
* **`split86_canonZ0`**: `split_of_tubeCap86` at `B.canonZ0 hB` on `chartBase Q R_w R_S`;
* **`classLiftK86_ofCanonicalZ0`**: its transport to `γ` (`ClassLiftK.ofCanonicalZ0`).
-/

@[expose] public section

noncomputable section

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace Shape New.ShearHaar Matrix Matrix.Norms.L2Operator

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {v : NumberField.InfinitePlace D.E}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ
local notation "𝕄D" => Matrix D.shape.BesselIndex D.shape.BesselIndex ℂ

/-- **The Frobenius bounds of the chart base**: `‖q.1‖_F ≤ chartRw`, `‖H(q)‖_F ≤ chartRS`. -/
theorem chartBase_frob {Q : Mϱ} (hQ : IsUnit Q.det) {Rw RS : ℝ} (hw : 0 ≤ Rw) (hs : 0 ≤ RS) :
    ∀ q ∈ chartBase (D := D) Q Rw RS,
      √(frobSq q.1) ≤ chartRw Q Rw ∧ √(frobSq (unipotentH q)) ≤ chartRS Q Rw RS :=
  fun q hq ↦ baseBall_frob q (chartBase_subset_baseBall hQ hw hs hq)

/-- The lift norm constant on the chart base at `canonZ0`: `1 + 2·chartRw + chartRS`. -/
def chartK (Q : Mϱ) (Rw RS : ℝ) : ℝ := 1 + 2 * chartRw Q Rw + chartRS Q Rw RS

open scoped Matrix.Norms.Frobenius in
lemma chartK_nonneg (Q : Mϱ) {Rw RS : ℝ} (hw : 0 ≤ Rw) (hs : 0 ≤ RS) : 0 ≤ chartK Q Rw RS := by
  have h1 : 0 ≤ chartRw Q Rw := mul_nonneg (norm_nonneg _) hw
  have h2 : 0 ≤ chartRS Q Rw RS :=
    add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hs))
      (div_nonneg (sq_nonneg _) zero_le_two)
  unfold chartK; linarith

/-- **hKn at `canonZ0` on the chart base**. -/
theorem hKn_canonZ0_chart (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {Q : Mϱ}
    (hQ : IsUnit Q.det) {Rw RS : ℝ} (hw : 0 ≤ Rw) (hs : 0 ≤ RS) :
    ∀ ω ∈ twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) Q Rw RS),
      ‖((ω.2 : D.shape.G₁) : 𝕄D)‖ ≤ chartK Q Rw RS :=
  hKn_canonZ0 B hB (chartBase_frob hQ hw hs)

/-- **`split_of_tubeCap86` at `canonZ0`** on `chartBase Q R_w R_S`: `s = 1`, `t = fixerShift`,
`K = chartK`, `R_A = 5·K·R_Ω`. Named inputs left: `hK`, `hΩ`, `one_le_RA`/`RA_le`, `hΩdet`,
`hframe`, `hZ`, `hdet`, `tubeMass_le`. -/
def split86_canonZ0 (B : SliceBase D γ) (hB : B.Z = realFrameGram γ)
    {Ω : Set D.shape.G₁} {Q : Mϱ} (hQ : IsUnit Q.det) {Rw RS : ℝ} (hw : 0 < Rw) (hs : 0 < RS)
    (hK : chartK Q Rw RS ≤ T D (gramSection (gsMat B.Z)) ^ 9 * ρ D ^ (4 * n D))
    {RΩ : ℝ} (hΩ : ∀ z ∈ Ω, ‖((z : D.shape.G₁) : 𝕄D)‖ ≤ RΩ)
    (one_le_RA : 1 ≤ 5 * (chartK Q Rw RS * RΩ))
    (RA_le : 5 * (chartK Q Rw RS * RΩ) ≤ T D (gramSection (gsMat B.Z)) ^ 9)
    (hΩdet : ∀ x ∈ twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) Q Rw RS), ∀ z ∈ Ω,
      (dualGram ((D.shape.fixerShift x)⁻¹ * z)).det.re ≤ capExp86 D (gramSection (gsMat B.Z)))
    (hframe : ∀ x ∈ twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) Q Rw RS), ∀ z ∈ Ω,
      (D.shape.fixerShift x)⁻¹ * z ∈ frameBox (ρ D))
    (hent : ∀ a : Fin (D.shape.ϱ + 1), baseA B.Z a ≤ √(n D : ℝ) * ρ D ^ 2)
    (hZ : ∀ j, ‖(netCell' (B.canonZ0 hB) (canonZ0_hB B hB)
        (capNet86_net (B.canonZ0 hB).one_le_T) (capE86 (B.canonZ0 hB).one_le_T)
        (hent_canonZ0 B hB hent) (isCompact_chartBase hQ Rw RS)
        (volume_chartBase_ne_zero Q hw hs) (chartK Q Rw RS)
        (hKn_canonZ0_chart B hB hQ hw.le hs.le) j).Z‖ ≤
      2 * (T D (gramSection (gsMat B.Z)) * ρ D ^ (4 * n D)))
    {eT eρ : ℕ} (heT : 2 * n D * eT ≤ 1000 * n D) (heρ : 2 * n D * eρ ≤ 200 * n D ^ 2)
    (hdet : ∀ j, (1 + netQ (capE86 (B.canonZ0 hB).one_le_T) j).det.re ≤
      T D (gramSection (gsMat B.Z)) ^ eT * ρ D ^ eρ)
    (tubeMass_le : ∀ j, (D.shape.fixerMeasure (netC (B.canonZ0 hB))
        (twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) Q Rw RS)))⁻¹ *
      (netCell' (B.canonZ0 hB) (canonZ0_hB B hB)
        (capNet86_net (B.canonZ0 hB).one_le_T) (capE86 (B.canonZ0 hB).one_le_T)
        (hent_canonZ0 B hB hent) (isCompact_chartBase hQ Rw RS)
        (volume_chartBase_ne_zero Q hw hs) (chartK Q Rw RS)
        (hKn_canonZ0_chart B hB hQ hw.le hs.le) j).toRotCell.𝔳 *
        tubeMeas (D.filling.besselSystem v)
          (tubeCap D.shape.fixerShift
            (twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) Q Rw RS)) Ω)
          1 .univ ≤ ENNReal.ofReal (TubeMassBound D v (gramSection (gsMat B.Z)))) :
    ClassLiftK D v (gramSection (gsMat B.Z)) Ω :=
  have hKn := hKn_canonZ0_chart B hB hQ hw.le hs.le
  split_of_tubeCap86 (B.canonZ0 hB).one_le_T (B.canonZ0 hB) (canonZ0_hB B hB) 1
    (Subgroup.one_mem _) D.shape.fixerShift D.shape.measurable_fixerShift
    fixerShift_mem_besselFixer (canonZ0_shift_eq B hB) hQ hw hs (hA_canonZ0 hKn hΩ) hΩdet _
    one_le_RA RA_le (fun j ↦ A_norm_canonZ0 hKn hΩ (netU_unitary _ _ j)) (hAρ_canonZ0 hframe)
    (hent_canonZ0 B hB hent) (chartK Q Rw RS) hKn (chartK_nonneg Q hw.le hs.le) hK hZ heT heρ
    hdet tubeMass_le

end New.Strip34.Cover
