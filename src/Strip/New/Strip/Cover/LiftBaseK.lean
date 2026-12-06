module

public import Strip.New.Strip.Cover.SmoothSepHyp
public import Strip.New.Strip.Cover.SepTwist

set_option autoImplicit false

/-! # The extended lift base `LiftBaseK`

`LiftBase` carries only upper bounds on the base. The Følner/canonQ cost needs, at the class's
piece chart `Q` (`Q·Q = P_{Λ_j}`):

* `base_sup`: a **twisted** product base `twistBase k₀′ (B_Y ×ˢ B_S) ⊆ 𝔅` for some fixer element
  `k₀′`, with `B_Y = {Y : |QY|_F ≤ R_w}` and `B_S` the `Q`-chart box of half-side
  `R_S` (`baseY`, `baseS`);
* `Rw_ge : 2ϱκ(b + R₁) ≤ R_w` (xi's `R_w = N(b + R₁)`), `one_le_RS`;
* `A_sub`: `A ⊆ {z : ∃ x ∈ 𝔅, t(x)·z ∈ closure Ω}` (xi's `A_{Λ,σ} = 𝔅_Λ·closure{χ ≠ 0}`).

`RotClassLiftNet.liftBase` (merge branch) must supply these fields.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

/-- `B_Y = {Y : |QY|_F ≤ R_w}`. -/
def baseY (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (Rw : ℝ) :
    Set (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) :=
  {Y | frobSq (Q * Y) ≤ Rw ^ 2}

/-- `B_S`: the `Q`-chart box `|skewCoords(Q·(−sk s)·Qᴴ)|_∞ ≤ R_S` (canonPull's sign). -/
def baseS (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (RS : ℝ) :
    Set (Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ) :=
  {s | ∀ p, |skewCoords (Q * (-skewOfReal s) * Qᴴ) p| ≤ RS}

/-- **The extended lift base** at the piece chart `Q`. Standalone:
the raw-norm `LiftBase.base_le` and `Rbox_fcY_le` are false on the chart base and were only used
for `0 ≤ R_w` and for `‖C_E·Y_f‖ ≤ √2R_w` (now from `baseQ_le` on `ofK` pieces). -/
structure LiftBaseK {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁} {Ω : Set D.shape.G₁}
    (b : SliceBase D γ) (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (L : SepLift D v γ Ω) where
  Rw : ℝ
  RS : ℝ
  Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)
  RS_le : RS ≤ Rw * (bR D + R1 D)
  Rw_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw
  one_le_RS : 1 ≤ RS
  k₀' : D.shape.G₁
  k₀'_mem : k₀' ∈ besselFixer
  base_sup : twistBase k₀' (baseY (D := D) Q Rw ×ˢ baseS (D := D) Q RS) ⊆ L.𝔅
  A_sub : L.A ⊆ {z | ∃ x ∈ L.𝔅, L.t x * z ∈ closure Ω}
  /-- **`B_Y` upper bound in the `Q`-chart**: the node fixers of the base have
  `|Q·Y|_F ≤ R_w`. -/
  baseQ_le : ∀ x ∈ L.𝔅, frobSq (Q * fcY (b.k₀ * (L.t x)⁻¹ * b.k₀⁻¹)) ≤ Rw ^ 2
  /-- **`Q`-chart `C`-shift bound**. -/
  baseQC_le : ∀ x ∈ L.𝔅, ∀ p,
    |fixerChartShift D Q (fcC (b.k₀ * (L.t x)⁻¹ * b.k₀⁻¹)) p| ≤ RS

lemma LiftBaseK.Rw_nonneg {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
    {Ω : Set D.shape.G₁} {b : SliceBase D γ} {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ}
    {L : SepLift D v γ Ω} (hL : LiftBaseK b Q L) : 0 ≤ hL.Rw :=
  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by have := (bR_pos D).le; have := R1_nonneg D; linarith)).trans hL.Rw_ge

end New.Strip34.Cover
