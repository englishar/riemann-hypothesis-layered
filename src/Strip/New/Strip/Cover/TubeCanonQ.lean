module

public import Strip.New.Strip.Cover.SepBaseMeas

set_option autoImplicit false

/-! # (c), first piece: `canonQ` from an integral bound

`phiTube`'s cell condition couples `𝒴` and `S` (`syFun`, `omFun`), so the product-slice form
`canonQ_le_of_slices_twist'` does not apply directly. **`canonQ_le_of_int_twist`** only needs
`∫⁻ canonPull φ ≤ K'·|B_Y|·|B_S|` (to be proved by Fubini: the `S`-fibre is a linear preimage of
`cell01`, whose volume is uniform in `𝒴`).
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {P : Parameters} {D : Data P} {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
  {Ω : Set D.shape.G₁}

theorem canonQ_le_of_int_twist (L : SepLift D v γ Ω) {k₀ : D.shape.G₁}
    (hk₀ : k₀ ∈ besselFixer)
    {φ : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ × Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ → ℝ≥0∞}
    {BY : Set (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ)}
    {BS : Set (Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ)}
    (hBYm : MeasurableSet BY) (hBSm : MeasurableSet BS) {K' : ℝ≥0∞}
    (hI : ∫⁻ q, canonPull φ q ≤ K' * (volume BY * volume BS))
    (hbase : twistBase k₀ (BY ×ˢ BS) ⊆ L.𝔅)
    (hc : 0 < D.shape.openCellConst * L.c ^ (D.shape.k - 1))
    (hBY0 : volume BY ≠ 0) (hBYt : volume BY ≠ ⊤) (hBS0 : volume BS ≠ 0)
    (hBSt : volume BS ≠ ⊤) :
    L.canonQ φ ≤ K' ^ (1 / 2 : ℝ) := by
  set C := ENNReal.ofReal (D.shape.openCellConst * L.c ^ (D.shape.k - 1)) with hC
  have hC0 : C ≠ 0 := by rw [hC]; exact (ENNReal.ofReal_pos.2 hc).ne'
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ : C * (volume BY * volume BS) ≤ D.shape.fixerMeasure L.c L.𝔅 := by
    have h := fixerMeasure_ge_of_twistBase (𝔰 := D.shape) L.c hk₀
      (measurableSet_baseG (hBYm.prod hBSm))
    rw [show (volume : Measure (U (1 : Matrix D.shape.κ D.shape.κ ℂ))) Set.univ = 1 from
        measure_univ, one_mul,
      show (volume : Measure D.shape.UnipotentParams) (BY ×ˢ BS) = volume BY * volume BS from
        Measure.prod_prod _ _] at h
    exact h.trans (measure_mono hbase)
  have hfc : fixerConst D.shape L.c = C := rfl
  unfold SepLift.canonQ
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [hfc]
  set B := volume BY * volume BS
  have hB0 : B ≠ 0 := mul_ne_zero hBY0 hBS0
  have hBt : B ≠ ⊤ := mul_ne_top hBYt hBSt
  calc (D.shape.fixerMeasure L.c L.𝔅)⁻¹ * (C * ∫⁻ q, canonPull φ q)
      ≤ (C * B)⁻¹ * (C * (K' * B)) := by gcongr
    _ = (C * B)⁻¹ * (C * B) * K' := by ring
    _ = K' := by
        rw [ENNReal.inv_mul_cancel (mul_ne_zero hC0 hB0) (mul_ne_top hCt hBt), one_mul]

end New.Strip34.Cover
