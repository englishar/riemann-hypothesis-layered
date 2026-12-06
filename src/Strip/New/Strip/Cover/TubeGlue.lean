module

public import Strip.New.Strip.Cover.TubeSFibre
public import Strip.New.Strip.Cover.TubeQUnit

set_option autoImplicit false

/-! # `phiTube` untwisted, in `ℓ_Q` form

**`phiTube_untwist_eq`**: the untwisted majorant `φ′` (so `phiTube = φ′ ∘ T_{k₀}`) evaluated at
`canonPull` coordinates `(Y, −sk s)` has `S`-condition `tY(Y) − ℓ_Q s ∈ cell01`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix ENNReal
open scoped Classical

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}
variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- The untwisted majorant `φ′`: `phiTube = φ′ ∘ T_{k₀}`. -/
def phiTube0 (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (CA : ℝ) (θ : TubeΘ D)
    (ξ : AhatE D × (CellIdx D → ℝ)) (w : CanonYS D) : ℝ≥0∞ :=
  ENNReal.ofReal (CA ^ 2) *
    (if ‖uNode b θ.2.1 θ.1 w.1 - ξ.1‖ ≤ aR D ∧
        ξ.2 - syFun c p θ.1 w + omFun c p θ.2.1 θ.1 w.1 ξ.1 ∈ cell01
      then 1 else 0)

lemma phiTube_eq_comp (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (CA : ℝ)
    (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) :
    phiTube c p CA θ ξ = fun w ↦ phiTube0 c p CA θ ξ (canonTk b.k₀ w) := rfl

/-- The `Y`-dependent `S`-target `tY(Y) = ξ₂ − S′_g + β_Q(Y, Aᴴ) + ω′(Y, ξ₁)`. -/
def tY (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (θ : TubeΘ D)
    (ξ : AhatE D × (CellIdx D → ℝ)) (Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) : CellIdx D → ℝ :=
  ξ.2 - fixerChartShift D (c.Q p.1 p.2) (fcC (recentreU (c.A θ.1))) +
    chartBilin D (c.Q p.1 p.2) Y (c.A θ.1)ᴴ + omFun c p θ.2.1 θ.1 Y ξ.1

theorem phiTube_untwist_eq (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (CA : ℝ)
    (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) (q : D.shape.UnipotentParams) :
    canonPull (phiTube0 c p CA θ ξ) q =
      ENNReal.ofReal (CA ^ 2) *
        (if ‖uNode b θ.2.1 θ.1 q.1 - ξ.1‖ ≤ aR D ∧
            tY c p θ ξ q.1 - skewChartL (c.Q p.1 p.2) q.2 ∈ cell01 then 1 else 0) := by
  have e : ξ.2 - syFun c p θ.1 (q.1, -skewOfReal q.2) + omFun c p θ.2.1 θ.1 q.1 ξ.1 =
      tY c p θ ξ q.1 - skewChartL (c.Q p.1 p.2) q.2 := by
    rw [syFun, tY, skewChartL_apply]; abel
  show phiTube0 c p CA θ ξ (q.1, -skewOfReal q.2) = _
  rw [phiTube0]; dsimp only; rw [e]

theorem measurable_phiTube0 (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (CA : ℝ)
    (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) : Measurable (phiTube0 c p CA θ ξ) := by
  have hU : Measurable fun w : CanonYS D ↦ uNode b θ.2.1 θ.1 w.1 := by
    have hp : Measurable fun w : CanonYS D ↦
        ((θ.1, w.1) : Coord (n D) × Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) :=
      measurable_const.prodMk measurable_fst
    have h := (measurable_uNode b θ.2.1).comp hp
    simpa only [Function.comp_def] using h
  have hS : Measurable fun w : CanonYS D ↦ syFun c p θ.1 w := by
    have hp : Measurable fun w : CanonYS D ↦ ((θ.1, w) : Coord (n D) × CanonYS D) :=
      measurable_const.prodMk measurable_id
    have h := (measurable_syFun c p).comp hp
    simpa only [Function.comp_def] using h
  have hω : Measurable fun w : CanonYS D ↦ omFun c p θ.2.1 θ.1 w.1 ξ.1 := by
    have hm : Measurable fun w : CanonYS D ↦ (θ.1, uNode b θ.2.1 θ.1 w.1, ξ.1) :=
      measurable_const.prodMk (hU.prodMk measurable_const)
    have h := ((measurable_omegaPW c.measurable_CE (c.Q p.1 p.2)).comp hm).const_smul
      (nodes (mC D) θ.2.1)
    simpa only [omFun, Function.comp_def, Pi.smul_def, Pi.neg_def] using h.neg
  have hset : MeasurableSet {w : CanonYS D | ‖uNode b θ.2.1 θ.1 w.1 - ξ.1‖ ≤ aR D ∧
      ξ.2 - syFun c p θ.1 w + omFun c p θ.2.1 θ.1 w.1 ξ.1 ∈ cell01} :=
    (measurableSet_le (continuous_norm.measurable.comp (hU.sub measurable_const))
      measurable_const).inter (((measurable_const.sub hS).add hω) measurableSet_cell01)
  unfold phiTube0
  refine measurable_const.mul ?_
  exact Measurable.ite hset measurable_const measurable_const

/-- **Step 2 (Fubini glue)**: `Y` outer, `s` inner; the inner integral is the `S`-fibre volume. -/
theorem lintegral_canonPull_phiTube (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (CA : ℝ) (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) :
    ∫⁻ q, canonPull (phiTube c p CA θ ξ) q =
      ENNReal.ofReal (CA ^ 2) * ∫⁻ Y, (if ‖uNode b θ.2.1 θ.1 Y - ξ.1‖ ≤ aR D then
        volume {s | tY c p θ ξ Y - skewChartL (c.Q p.1 p.2) s ∈ cell01} else 0) := by
  rw [phiTube_eq_comp, lintegral_canonPull_canonTk b.hk₀ (measurable_phiTube0 c p CA θ ξ)]
  have hm := measurable_canonPull (𝔰 := D.shape) (measurable_phiTube0 c p CA θ ξ)
  rw [show (volume : Measure D.shape.UnipotentParams) = volume.prod volume from rfl,
    lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun Y ↦ ?_
  simp_rw [phiTube_untwist_eq c p CA θ ξ (Y, _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  by_cases hY : ‖uNode b θ.2.1 θ.1 Y - ξ.1‖ ≤ aR D
  · have hmS : MeasurableSet {s : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ |
        tY c p θ ξ Y - skewChartL (c.Q p.1 p.2) s ∈ cell01} :=
      (measurable_const.sub
        (LinearMap.continuous_of_finiteDimensional _).measurable) measurableSet_cell01
    simp only [hY, true_and, if_pos]
    rw [← lintegral_indicator_one hmS]
    rfl
  · simp [hY]


/-- **Step 3a**: the inner `S`-volume is `vol(baseS Q R_S)/(2R_S)^{ϱ²}`, uniform in `Y`. -/
theorem lintegral_canonPull_phiTube_eq (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (CA : ℝ) (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) (hQ : IsUnit (c.Q p.1 p.2).det) {RS : ℝ}
    (hRS : 0 < RS) :
    ∫⁻ q, canonPull (phiTube c p CA θ ξ) q =
      ENNReal.ofReal (CA ^ 2) * (volume {Y | ‖uNode b θ.2.1 θ.1 Y - ξ.1‖ ≤ aR D} *
        (volume (baseS (D := D) (c.Q p.1 p.2) RS) /
          ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D))) := by
  rw [lintegral_canonPull_phiTube]
  congr 1
  set K := volume (baseS (D := D) (c.Q p.1 p.2) RS) /
    ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D)
  have hc0 : ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hct : ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D) ≠ ⊤ :=
    pow_ne_top ENNReal.ofReal_ne_top
  have hF : ∀ Y, volume {s | tY c p θ ξ Y - skewChartL (c.Q p.1 p.2) s ∈ cell01} = K := by
    intro Y
    rw [ENNReal.eq_div_iff hc0 hct, mul_comm]
    exact volume_sFibre_mul hQ _ hRS.le
  have hU : Measurable fun Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ ↦ uNode b θ.2.1 θ.1 Y := by
    have hp : Measurable fun Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ ↦
        ((θ.1, Y) : Coord (n D) × Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) :=
      measurable_const.prodMk measurable_id
    have h := (measurable_uNode b θ.2.1).comp hp
    simpa only [Function.comp_def] using h
  have hm : MeasurableSet {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ |
      ‖uNode b θ.2.1 θ.1 Y - ξ.1‖ ≤ aR D} :=
    measurableSet_le (continuous_norm.measurable.comp (hU.sub measurable_const)) measurable_const
  simp_rw [hF]
  rw [mul_comm, ← lintegral_indicator_const hm K]
  rfl

end New.Strip34.Cover
