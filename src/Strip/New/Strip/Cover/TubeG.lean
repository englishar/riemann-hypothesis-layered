module

public import Strip.New.Strip.Cover.TubeYFibre
public import Strip.New.Strip.Cover.TubeFibre
public import Strip.New.Strip.Cover.TubeCanonQ

set_option autoImplicit false

/-! # The twisted fibre bound `g`

`P_⊥(u₀ − ξ₁)` in block form (`norm_perp_sub_eq`), dropping the `W`-part (`ind_fibre_le_fst`),
and the resulting `g` for `smoothFamFibre_le`.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

section Abstract

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `‖P_⊥(u − x)‖ = ‖t − c′‖` with `t = (blockIso x).2`, `c′ = perpIso(P_⊥ u)`. -/
lemma norm_perp_sub_eq (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (u x : E) :
    ‖(Kᗮ.orthogonalProjectionOnto (u - x) : E)‖ =
      ‖(blockIso K L x).2 - perpIso K L (Kᗮ.orthogonalProjectionOnto u)‖ := by
  rw [norm_sub_rev, show (blockIso K L x).2 = perpIso K L (Kᗮ.orthogonalProjectionOnto x) from rfl,
    ← map_sub, ← map_sub, LinearIsometryEquiv.norm_map, Submodule.norm_coe]

/-- The `L²`-product norm dominates the first component. -/
lemma norm_fst_le_L2 {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (w : WithLp 2 (A × B)) : ‖w.fst‖ ≤ ‖w‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 w
  nlinarith [norm_nonneg w.fst, norm_nonneg w.snd, norm_nonneg w, sq_nonneg ‖w.snd‖,
    sq_nonneg (‖w.fst‖ - ‖w‖), sq_nonneg (‖w.fst‖ + ‖w‖)]

/-- **Drop the `W`-part**: the radial fibre factor only grows when `t` is replaced by `t.fst`. -/
lemma ind_fibre_le_fst (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (t c' : BlkT K L) (a : ℝ)
    (d : ℕ) :
    (if ‖t - c'‖ ≤ a then ENNReal.ofReal (fibreRad a (t - c') ^ d) else 0) ≤
      (closedBall c'.fst a).indicator
        (fun tP ↦ ENNReal.ofReal (fibreRad a (tP - c'.fst) ^ d)) t.fst := by
  split_ifs with h
  · have hf : ‖(t - c').fst‖ ≤ ‖t - c'‖ := norm_fst_le_L2 _
    have hfe : (t - c').fst = t.fst - c'.fst := rfl
    rw [hfe] at hf
    rw [indicator_of_mem (by rw [mem_closedBall, dist_eq_norm]; exact hf.trans h)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (fibreRad_nonneg _ _) ?_ d)
    unfold fibreRad
    refine Real.sqrt_le_sqrt ?_
    nlinarith [norm_nonneg (t.fst - c'.fst)]
  · exact bot_le

end Abstract


section Concrete

open scoped Classical Matrix.Norms.Frobenius ComplexOrder
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}
variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- The `E_Vᗮ`-centre `c′ = perpIso(P_⊥ u₀)` of the node at `θ` (depends on `θ` only). -/
def tubeCtr (b : SliceBase D γ) (θ : TubeΘ D) : BlkT (EV (CEk b θ.1)) (EP (CEk b θ.1)) :=
  perpIso (EV (CEk b θ.1)) (EP (CEk b θ.1))
    ((EV (CEk b θ.1))ᗮ.orthogonalProjectionOnto (uNode b θ.2.1 θ.1 0))

/-- The radial fibre indicator on the `E_P`-coordinate. -/
def tubeInd (b : SliceBase D γ) (θ : TubeΘ D) (tP : EuclideanSpace ℝ
    (Fin (Module.finrank ℝ (EP (CEk b θ.1))))) : ℝ≥0∞ :=
  (closedBall (tubeCtr b θ).fst (aR D)).indicator
    (fun tP ↦ ENNReal.ofReal (fibreRad (aR D) (tP - (tubeCtr b θ).fst) ^
      Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ))) tP

lemma measurable_tubeInd (b : SliceBase D γ) (θ : TubeΘ D) : Measurable (tubeInd b θ) := by
  refine Measurable.indicator ?_ measurableSet_closedBall
  exact ENNReal.measurable_ofReal.comp
    (((continuous_fibreRad _).comp (continuous_id.sub continuous_const)).pow _).measurable

/-- The `θ`-constant `M` of the twisted fibre bound. -/
def tubeM (CA lam Rw RS : ℝ) (θ : TubeΘ D) : ℝ≥0∞ :=
  ENNReal.ofReal (CA ^ 2) * (ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D))⁻¹ *
    ENNReal.ofReal ((lam * √(nodes (mC D) θ.2.1) / Rw) ^
      Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ))

/-- **Step 3c, the integral**: `∫⁻ canonPull(phiTube θ ξ) ≤ M·ind(t_P)·|B_Y|·|B_S|`. -/
theorem lintegral_canonPull_phiTube_le (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (CA : ℝ) (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) (hQ : IsUnit (c.Q p.1 p.2).det)
    {lam Rw RS : ℝ} (hlam : 0 < lam) (hRw : 0 < Rw) (hRS : 0 < RS)
    (hcmp : ∀ Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ, ‖c.Q p.1 p.2 * Y‖ ≤ lam * ‖CEk b θ.1 * Y‖)
    (hB : volume (baseY (D := D) (c.Q p.1 p.2) Rw) ≠ ⊤) :
    ∫⁻ q, canonPull (phiTube c p CA θ ξ) q ≤
      tubeM (D := D) CA lam Rw RS θ *
        tubeInd b θ (blockIso (EV (CEk b θ.1)) (EP (CEk b θ.1)) ξ.1).2.fst *
        (volume (baseY (D := D) (c.Q p.1 p.2) Rw) * volume (baseS (D := D) (c.Q p.1 p.2) RS)) := by
  rw [lintegral_canonPull_phiTube_eq c p CA θ ξ hQ hRS]
  have hY := volume_uNode_le b θ.2.1 θ.1 (c.Q p.1 p.2) hlam hRw hcmp hB ξ.1 (aR D)
  set K := EV (CEk b θ.1)
  set L := EP (CEk b θ.1)
  set d := Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ)
  set t := (blockIso K L ξ.1).2
  set c' := tubeCtr b θ
  have hn : ‖(Kᗮ.orthogonalProjectionOnto (uNode b θ.2.1 θ.1 0 - ξ.1) : AhatE D)‖ = ‖t - c'‖ :=
    norm_perp_sub_eq K L _ _
  have hfr : fibreRad (aR D) (Kᗮ.orthogonalProjectionOnto (uNode b θ.2.1 θ.1 0 - ξ.1) : AhatE D) =
      fibreRad (aR D) (t - c') := by
    unfold fibreRad; rw [hn]
  rw [hn, hfr] at hY
  set s : ℝ := lam * √(nodes (mC D) θ.2.1) / Rw
  have hs : 0 ≤ s := by positivity
  have hif : (if ‖t - c'‖ ≤ aR D then ENNReal.ofReal ((lam * √(nodes (mC D) θ.2.1) *
      fibreRad (aR D) (t - c') / Rw) ^ d) else 0) ≤
      ENNReal.ofReal (s ^ d) * tubeInd b θ t.fst := by
    have e : ∀ r : ℝ, lam * √(nodes (mC D) θ.2.1) * r / Rw = s * r := fun r ↦ by
      simp only [s]; ring
    calc _ = ENNReal.ofReal (s ^ d) *
          (if ‖t - c'‖ ≤ aR D then ENNReal.ofReal (fibreRad (aR D) (t - c') ^ d) else 0) := by
            split_ifs
            · rw [e, mul_pow, ENNReal.ofReal_mul (pow_nonneg hs _)]
            · rw [mul_zero]
      _ ≤ _ := by gcongr; exact ind_fibre_le_fst K L t c' (aR D) d
  calc ENNReal.ofReal (CA ^ 2) * (volume {Y | ‖uNode b θ.2.1 θ.1 Y - ξ.1‖ ≤ aR D} *
        (volume (baseS (D := D) (c.Q p.1 p.2) RS) /
          ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D)))
      ≤ ENNReal.ofReal (CA ^ 2) * ((ENNReal.ofReal (s ^ d) * tubeInd b θ t.fst *
          volume (baseY (D := D) (c.Q p.1 p.2) Rw)) *
        (volume (baseS (D := D) (c.Q p.1 p.2) RS) /
          ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D))) := by
        gcongr
        exact hY.trans (by gcongr)
    _ = _ := by
        show _ = ENNReal.ofReal (CA ^ 2) * (ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D))⁻¹ *
          ENNReal.ofReal (s ^ d) * tubeInd b θ t.fst * (_ * _)
        rw [div_eq_mul_inv]
        ring

/-- **The fibre majorant `g`** of `smoothFamFibre_le`: `g(t)² = M·ind(t_P)`. -/
def tubeGf (b : SliceBase D γ) (CA lam Rw RS : ℝ) (θ : TubeΘ D)
    (t : BlkT (EV (CEk b θ.1)) (EP (CEk b θ.1))) : ℝ≥0∞ :=
  (tubeM (D := D) CA lam Rw RS θ * tubeInd b θ t.fst) ^ (1 / 2 : ℝ)

lemma measurable_tubeGf (b : SliceBase D γ) (CA lam Rw RS : ℝ) (θ : TubeΘ D) :
    Measurable (tubeGf b CA lam Rw RS θ) := by
  have h := ((measurable_tubeInd b θ).comp (by fun_prop :
    Measurable fun t : BlkT (EV (CEk b θ.1)) (EP (CEk b θ.1)) ↦ t.fst)).const_mul
      (tubeM (D := D) CA lam Rw RS θ)
  have h2 := h.pow_const (1 / 2 : ℝ)
  exact h2

lemma tubeGf_sq (b : SliceBase D γ) (CA lam Rw RS : ℝ) (θ : TubeΘ D)
    (t : BlkT (EV (CEk b θ.1)) (EP (CEk b θ.1))) :
    tubeGf b CA lam Rw RS θ t ^ 2 = tubeM (D := D) CA lam Rw RS θ *
      (closedBall (tubeCtr b θ).fst (aR D)).indicator
        (fun tP ↦ ENNReal.ofReal (fibreRad (aR D) (tP - (tubeCtr b θ).fst) ^
          Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ))) t.fst := by
  rw [tubeGf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rfl

/-- **Step 3c, the canonical bound**: `canonQ(phiTube θ ξ) ≤ g((blockIso ξ.1).2)`. -/
theorem canonQ_phiTube_le_tubeGf {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}
    (L : SepLift D v γ Ω) {k₀ : D.shape.G₁} (hk₀ : k₀ ∈ besselFixer)
    (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (CA : ℝ) (θ : TubeΘ D) (ξ : AhatE D × (CellIdx D → ℝ)) (hQ : IsUnit (c.Q p.1 p.2).det)
    {lam Rw RS : ℝ} (hlam : 0 < lam) (hRw : 0 < Rw) (hRS : 0 < RS)
    (hcmp : ∀ Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ, ‖c.Q p.1 p.2 * Y‖ ≤ lam * ‖CEk b θ.1 * Y‖)
    (hBYm : MeasurableSet (baseY (D := D) (c.Q p.1 p.2) Rw))
    (hBSm : MeasurableSet (baseS (D := D) (c.Q p.1 p.2) RS))
    (hbase : twistBase k₀ (baseY (D := D) (c.Q p.1 p.2) Rw ×ˢ baseS (D := D) (c.Q p.1 p.2) RS)
      ⊆ L.𝔅)
    (hc : 0 < D.shape.openCellConst * L.c ^ (D.shape.k - 1))
    (hBY0 : volume (baseY (D := D) (c.Q p.1 p.2) Rw) ≠ 0)
    (hBYt : volume (baseY (D := D) (c.Q p.1 p.2) Rw) ≠ ⊤)
    (hBS0 : volume (baseS (D := D) (c.Q p.1 p.2) RS) ≠ 0)
    (hBSt : volume (baseS (D := D) (c.Q p.1 p.2) RS) ≠ ⊤) :
    L.canonQ (phiTube c p CA θ ξ) ≤
      tubeGf b CA lam Rw RS θ (blockIso (EV (CEk b θ.1)) (EP (CEk b θ.1)) ξ.1).2 :=
  canonQ_le_of_int_twist L hk₀ hBYm hBSm
    (lintegral_canonPull_phiTube_le c p CA θ ξ hQ hlam hRw hRS hcmp hBYt) hbase hc hBY0 hBYt
    hBS0 hBSt

end Concrete

end New.Strip34.Cover
