module

public import Strip.New.Strip.Cover.TubeShift
public import Strip.New.Strip.Cover.TubeIntegral

set_option autoImplicit false

/-! # `tubeCost_direct_le`

* `sqrt_nodes_mul_tdV_le`: `√ν_j·‖v_j‖ ≤ Y₀ + 2R_box` (the node scaling of `frobVV` kept).
* `folnerSharp_le'`, `tubeFolner_le`: the `κ`-linear powers cancel,
  `(b + R)^{2ϱκ}·(λ√ν/R_w)^{2ϱκ} ≤ e⁶` for `R = (Y₀ + 2R_box)/√ν`, `Y₀ = √(1+η)R_w`.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Metric Set
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

section NodeScale
variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

lemma frobVV_eq_smul_zero (b : SliceBase D γ) (j : Fin (mC D + 1)) (f : D.shape.G₁)
    (x : Coord (n D)) : frobVV b j f x = (√(nodes (mC D) j))⁻¹ • frobVV b 0 f x := by
  have h0 : nodes (mC D) 0 = 1 := by simp [nodes]
  simp only [frobVV, h0, Real.sqrt_one, inv_one, one_smul]

/-- **Sharp `|v_j|` with the node scaling**: `√ν_j·‖v_j‖ ≤ Y₀ + 2R`. -/
theorem sqrt_nodes_mul_frobVV_le (b : SliceBase D γ) (j : Fin (mC D + 1)) {x : Coord (n D)}
    {R Y₀ : ℝ} (hR : 0 ≤ R) (hq : shearQ b.Z x ≤ R ^ 2) {f : D.shape.G₁} (hf : f ∈ besselFixer)
    (hY : ‖CEk b x * fcY f‖ ≤ Y₀) : √(nodes (mC D) j) * ‖frobVV b j f x‖ ≤ Y₀ + 2 * R := by
  have h := frob_frobVV_le_sharp b 0 hR hq hf hY
  have hn : 0 < √(nodes (mC D) j) := Real.sqrt_pos.2 (by linarith [one_le_nodes (mC D) j])
  rw [frobVV_eq_smul_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), ← mul_assoc,
    mul_inv_cancel₀ hn.ne', one_mul]
  exact h

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}
variable {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

lemma sqrt_nodes_mul_tdV_le (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (L : SepLift D v γ Ω) {Y₀ : ℝ} (hY₀ : CYBound c p L Y₀) {x : D.shape.FixerFactors}
    (hx : x ∈ L.𝔅) (θ : TubeΘ D) (hθ : θ.1 ∈ c.pc p) :
    √(nodes (mC D) θ.2.1) * ‖tdV (b := b) L θ x‖ ≤ Y₀ + 2 * Rbox D :=
  sqrt_nodes_mul_frobVV_le b θ.2.1 Rbox_nonneg (shearQ_le_Rbox c p hθ) (nodeFix_mem L x)
    (hY₀ x hx θ.1 hθ)

end NodeScale

section Folner
variable {P : Parameters} (D : Data P)

/-- `folnerSharp_le` with `b` replaced by any `0 ≤ b' ≤ 2b`. -/
theorem folnerSharp_le' {Rw lam b' : ℝ} (hm : 1 ≤ D.shape.ϱ * Fintype.card D.shape.κ)
    (Rw_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw)
    (hb'0 : 0 ≤ b') (hb' : b' ≤ 2 * bR D)
    (hlam0 : 0 ≤ lam) (hlam : lam ^ 2 ≤ 1 + 1 / (D.shape.ϱ * Fintype.card D.shape.κ : ℕ)) :
    ((b' + √(1 + 1 / (D.shape.ϱ * Fintype.card D.shape.κ : ℕ)) * Rw + 2 * Rbox D) * lam / Rw) ^
      (D.shape.ϱ * Fintype.card D.shape.κ) ≤ Real.exp 3 := by
  have hb := bR_pos D
  have hR1 := R1_nonneg D
  have hnb := n_le_bR D
  have Rw_ge' : ((D.shape.ϱ * Fintype.card D.shape.κ : ℕ) : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw := by
    push_cast; exact Rw_ge
  unfold Rbox
  generalize D.shape.ϱ * Fintype.card D.shape.κ = m at hm Rw_ge' hlam ⊢
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hRw : 0 < Rw := by
    have : (0 : ℝ) < m * (2 * bR D + 2 * R1 D) := by positivity
    linarith
  set s := √(1 + 1 / (m : ℝ))
  have hs2 : s ^ 2 = 1 + 1 / (m : ℝ) := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    have h1 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hls : lam ≤ s := by
    have : lam ^ 2 ≤ s ^ 2 := by rw [hs2]; exact hlam
    exact (pow_le_pow_iff_left₀ hlam0 (by linarith) two_ne_zero).1 this
  have hoff : b' + 2 * (R1 D + n D) ≤ 2 / m * Rw := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    have h1 : b' + 2 * (R1 D + n D) ≤ 2 * (2 * bR D + 2 * R1 D) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
    linarith
  have hX : (b' + s * Rw + 2 * (R1 D + n D)) * lam / Rw ≤ (1 + 1 / m) * (1 + 2 / m) := by
    rw [div_le_iff₀ hRw]
    have hO0 : 0 ≤ b' + 2 * (R1 D + n D) := by
      have : (0:ℝ) ≤ n D := Nat.cast_nonneg _; positivity
    calc (b' + s * Rw + 2 * (R1 D + n D)) * lam
        ≤ (s * (b' + 2 * (R1 D + n D)) + s * Rw) * s := by
          have : b' + s * Rw + 2 * (R1 D + n D) ≤ s * (b' + 2 * (R1 D + n D)) + s * Rw := by
            nlinarith
          exact mul_le_mul this hls hlam0 (by positivity)
      _ = s ^ 2 * ((b' + 2 * (R1 D + n D)) + Rw) := by ring
      _ ≤ (1 + 1 / m) * (2 / m * Rw + Rw) := by rw [hs2]; gcongr
      _ = (1 + 1 / m) * (1 + 2 / m) * Rw := by ring
  have hX0 : 0 ≤ (b' + s * Rw + 2 * (R1 D + n D)) * lam / Rw := by
    have : (0:ℝ) ≤ n D := Nat.cast_nonneg _; positivity
  calc ((b' + s * Rw + 2 * (R1 D + n D)) * lam / Rw) ^ m
      ≤ ((1 + 1 / m) * (1 + 2 / m)) ^ m := pow_le_pow_left₀ hX0 hX m
    _ ≤ (Real.exp (1 / m) * Real.exp (2 / m)) ^ m := by
        gcongr
        · linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        · linarith [Real.add_one_le_exp (2 / (m : ℝ))]
    _ = Real.exp 3 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]; congr 1; field_simp; ring

/-- **The `κ`-linear powers cancel** (critical check): with `R = (Y₀ + 2R_box)/√ν`,
`Y₀ = √(1+η)R_w`, `ν ∈ [1, 2]`, `λ² ≤ 1 + η`:
`(b + R)^{2ϱκ}·(λ√ν/R_w)^{2ϱκ} ≤ e⁶`. -/
theorem tubeFolner_le {Rw lam nu : ℝ} (hm : 1 ≤ D.shape.ϱ * Fintype.card D.shape.κ)
    (Rw_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw)
    (hnu1 : 1 ≤ nu) (hnu2 : nu ≤ 2)
    (hlam0 : 0 ≤ lam) (hlam : lam ^ 2 ≤ 1 + 1 / (D.shape.ϱ * Fintype.card D.shape.κ : ℕ)) :
    (bR D + (√(1 + etaP D) * Rw + 2 * Rbox D) / √nu) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ)) *
      (lam * √nu / Rw) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ)) ≤ Real.exp 6 := by
  have hb := bR_pos D
  have hsn : 0 < √nu := Real.sqrt_pos.2 (by linarith)
  have hsn2 : √nu ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsn1 : 1 ≤ √nu := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hnu1
  have heta : etaP D = 1 / ((D.shape.ϱ * Fintype.card D.shape.κ : ℕ) : ℝ) := by
    unfold etaP; push_cast; ring
  have hRw : 0 < Rw := by
    have h1 : (1 : ℝ) ≤ (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) := by exact_mod_cast hm
    have := R1_nonneg D
    nlinarith
  have hF := folnerSharp_le' D (b' := √nu * bR D) hm Rw_ge (by positivity)
    (by nlinarith) hlam0 hlam
  rw [← heta] at hF
  have e : (bR D + (√(1 + etaP D) * Rw + 2 * Rbox D) / √nu) * (lam * √nu / Rw) =
      (√nu * bR D + √(1 + etaP D) * Rw + 2 * Rbox D) * lam / Rw := by
    field_simp; ring
  rw [← mul_pow, e, pow_mul', pow_two]
  have h0 : 0 ≤ ((√nu * bR D + √(1 + etaP D) * Rw + 2 * Rbox D) * lam / Rw) ^
      (D.shape.ϱ * Fintype.card D.shape.κ) := by
    have := Rbox_nonneg (D := D); positivity
  calc _ ≤ Real.exp 3 * Real.exp 3 := mul_le_mul hF hF h0 (Real.exp_pos 3).le
    _ = Real.exp 6 := by rw [← Real.exp_add]; norm_num

end Folner

section PerTheta
open ProbabilityTheory
open scoped Matrix
variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ}
variable {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

variable (D) in
/-- The fibre `ε` of `gammaW`: `ε² = 2n²/(N̂+1)`. -/
def tubeEps : ℝ := √((2 * n D ^ 2 : ℕ) / ((NhatN D : ℝ) + 1))

variable (D) in
/-- The `hRs` bound of `abs_tdSx_le`. -/
def tubeRs (Rw RS Y₀ : ℝ) : ℝ :=
  RS + (√2 * Rbox D * (Rw + 2 * (√2 * Rbox D)) + Rw * (√2 * Rbox D)) +
    4 * U0K' D Y₀ * (bR D + U0K' D Y₀)

lemma supCost_mono_Q {X Ξ : Type} [MeasurableSpace X] [MeasurableSpace Ξ] (m : Measure X)
    (lam : Measure Ξ) (p : Ξ → X → ℂ) {Q Q' : Ξ → ℝ≥0∞} (h : ∀ ξ, Q ξ ≤ Q' ξ) :
    supCost m lam p Q ≤ supCost m lam p Q' := by
  unfold supCost
  exact lintegral_mono fun ξ ↦ by gcongr; exact h ξ

/-- **Steps 1–2 at fixed `θ`**: the per-`θ` cost of the `hcost` integrand is at most
the output of `smoothFamFibre_le_supp` at `C₁ = norm_tdC1_le`, `R = (Y₀+2R_box)/√ν`,
`R_s = tubeRs`, `g = tubeGf` (`λ² = 1 + η`), with the block dimensions inserted. -/
theorem supCost_tube_le {B : SliceBase D γ} (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D) (hϱ : 1 ≤ D.shape.ϱ)
    (i : CellClassIdxP (CellInputP.ofK B hρ hρρ hϱ)) {L : SepLift D v γ Ω}
    (hL : LiftBaseK B ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) L) {Y₀ : ℝ}
    (hY₀ : CYBound (CellInputP.ofK B hρ hρρ hϱ) i.1 L Y₀) (hY₀0 : 0 ≤ Y₀) (CA : ℝ) (θ : TubeΘ D)
    (hθ : θ.1 ∈ (CellInputP.ofK B hρ hρρ hϱ).pc i.1) :
    supCost ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (volume.prod volume)
        (smoothFamP (bR D) (tdC1 (b := B) L) (tdV (b := B) L)
          (tdSx (CellInputP.ofK B hρ hρρ hϱ) i.1 i.2 L) θ)
        (fun ξ ↦ L.canonQ (phiTube (CellInputP.ofK B hρ hρρ hϱ) i.1 CA θ ξ)) ≤
      ENNReal.ofReal (jBound (n D) (wBound D (Rbox D) (√2 * hL.Rw)) * |nodeW D θ.2.1|) *
        (volume (closedBall (0 : AhatE D) (bR D)) *
          (ENNReal.ofReal ((bR D + (Y₀ + 2 * Rbox D) / √(nodes (mC D) θ.2.1)) ^
              (2 * (D.shape.ϱ * Fintype.card D.shape.κ))) *
            ENNReal.ofReal (2 * tubeRs D hL.Rw hL.RS Y₀ + 1) ^ Fintype.card (CellIdx D) *
            (D.shape.fixerMeasure L.c)[|(L.𝔅)] univ *
            tubeM (D := D) CA (√(1 + 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ))) hL.Rw
              hL.RS θ *
            ENNReal.ofReal ((aR D / bR D) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) +
                2 * Fintype.card D.shape.κ) /
              (√(1 - tubeEps D ^ 2) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) +
                2 * Fintype.card D.shape.κ) * tubeEps D ^ (2 * n D ^ 2)))) ^ (1 / 2 : ℝ)) := by
  set lam : ℝ := √(1 + 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ))
  set K := EV (CEk B θ.1)
  set L' := EP (CEk B θ.1)
  have hκ := card_kappa_pos (D := D)
  have hm1 : 1 ≤ D.shape.ϱ * Fintype.card D.shape.κ := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) hκ.ne')
  have hRw : 0 < hL.Rw := by
    have h1 : (1 : ℝ) ≤ (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) := by exact_mod_cast hm1
    have := R1_nonneg D; have := bR_pos D
    nlinarith [hL.Rw_ge]
  have hRS : 0 < hL.RS := lt_of_lt_of_le one_pos hL.one_le_RS
  have hQ : IsUnit ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2).det := isUnit_det_Qk B _
  have hlam : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hcmp : ∀ Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ,
      ‖(CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2 * Y‖ ≤ lam * ‖CEk B θ.1 * Y‖ := fun Y ↦
    frob_Q_mul_le_CEk_fine B hρ hρρ hϱ i.1.1 i.1.2 hθ Y
  -- step 1: weight ≤ g(ξ.1), then drop σ
  set g : AhatE D → ℝ≥0∞ := fun r ↦ tubeGf B CA lam hL.Rw hL.RS θ (blockIso K L' r).2 with hg
  have hQg : ∀ ξ : AhatE D × (CellIdx D → ℝ),
      L.canonQ (phiTube (CellInputP.ofK B hρ hρρ hϱ) i.1 CA θ ξ) ≤ g ξ.1 := fun ξ ↦
    canonQ_phiTube_le_tubeGf L hL.k₀'_mem (CellInputP.ofK B hρ hρρ hϱ) i.1 CA θ ξ hQ hlam hRw hRS hcmp
      (measurableSet_baseY _ _) (measurableSet_baseS _ _) hL.base_sup (tube_hc L)
      (volume_baseY_ne_zero _ hRw) (volume_baseY_ne_top hQ hRw.le)
      (volume_baseS_ne_zero hQ hRS) (volume_baseS_ne_top hQ hRS.le)
  refine (supCost_mono_Q _ _ _ hQg).trans ?_
  rw [supCost_tdSx_sigma (CellInputP.ofK B hρ hρρ hϱ) i.1 i.2 L _ θ g]
  -- step 2: the fibre bound
  have hCE : IsUnit ((CEk B θ.1)ᴴ * CEk B θ.1).det := (CellInputP.ofK B hρ hρρ hϱ).isUnit_CE i.1.1 i.1.2 θ.1 hθ
  obtain ⟨hdK, hdL, hdW⟩ := finrank_blocks hCE
  have hdM : Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) =
      2 * (D.shape.ϱ * Fintype.card D.shape.κ) := by
    rw [finrank_matrix_complex, Fintype.card_fin]
  have hnu : 0 < √(nodes (mC D) θ.2.1) :=
    Real.sqrt_pos.2 (by linarith [one_le_nodes (mC D) θ.2.1])
  have hb := bR_pos D
  have hbox := Rbox_nonneg (D := D)
  have ha : 0 < aR D := by unfold aR; linarith [Rhat_nonneg D]
  set R : ℝ := (Y₀ + 2 * Rbox D) / √(nodes (mC D) θ.2.1)
  have hR0 : 0 ≤ R := by positivity
  have hRs0 : 0 ≤ tubeRs D hL.Rw hL.RS Y₀ := by
    unfold tubeRs U0K'; positivity
  have hN := two_n_sq_le_NhatN D
  have hn1 : 1 ≤ n D := one_le_n D
  have hε0 : 0 < tubeEps D := by
    unfold tubeEps
    have : (0 : ℝ) < ((2 * n D ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 2 * n D ^ 2)
    positivity
  have hε1 : tubeEps D < 1 := by
    unfold tubeEps
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    have : ((2 * n D ^ 2 : ℕ) : ℝ) ≤ NhatN D := by exact_mod_cast hN
    linarith
  have hvm : Measurable (tdV (b := B) L θ) := by
    have h : Measurable fun x : D.shape.FixerFactors ↦ frobVV B θ.2.1 (nodeFix B (L.t x)) θ.1 :=
      (measurable_frobVV B θ.2.1).comp (f := fun x ↦ (nodeFix B (L.t x), θ.1))
        ((((continuous_nodeFix B).measurable.comp L.t_meas)).prodMk measurable_const)
    exact h
  have hSx : Measurable fun w : D.shape.FixerFactors × AhatE D ↦
      tdSx (CellInputP.ofK B hρ hρρ hϱ) i.1 0 L θ w.1 w.2 := by
    have hT : Measurable fun w : D.shape.FixerFactors × AhatE D ↦ nodeFix B (L.t w.1) :=
      (continuous_nodeFix B).measurable.comp (L.t_meas.comp measurable_fst)
    have hcont : Continuous fun f : D.shape.G₁ ↦ fixerChartShift D ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2)
        (fcC ((recentreU ((CellInputP.ofK B hρ hρρ hϱ).A θ.1))⁻¹ * nodeFix B f * recentreU ((CellInputP.ofK B hρ hρρ hϱ).A θ.1))) :=
      (continuous_fixerChartShift _).comp (continuous_fcC.comp
        ((continuous_const.mul (continuous_nodeFix B)).mul continuous_const))
    have hsh : Measurable fun w : D.shape.FixerFactors × AhatE D ↦
        fixerChartShift D ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2)
          (fcC ((recentreU ((CellInputP.ofK B hρ hρρ hϱ).A θ.1))⁻¹ * nodeFix B (L.t w.1) * recentreU ((CellInputP.ofK B hρ hρρ hϱ).A θ.1))) :=
      hcont.measurable.comp (L.t_meas.comp measurable_fst)
    have hV0 : Measurable fun w : D.shape.FixerFactors × AhatE D ↦
        frobVV B θ.2.1 (nodeFix B (L.t w.1)) θ.1 :=
      (measurable_frobVV B θ.2.1).comp (f := fun w : D.shape.FixerFactors × AhatE D ↦
        (nodeFix B (L.t w.1), θ.1)) (hT.prodMk measurable_const)
    have hω : Measurable fun w : D.shape.FixerFactors × AhatE D ↦
        omegaKN D (pieceWeight ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) ((CellInputP.ofK B hρ hρρ hϱ).CE θ.1) 1)
          (frobVV B θ.2.1 (nodeFix B (L.t w.1)) θ.1) w.2 :=
      (measurable_omegaPW (CellInputP.ofK B hρ hρρ hϱ).measurable_CE ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2)).comp
        (f := fun w : D.shape.FixerFactors × AhatE D ↦
          (θ.1, frobVV B θ.2.1 (nodeFix B (L.t w.1)) θ.1, w.2))
        (measurable_const.prodMk (hV0.prodMk measurable_snd))
    have h1 := (hsh.sub (measurable_const (a := ofInt (0 : CellIdx D → ℤ)))).add
      (hω.const_smul (nodes (mC D) θ.2.1))
    simpa only [tdSx, tdV, Pi.add_def, Pi.sub_def, Pi.smul_def] using h1
  have hm : (D.shape.fixerMeasure L.c)[|(L.𝔅)] (L.𝔅)ᶜ = 0 := by
    rw [cond_apply L.measurableSet_𝔅, inter_compl_self, measure_empty, mul_zero]
  have hc₁ : ∀ x ∈ L.𝔅, ‖tdC1 (b := B) L θ x‖ₑ ≤
      ENNReal.ofReal (jBound (n D) (wBound D (Rbox D) (√2 * hL.Rw)) * |nodeW D θ.2.1|) :=
    fun x hx ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_tdC1_le _ i.1 hL hx θ hθ
        (CEk_fcY_le_ofK hρ hρρ hϱ i.1 hL hx hθ))
  have hvK : ∀ x ∈ L.𝔅, tdV (b := B) L θ x ∈ K := fun x _ ↦ frobVV_mem_EV _ _ _ _
  have hR : ∀ x ∈ L.𝔅, ‖tdV (b := B) L θ x‖ ≤ R := fun x hx ↦ by
    rw [le_div_iff₀ hnu, mul_comm]
    exact sqrt_nodes_mul_tdV_le _ i.1 L hY₀ hx θ hθ
  have hRs : ∀ x ∈ L.𝔅, ∀ r, ‖r + tdV (b := B) L θ x‖ ≤ bR D → ∀ q,
      |tdSx (CellInputP.ofK B hρ hρρ hϱ) i.1 0 L θ x r q| ≤ tubeRs D hL.Rw hL.RS Y₀ := fun x hx r hr q ↦
    abs_tdSx_le hρ hρρ hϱ i hL hY₀ hx θ hθ r hr q
  have hM : tubeM (D := D) CA lam hL.Rw hL.RS θ ≠ ⊤ := by
    unfold tubeM
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ENNReal.ofReal_ne_top
    exact ENNReal.inv_ne_top.2 (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith)).ne')
  have hg2 : ∀ t : BlkT K L', tubeGf B CA lam hL.Rw hL.RS θ t ^ 2 ≤
      tubeM (D := D) CA lam hL.Rw hL.RS θ * (closedBall (tubeCtr B θ).fst (aR D)).indicator
        (fun tP ↦ ENNReal.ofReal (fibreRad (aR D) (tP - (tubeCtr B θ).fst) ^
          Module.finrank ℝ K)) t.fst := fun t ↦ by
    rw [tubeGf_sq, hdK, hdM]
  have hF := smoothFamFibre_le_supp K L' ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) hb ha hε0 hε1
    (tdC1 (b := B) L) (tdV (b := B) L) (tdSx (CellInputP.ofK B hρ hρρ hϱ) i.1 0 L) θ hvm hSx L.measurableSet_𝔅 hm
    ENNReal.ofReal_ne_top hc₁ hvK hR0 hRs0 hR hRs (measurable_tubeGf B CA lam hL.Rw hL.RS θ)
    (Q := fun ξ ↦ g ξ.1) (fun ξ ↦ le_rfl) hM hg2
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hdK, hdL, hdW] at hF
  exact hF

end PerTheta

end New.Strip34.Cover
