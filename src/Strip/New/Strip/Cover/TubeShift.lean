module

public import Strip.New.Strip.Cover.TubeHcost

set_option autoImplicit false

/-! # C-shift part

The `C`-cocycle `C_{gf} = C_g + Y_g B_f + C_f`, hence `S′` is additive up to `β_Q(Y_g, B_f)`.
For the recentred node fixer `f̃ = v⁻¹ f v` (`v = recentreU A`):
`S′(f̃) = S′(f) + β_Q(A, B_f + (H_f − 1)Aᴴ) + β_Q(Y_f, Aᴴ)` (**`fixerChartShift_recentre`**),
so `|S′(f̃)| ≤ |S′(f)| + |QA|·|Q(B_f + (H_f−1)Aᴴ)ᴴ| + |QY_f|·|QA|` (**`eNorm'_shift_recentre_le`**):
polynomial in the box data, no exponent. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

section Cocycle
variable {𝔰 : Shape}

/-- `Y_{gf} = Y_g H_f + Y_f`. -/
theorem fcY_mul {g f : 𝔰.G₁} (hg : g ∈ besselFixer) (hf : f ∈ besselFixer) :
    fcY (g * f) = fcY g * fcH f + fcY f := by
  obtain ⟨-, -, hEg, hXg, -⟩ := fixerCols_spec hg
  obtain ⟨-, -, hEf, hXf, -⟩ := fixerCols_spec hf
  rw [fcY, val_mul_G₁, Matrix.mul_assoc, Matrix.mul_assoc, hXf, Matrix.mul_add,
    ← Matrix.mul_assoc g.val.val, hXg, ← Matrix.mul_assoc g.val.val, hEg]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, EX, EE, Matrix.one_mul,
    Matrix.zero_mul, zero_add, fcY]

/-- **The `C`-cocycle** `C_{gf} = C_g + Y_g B_f + C_f`. -/
theorem fcC_mul {g f : 𝔰.G₁} (hg : g ∈ besselFixer) (hf : f ∈ besselFixer) :
    fcC (g * f) = fcC g + fcY g * fcB f + fcC f := by
  obtain ⟨-, -, hEg, hXg, hDg⟩ := fixerCols_spec hg
  obtain ⟨-, -, hEf, hXf, hDf⟩ := fixerCols_spec hf
  rw [fcC, val_mul_G₁, Matrix.mul_assoc, Matrix.mul_assoc, hDf]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc g.val.val, hDg, hXg, hEg]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, EX, EE, ED, Matrix.one_mul,
    Matrix.zero_mul, add_zero, zero_add, fcY, fcC]

lemma fcY_one : fcY (1 : 𝔰.G₁) = 0 := by
  rw [fcY, show (1 : 𝔰.G₁).val.val = 1 from rfl, Matrix.mul_one, EX]

lemma fcC_one : fcC (1 : 𝔰.G₁) = 0 := by
  rw [fcC, show (1 : 𝔰.G₁).val.val = 1 from rfl, Matrix.mul_one, ED]

end Cocycle

lemma eNorm'_add_le' {ι : Type} [Fintype ι] (y w : ι → ℝ) :
    eNorm' (y + w) ≤ eNorm' y + eNorm' w := by
  unfold eNorm'
  rw [WithLp.toLp_add]; exact norm_add_le _ _

section Shift
variable {P : Parameters} (D : Data P)

lemma fixerChartShift_add (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (C C' : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    fixerChartShift D Q (C + C') = fixerChartShift D Q C + fixerChartShift D Q C' := by
  rw [fixerChartShift, skewM_add, Matrix.mul_add, Matrix.add_mul, skewCoords_add]; rfl

lemma fixerChartShift_mul_eq (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (B : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ) :
    fixerChartShift D Q (Y * B) = chartBilin D Q Y B := rfl

lemma fixerChartShift_zero (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    fixerChartShift D Q 0 = 0 := by
  have h := fixerChartShift_add D Q 0 0
  rw [add_zero] at h
  simpa using h

/-- **The recentred shift**: `S′(v⁻¹fv) = S′(f) + β_Q(A, B_f + (H_f−1)Aᴴ) + β_Q(Y_f, Aᴴ)`. -/
theorem fixerChartShift_recentre (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (A : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) {f : D.shape.G₁} (hf : f ∈ besselFixer) :
    fixerChartShift D Q (fcC ((recentreU A)⁻¹ * f * recentreU A)) =
      fixerChartShift D Q (fcC f) + chartBilin D Q A (fcB f + (fcH f - 1) * Aᴴ) +
        chartBilin D Q (fcY f) Aᴴ := by
  have hv := recentreU_mem (𝔰 := D.shape) A
  have hvi := inv_mem hv
  obtain ⟨hH, hY⟩ := recentreU_cols (𝔰 := D.shape) A
  have hB := fcB_recentreU (𝔰 := D.shape) A
  obtain ⟨hBi, hHi⟩ := fcB_inv_of_fcH hv hH
  -- `Y_{v⁻¹} = A`
  have hYi : fcY (recentreU A)⁻¹ = A := by
    have h := fcY_mul hvi hv
    rw [inv_mul_cancel, fcY_one, hH, Matrix.mul_one, hY] at h
    exact (add_neg_eq_zero.1 h.symm)
  -- `S′(v⁻¹) = −β(A, Aᴴ)` (as `S′(v) = 0`)
  have hCi : fixerChartShift D Q (fcC (recentreU A)⁻¹) = -chartBilin D Q A Aᴴ := by
    have h := congrArg (fixerChartShift D Q) (fcC_mul hvi hv)
    rw [inv_mul_cancel, fcC_one, fixerChartShift_zero, fixerChartShift_add, fixerChartShift_add,
      fixerChartShift_recentreU, hYi, hB, fixerChartShift_mul_eq, add_zero] at h
    exact (eq_neg_of_add_eq_zero_left h.symm)
  rw [mul_assoc, fcC_mul hvi (mul_mem hf hv), fcC_mul hf hv, fcB_mul hf hv, hYi, hB,
    fixerChartShift_add, fixerChartShift_add, fixerChartShift_add, fixerChartShift_add, hCi,
    fixerChartShift_recentreU, fixerChartShift_mul_eq, fixerChartShift_mul_eq]
  have e : chartBilin D Q A (fcB f + fcH f * Aᴴ) =
      chartBilin D Q A (fcB f + (fcH f - 1) * Aᴴ) + chartBilin D Q A Aᴴ := by
    rw [← fixerChartShift_mul_eq, ← fixerChartShift_mul_eq, ← fixerChartShift_mul_eq,
      ← fixerChartShift_add, ← Matrix.mul_add]
    congr 2; rw [Matrix.sub_mul, Matrix.one_mul]; abel
  rw [e]; abel

/-- Componentwise form (matches `LiftBaseK.baseQC_le`). -/
theorem abs_shift_recentre_le (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (A : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) {f : D.shape.G₁} (hf : f ∈ besselFixer)
    (q : CellIdx D) :
    |fixerChartShift D Q (fcC ((recentreU A)⁻¹ * f * recentreU A)) q| ≤
      |fixerChartShift D Q (fcC f) q| +
        (‖Q * A‖ * ‖Q * (fcB f + (fcH f - 1) * Aᴴ)ᴴ‖ + ‖Q * fcY f‖ * ‖Q * A‖) := by
  rw [fixerChartShift_recentre D Q A hf]
  have h1 := eNorm'_chartBilin_le (D := D) Q A (fcB f + (fcH f - 1) * Aᴴ)ᴴ
  rw [conjTranspose_conjTranspose] at h1
  have h2 := eNorm'_chartBilin_le (D := D) Q (fcY f) A
  have h3 := (abs_le_eNorm' _ q).trans
    ((eNorm'_add_le' (chartBilin D Q A (fcB f + (fcH f - 1) * Aᴴ))
      (chartBilin D Q (fcY f) Aᴴ)).trans (add_le_add h1 h2))
  simp only [Pi.add_apply] at h3 ⊢
  rw [add_assoc]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (by simpa [Pi.add_apply] using h3))

/-- **2(c), ω part**: on the node support `‖r + v‖ ≤ b`, the weighted phase at node `x_j ≤ 2`
is at most `4‖v‖(b + ‖v‖)` — quadratic in `W ≥ ‖v‖`, no exponent. -/
theorem abs_nodes_omega_le (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (hC : IsUnit (Cᴴ * C).det)
    (hLo : ((2 : ℂ) • (Cᴴ * C) - Qᴴ * Q).PosSemidef) {m : ℕ} (j : Fin (m + 1))
    (V r : AhatE D) {bb W : ℝ} (hr : ‖r + V‖ ≤ bb) (hV : ‖V‖ ≤ W) (q : CellIdx D) :
    |(nodes m j • omegaKN D (pieceWeight Q C 1) V r) q| ≤ 4 * W * (bb + W) := by
  have hr' : ‖r‖ ≤ bb + W := by
    have := norm_sub_le (r + V) V
    rw [add_sub_cancel_right] at this; linarith
  have hω := (abs_le_eNorm' _ q).trans (eNorm'_omegaKN_pieceWeight_le' Q C hC hLo V r)
  have hn0 : 0 ≤ nodes m j := by have := one_le_nodes m j; linarith
  have hn2 := nodes_le_two' m j
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hn0]
  have hW0 : 0 ≤ W := (norm_nonneg _).trans hV
  calc nodes m j * |omegaKN D (pieceWeight Q C 1) V r q| ≤ 2 * (2 * (‖V‖ * ‖r‖)) :=
        mul_le_mul hn2 hω (abs_nonneg _) (by norm_num)
    _ ≤ 2 * (2 * (W * (bb + W))) := by gcongr
    _ = 4 * W * (bb + W) := by ring

end Shift

end New.Strip34.Cover

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition
open scoped Matrix.Norms.Frobenius

section C1
variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}
  {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D} {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

/-- **`|C_E(Λ)·Y_f| ≤ √2·R_w`** on an `ofK` piece, from `baseQ_le` and the piece fineness
(replaces the false field `Rbox_fcY_le`). -/
lemma CEk_fcY_le_ofK {B : SliceBase D γ} (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D) (hϱ : 1 ≤ D.shape.ϱ)
    (p : PieceIdx (CellInputP.ofK B hρ hρρ hϱ)) {L : SepLift D v γ Ω}
    (hL : LiftBaseK B ((CellInputP.ofK B hρ hρρ hϱ).Q p.1 p.2) L) {x : D.shape.FixerFactors}
    (hx : x ∈ L.𝔅) {Λ : Coord (n D)} (hΛ : Λ ∈ (CellInputP.ofK B hρ hρρ hϱ).pc p) :
    ‖CEk B Λ * fcY (nodeFix B (L.t x))‖ ≤ √2 * hL.Rw := by
  refine (frob_CEk_mul_le_Q_fine B hρ hρρ hϱ p.1 p.2 hΛ _).trans ?_
  have hq := hL.baseQ_le x hx
  rw [frobSq_eq_norm_sq] at hq
  have hη : √(1 + etaP D) ≤ √2 := by
    refine Real.sqrt_le_sqrt ?_
    have : etaP D ≤ 1 := by
      unfold etaP
      have : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
      have : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  exact mul_le_mul hη ((pow_le_pow_iff_left₀ (norm_nonneg _) hL.Rw_nonneg two_ne_zero).1 hq)
    (norm_nonneg _) (Real.sqrt_nonneg _)

/-- **Uniform `C₁` on `𝔅`** (step 3): `|tdC1| ≤ jBound n (W(R_box, √2R_w))·|w_j|`, `x`-free.
Exponent `≤ 2n²` (`jBound_le_pow`), not `κ`-linear. -/
theorem norm_tdC1_le (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} {L : SepLift D v γ Ω}
    (hL : LiftBaseK b Q L) {x : D.shape.FixerFactors} (hx : x ∈ L.𝔅) (θ : TubeΘ D)
    (hθ : θ.1 ∈ c.pc p)
    (hCY : ‖CEk b θ.1 * fcY (nodeFix b (L.t x))‖ ≤ √2 * hL.Rw) :
    ‖tdC1 (b := b) L θ x‖ ≤
      jBound (n D) (wBound D (Rbox D) (√2 * hL.Rw)) * |nodeW D θ.2.1| := by
  unfold tdC1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right (norm_JFO_le _ (fun i j ↦ ?_) θ.2.2) (abs_nonneg _)
  exact entry_lam_offK_le b Rbox_nonneg (shearQ_le_Rbox c p hθ) (nodeFix_mem L x) hCY i j

/-- **`|Q·A_Λ| ≤ √2·R_box`** on an `ofK` piece (`QᴴQ ≤ 2CᴴC`, `|C C⁺K| ≤ |K| ≤ |Λ⁻¹Z|`). -/
lemma norm_Q_mul_Ak_le {B : SliceBase D γ} (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D) (hϱ : 1 ≤ D.shape.ϱ)
    (p : PieceIdx (CellInputP.ofK B hρ hρρ hϱ)) {x : Coord (n D)}
    (hx : x ∈ (CellInputP.ofK B hρ hρρ hϱ).pc p) :
    ‖(CellInputP.ofK B hρ hρρ hϱ).Q p.1 p.2 * Ak B x‖ ≤ √2 * Rbox D := by
  have hLo := (CellInputP.ofK B hρ hρρ hϱ).loewner p.1 p.2 x hx
  have hC := (CellInputP.ofK B hρ hρρ hϱ).isUnit_CE p.1 p.2 x hx
  have h1 := frobSq_loewner_le (CEk B x) ((CellInputP.ofK B hρ hρρ hϱ).Q p.1 p.2) hLo (Ak B x)
  have h2 := frobSq_proj_le (CEk B x) hC (Kk B x)
  have h3 := frobSq_Kk_le B x
  rw [realFrameGram_gramSection B.hZ, frobSq_lam_inv_mul] at h3
  have h4 := shearQ_le_Rbox (CellInputP.ofK B hρ hρρ hϱ) p hx
  rw [← Ak_eq] at h2
  have hsq : ‖(CellInputP.ofK B hρ hρρ hϱ).Q p.1 p.2 * Ak B x‖ ^ 2 ≤ (√2 * Rbox D) ^ 2 := by
    rw [frob_norm_sq, mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by have := Rbox_nonneg (D := D); positivity)
    two_ne_zero).1 hsq

/-- **2(c) assembled (`hRs` of `smoothFamFibre_le_supp`)**: on `𝔅`, a support piece and the node
support `‖r + v‖ ≤ b`, every coordinate of `tdSx` (σ = 0) is at most
`R_S + (√2R_box(R_w + 2√2R_box) + R_w√2R_box) + 4W(b + W)`, `W = U0K' Y₀`. Polynomial: no
exponent, so no `κ`-linear one. -/
theorem abs_tdSx_le {B : SliceBase D γ} (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D) (hϱ : 1 ≤ D.shape.ϱ)
    (i : CellClassIdxP (CellInputP.ofK B hρ hρρ hϱ)) {L : SepLift D v γ Ω}
    (hL : LiftBaseK B ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) L) {Y₀ : ℝ}
    (hY₀ : CYBound (CellInputP.ofK B hρ hρρ hϱ) i.1 L Y₀) {x : D.shape.FixerFactors}
    (hx : x ∈ L.𝔅) (θ : TubeΘ D) (hθ : θ.1 ∈ (CellInputP.ofK B hρ hρρ hϱ).pc i.1) (r : AhatE D)
    (hr : ‖r + tdV (b := B) L θ x‖ ≤ bR D) (q : CellIdx D) :
    |tdSx (CellInputP.ofK B hρ hρρ hϱ) i.1 0 L θ x r q| ≤
      hL.RS + (√2 * Rbox D * (hL.Rw + 2 * (√2 * Rbox D)) + hL.Rw * (√2 * Rbox D)) +
        4 * U0K' D Y₀ * (bR D + U0K' D Y₀) := by
  set f := nodeFix B (L.t x) with hfdef
  set A := Ak B θ.1
  have hf : f ∈ besselFixer := nodeFix_mem L x
  obtain ⟨hHH, -, -, -, -⟩ := fixerCols_spec hf
  have hQA : ‖((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A‖ ≤ √2 * Rbox D := norm_Q_mul_Ak_le hρ hρρ hϱ i.1 hθ
  have hRw0 : 0 ≤ hL.Rw := hL.Rw_nonneg
  have hQY : ‖((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * fcY f‖ ≤ hL.Rw := by
    have h := hL.baseQ_le x hx
    rw [frobSq_eq_norm_sq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hRw0 two_ne_zero).1 h
  have hQM : ‖((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * (fcB f + (fcH f - 1) * Aᴴ)ᴴ‖ ≤ hL.Rw + 2 * (√2 * Rbox D) := by
    rw [← nodeOffset_W_eq hf A]
    have e : ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * (-(fcY f * (fcH f)ᴴ) + A * ((fcH f)ᴴ - 1)) =
        -((((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * fcY f) * (fcH f)ᴴ) + ((((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A) * (fcH f)ᴴ - ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A) := by
      simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, frob_mul_conjTranspose_unitary _ hHH]
    have := norm_sub_le ((((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A) * (fcH f)ᴴ) (((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A)
    rw [frob_mul_conjTranspose_unitary _ hHH] at this
    linarith
  have hS := abs_shift_recentre_le D ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) A hf q
  have hC := (hL.baseQC_le x hx q)
  have hV : ‖tdV (b := B) L θ x‖ ≤ U0K' D Y₀ := by
    have := tdV_add_le' (CellInputP.ofK B hρ hρρ hϱ) i L hY₀ hx θ hθ
    have ha : 0 ≤ aR D + bR D := by unfold aR; have := Rhat_nonneg D; have := (bR_pos D).le; linarith
    linarith
  have hω := abs_nodes_omega_le (D := D) ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) (CEk B θ.1)
    ((CellInputP.ofK B hρ hρρ hϱ).isUnit_CE i.1.1 i.1.2 θ.1 hθ)
    ((CellInputP.ofK B hρ hρρ hϱ).loewner i.1.1 i.1.2 θ.1 hθ) θ.2.1 _ r hr hV q
  have e : tdSx (CellInputP.ofK B hρ hρρ hϱ) i.1 0 L θ x r q =
      fixerChartShift D ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) (fcC ((recentreU A)⁻¹ * f * recentreU A)) q +
        (nodes (mC D) θ.2.1 • omegaKN D (pieceWeight ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) (CEk B θ.1) 1) (tdV (b := B) L θ x) r) q := by
    simp [tdSx, ofInt]; rfl
  rw [e]
  have hQA0 := norm_nonneg (((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A)
  have t1 : ‖((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A‖ * ‖((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * (fcB f + (fcH f - 1) * Aᴴ)ᴴ‖ ≤
      √2 * Rbox D * (hL.Rw + 2 * (√2 * Rbox D)) :=
    mul_le_mul hQA hQM (norm_nonneg _) (by have := Rbox_nonneg (D := D); positivity)
  have t2 : ‖((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * fcY f‖ * ‖((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) * A‖ ≤ hL.Rw * (√2 * Rbox D) :=
    mul_le_mul hQY hQA hQA0 hRw0
  refine (abs_add_le _ _).trans ?_
  have : |fixerChartShift D ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) (fcC f) q| ≤ hL.RS := by simpa [hfdef, nodeFix] using hC
  linarith

end C1

end New.Strip34.Cover
