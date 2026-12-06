module

public import Strip.New.Strip.Cover.FibreF
public import Strip.New.Strip.Cover.ChartBase
public import Strip.New.Strip.Cover.ClassPieceTwist
public import Strip.New.Strip.Cover.TubeBNet
public import Strip.New.Strip.Cover.Interface

set_option autoImplicit false

/-! # (MB-F) base side of the tube mass at the class chart

* **`chartBase_eq_preimage`**: `chartBase Q = (leviParams Q⁻¹)⁻¹' chartBase 1`;
* **`volume_chartBase_GL`**: `vol(chartBase Q) = |det Q⁻¹|^{2k+2ϱ}·vol(chartBase 1)`;
* **`fixerMeasure_twistBase_chartBase_ge`**: `μ_c(twistBase k₀ (chartBase Q)) ≥
  C_c·vol U(κ)·|det Q⁻¹|^{2k+2ϱ}·vol(chartBase 1)`.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Matrix

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

lemma chartBase_eq_preimage (Q : GL (Fin D.shape.ϱ) ℂ) (Rw RS : ℝ) :
    chartBase (D := D) (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS =
      (fun q ↦ leviParams Q⁻¹ q) ⁻¹' chartBase (D := D) 1 Rw RS := by
  ext q
  simp only [chartBase, Set.mem_prod, Set.mem_preimage, baseY, baseS, Set.mem_setOf_eq]
  have h2 := skewOfReal_leviParams (𝔰 := D.shape) Q⁻¹ q
  simp only [inv_inv] at h2
  simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, h2]
  simp [leviParams, Matrix.mul_neg, Matrix.neg_mul]

lemma measurableSet_chartBase_one (Rw RS : ℝ) :
    MeasurableSet (chartBase (D := D) (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS) :=
  (isCompact_chartBase (by simp) Rw RS).isClosed.measurableSet

/-- **Jacobian of the class chart**: `vol(chartBase Q) = |det Q⁻¹|^{2k+2ϱ}·vol(chartBase 1)`. -/
theorem volume_chartBase_GL (Q : GL (Fin D.shape.ϱ) ℂ) (Rw RS : ℝ) :
    volume (chartBase (D := D) (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS) =
      ENNReal.ofReal (‖(((Q⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)).det‖ ^
        (2 * D.shape.k + 2 * D.shape.ϱ)) * volume (chartBase (D := D) 1 Rw RS) := by
  have hm1 := measurableSet_chartBase_one (D := D) Rw RS
  have hF : Measurable ((chartBase (D := D) 1 Rw RS).indicator
      (1 : D.shape.UnipotentParams → ℝ≥0∞)) := measurable_one.indicator hm1
  rw [chartBase_eq_preimage, ← lintegral_indicator_one (hm1.preimage (measurable_leviParams' _)),
    ← lintegral_indicator_one hm1, ← lintegral_leviParams hF Q⁻¹]
  rfl

/-- **Base side**: `μ_c(twistBase k₀ (chartBase Q)) ≥ C_c·vol U(κ)·|det Q⁻¹|^{2k+2ϱ}·vol(chartBase 1)`. -/
theorem fixerMeasure_twistBase_chartBase_ge (c : ℝ) {k₀ : D.shape.G₁} (hk₀ : k₀ ∈ besselFixer)
    (Q : GL (Fin D.shape.ϱ) ℂ) (Rw RS : ℝ) :
    ENNReal.ofReal (D.shape.openCellConst * c ^ (D.shape.k - 1)) *
        ((volume : Measure (U (1 : Matrix D.shape.κ D.shape.κ ℂ))) Set.univ *
          (ENNReal.ofReal (‖(((Q⁻¹ : GL (Fin D.shape.ϱ) ℂ) :
            Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)).det‖ ^ (2 * D.shape.k + 2 * D.shape.ϱ)) *
            volume (chartBase (D := D) 1 Rw RS))) ≤
      D.shape.fixerMeasure c (twistBase k₀ (chartBase (D := D)
        (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS)) := by
  rw [← volume_chartBase_GL]
  exact fixerMeasure_twistBase_ge c hk₀ (isCompact_chartBase ((Matrix.isUnit_iff_isUnit_det _).1 Q.isUnit) Rw RS)

/-! ### Volume ratio `vol(unipBallF R′) / vol(chartBase 1 R_w R_S)` -/

section Ratio
open Matrix.Norms.L2Operator
open scoped Pointwise

lemma frobSq_smul_real {m l : Type*} [Fintype m] [Fintype l] (c : ℝ) (M : Matrix m l ℂ) :
    frobSq (c • M) = c ^ 2 * frobSq M := by
  unfold frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.smul_apply, norm_smul, mul_pow, sq_abs]

lemma frobBall_smul {m l : Type*} [Fintype m] [Fintype l] {c : ℝ} (hc : 0 < c) (r : ℝ) :
    {Y : Matrix m l ℂ | frobSq Y ≤ (c * r) ^ 2} = c • {Y : Matrix m l ℂ | frobSq Y ≤ r ^ 2} := by
  ext Y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [Set.mem_setOf_eq, frobSq_smul_real, inv_pow, mul_pow]
  rw [inv_mul_le_iff₀ (by positivity)]

lemma entry_norm_le_l2 {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (M : Matrix m l ℂ) (i : m) (j : l) : ‖M i j‖ ≤ ‖M‖ := by
  have hrow : ∑ j, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    have h := l2_opNorm_mulVec Mᴴ (EuclideanSpace.single i (1 : ℂ))
    have hn : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp
    rw [hn, mul_one, l2_opNorm_conjTranspose] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply,
      Matrix.conjTranspose_apply]
  have : ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ ‖M i j‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ j)).trans hrow
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- The `S`-box of `chartBase 1`. -/
def boxS (D : Data P) (r : ℝ) : Set (Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ) :=
  {s | ∀ p, |chartSL (D := D) 1 s p| ≤ r}

lemma boxS_smul {c : ℝ} (hc : 0 < c) (r : ℝ) : boxS D (c * r) = c • boxS D r := by
  ext s
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [boxS, Set.mem_setOf_eq, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos hc]
  refine forall_congr' fun p ↦ ?_
  rw [inv_mul_le_iff₀ hc]

lemma skewBall_subset_boxS (R : ℝ) :
    {s : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ | ‖skewOfReal s‖ ≤ R} ⊆ boxS D R := by
  intro s hs p
  simp only [Set.mem_setOf_eq] at hs
  have he := entry_norm_le_l2 (skewOfReal s) p.1 p.2
  rw [chartSL_apply (D := D)]
  simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, skewCoords]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (by simpa using he.trans hs)
  · exact (Complex.abs_im_le_norm _).trans (by simpa using he.trans hs)

lemma chartBase_one_eq (Rw RS : ℝ) :
    chartBase (D := D) 1 Rw RS =
      {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ | frobSq Y ≤ Rw ^ 2} ×ˢ boxS D RS := by
  ext q
  simp only [chartBase, baseY, baseS, boxS, Set.mem_prod, Set.mem_setOf_eq, Matrix.one_mul]
  refine and_congr Iff.rfl (forall_congr' fun p ↦ ?_)
  rw [chartSL_apply (D := D), Matrix.one_mul]

lemma unipBallF_subset (R : ℝ) (hR : 0 ≤ R) :
    unipBallF D.shape R ⊆
      {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ | frobSq Y ≤ R ^ 2} ×ˢ boxS D (R ^ 2) := by
  rintro q ⟨h1, h2⟩
  refine ⟨?_, skewBall_subset_boxS _ h2⟩
  simp only [Set.mem_setOf_eq]
  exact (Real.sqrt_le_left hR).1 h1 |>.trans (le_refl _)

lemma finrank_Y : Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) = 2 * D.shape.ϱ * D.shape.k := by
  rw [Module.finrank_matrix, Complex.finrank_real_complex, Fintype.card_fin]
  show _ = 2 * D.shape.ϱ * Fintype.card D.shape.κ
  ring

lemma finrank_S : Module.finrank ℝ (Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℝ) = D.shape.ϱ ^ 2 := by
  rw [Module.finrank_matrix]; simp; ring

/-- **Volume ratio**: `vol(unipBallF R′) ≤ (R′/R_w)^{2ϱk}·(R′²/R_S)^{ϱ²}·vol(chartBase 1 R_w R_S)`. -/
theorem volume_unipBallF_le_chartBase {R Rw RS : ℝ} (hR : 0 < R) (hw : 0 < Rw) (hs : 0 < RS) :
    volume (unipBallF D.shape R) ≤
      ENNReal.ofReal ((R / Rw) ^ (2 * D.shape.ϱ * D.shape.k) * (R ^ 2 / RS) ^ (D.shape.ϱ ^ 2)) *
        volume (chartBase (D := D) 1 Rw RS) := by
  refine (measure_mono (unipBallF_subset (D := D) R hR.le)).trans (le_of_eq ?_)
  have hY : {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ | frobSq Y ≤ R ^ 2} =
      (R / Rw) • {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ | frobSq Y ≤ Rw ^ 2} := by
    rw [← frobBall_smul (div_pos hR hw), div_mul_cancel₀ _ hw.ne']
  have hS : boxS D (R ^ 2) = (R ^ 2 / RS) • boxS D RS := by
    rw [← boxS_smul (div_pos (by positivity) hs), div_mul_cancel₀ _ hs.ne']
  rw [chartBase_one_eq, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, hY, hS,
    Measure.addHaar_smul, Measure.addHaar_smul, finrank_Y, finrank_S,
    abs_pow, abs_pow, abs_of_pos (div_pos hR hw), abs_of_pos (div_pos (by positivity) hs),
    ENNReal.ofReal_mul (by positivity)]
  ring

end Ratio

/-! ### The tube mass over the class-chart base -/

section Mass
open scoped ComplexOrder MatrixOrder

/-- **`tubeMass_le` over `chartBase Q`** (generic): for `A ⊆ shiftedBallF Q R σ` (`σ` skew) with
`det(1+G̃⁻¹) ≤ e^κ` on `A ⊆ frameBox ρ′`, a Löwner net `N` at `κ`, `𝔳 ≤ V`, the tube mass over
`twistBase k₀ (chartBase Q R_w R_S)` is `≤ TubeMassBound` once the real inequality `hnum` holds.
The chart Jacobian `|det Q⁻¹|^{2k+2ϱ}` cancels between fibre and base. -/
theorem tubeMass_le_chartBase {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
    {A : Set D.shape.G₁} (hA : MeasurableSet A) {ρ' : ℝ} (hAρ : A ⊆ frameBox ρ') {κ : ℝ}
    (hκ : ∀ y ∈ A, (1 + phiGramInv y).det.re ≤ Real.exp κ)
    {N : Finset (Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)} (hN : LoewnerNet D.shape.ϱ κ N)
    (Q : GL (Fin D.shape.ϱ) ℂ) {R : ℝ} {σ : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ}
    (hσ : σᴴ = -σ) (hAQ : A ⊆ shiftedBallF Q R σ)
    {c : ℝ} (hc : 0 < c) {k₀ : D.shape.G₁} (hk₀ : k₀ ∈ besselFixer)
    {Rw RS : ℝ} (hR : 0 < R) (hw : 0 < Rw) (hs : 0 < RS)
    {𝔳 : ℝ≥0∞} (h𝔳 : 𝔳 ≠ ⊤) {V : ℝ} (hV : 𝔳.toReal ≤ V)
    (hnum : (N.card : ℝ) * ((R / Rw) ^ (2 * D.shape.ϱ * D.shape.k) * (R ^ 2 / RS) ^ (D.shape.ϱ ^ 2) /
        (D.shape.openCellConst * c ^ (D.shape.k - 1)) * V *
        ((Real.pi * (4 * ρ' ^ 2)) ^
          Fintype.card {p : Fin (D.shape.ϱ + 1) × Fin (D.shape.ϱ + 1) // p.1 < p.2} *
          (2 ^ D.shape.ϱ * Real.exp κ) ^ D.shape.ϱ) *
        Fintype.card (D.filling.besselSystem v).Index) ≤ TubeMassBound D v γ) :
    (D.shape.fixerMeasure c (twistBase k₀ (chartBase (D := D)
        (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS)))⁻¹ * 𝔳 *
      tubeMeas (D.filling.besselSystem v) A 1 .univ ≤ ENNReal.ofReal (TubeMassBound D v γ) := by
  set r := (R / Rw) ^ (2 * D.shape.ϱ * D.shape.k) * (R ^ 2 / RS) ^ (D.shape.ϱ ^ 2) with hr
  set a := D.shape.openCellConst * c ^ (D.shape.k - 1) with ha
  set X := (Real.pi * (4 * ρ' ^ 2)) ^
      Fintype.card {p : Fin (D.shape.ϱ + 1) × Fin (D.shape.ϱ + 1) // p.1 < p.2} *
      (2 ^ D.shape.ϱ * Real.exp κ) ^ D.shape.ϱ with hX
  set I := Fintype.card (D.filling.besselSystem v).Index
  set d := ‖(((Q⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)).det‖ ^
      (2 * D.shape.k + 2 * D.shape.ϱ) with hd
  set μB := D.shape.fixerMeasure c (twistBase k₀ (chartBase (D := D)
        (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS))
  set V1 := volume (chartBase (D := D) (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS)
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg.trans hV
  have ha0 : 0 < a := mul_pos D.shape.openCellConst_pos (pow_pos hc _)
  have hd0 : 0 < d := pow_pos (norm_pos_iff.2
    ((Matrix.isUnit_iff_isUnit_det _).1 (Q⁻¹).isUnit).ne_zero) _
  have hV1 : V1 ≠ 0 := volume_chartBase_ne_zero (D := D) 1 hw hs
  have hV1t : V1 ≠ ⊤ := (isCompact_chartBase (D := D) (by simp) Rw RS).measure_lt_top.ne
  have hB := fixerMeasure_twistBase_chartBase_ge c hk₀ Q Rw RS
  rw [measure_univ, one_mul] at hB
  have hK := volume_unipBallF_le_chartBase (D := D) hR hw hs
  have hdV0 : ENNReal.ofReal d * V1 ≠ 0 := mul_ne_zero (by simpa using hd0) hV1
  have hdVt : ENNReal.ofReal d * V1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV1t
  have key : μB⁻¹ * (ENNReal.ofReal d * volume (unipBallF D.shape R)) ≤ ENNReal.ofReal (r / a) := by
    calc μB⁻¹ * (ENNReal.ofReal d * volume (unipBallF D.shape R))
        ≤ (ENNReal.ofReal a * (ENNReal.ofReal d * V1))⁻¹ *
            (ENNReal.ofReal d * (ENNReal.ofReal r * V1)) := by
          gcongr
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal r *
            ((ENNReal.ofReal d * V1)⁻¹ * (ENNReal.ofReal d * V1)) := by
          rw [ENNReal.mul_inv (Or.inr hdVt) (Or.inl ENNReal.ofReal_ne_top)]; ring
      _ = ENNReal.ofReal (r / a) := by
          rw [ENNReal.inv_mul_cancel hdV0 hdVt, mul_one, ← ENNReal.ofReal_inv_of_pos ha0,
            ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le), div_eq_inv_mul]
  have h𝔳V : 𝔳 ≤ ENNReal.ofReal V := by
    rw [← ENNReal.ofReal_toReal h𝔳]; exact ENNReal.ofReal_le_ofReal hV
  have hr0 : 0 ≤ r := by positivity
  have hX0 : 0 ≤ X := by positivity
  refine (tubeMass_le_phiNet_sum _ hA hAρ hκ hN
    (fun y ↦ lintegral_besselHaar₀_fibre_le_F Q R hσ hAQ y) μB 𝔳
    (M := r / a * V * X * I) ?_).trans ?_
  · calc μB⁻¹ * 𝔳 * (ENNReal.ofReal d * volume (unipBallF D.shape R) * ENNReal.ofReal X * (I : ℝ≥0∞))
        = μB⁻¹ * (ENNReal.ofReal d * volume (unipBallF D.shape R)) * 𝔳 * ENNReal.ofReal X *
            (I : ℝ≥0∞) := by ring
      _ ≤ ENNReal.ofReal (r / a) * ENNReal.ofReal V * ENNReal.ofReal X * (I : ℝ≥0∞) := by
          gcongr
      _ = ENNReal.ofReal (r / a * V * X * I) := by
          have h1 : 0 ≤ r / a := div_nonneg hr0 ha0.le
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h1,
            ← ENNReal.ofReal_mul (mul_nonneg h1 hV0),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1 hV0) hX0)]
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hnum)
    ring

end Mass

end New.Strip34.Cover
