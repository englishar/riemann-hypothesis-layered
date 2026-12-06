module

public import Strip.New.Strip.Cover.TubeG

set_option autoImplicit false

/-! # Side conditions and the per-θ cost

* `measurableSet_baseY`, `measurableSet_baseS`, `volume_baseY_ne_zero/_ne_top`,
  `volume_baseS_ne_zero/_ne_top` (`Q` unit, radii positive).
* `SepLift.c_pos`, `tube_hc`: `0 < openCellConst · L.c^{k-1}`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix ENNReal Set Metric

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

section Side

variable {P : Parameters} {D : Data P}

lemma continuous_frobSq {m l : Type*} [Fintype m] [Fintype l] :
    Continuous (frobSq : Matrix m l ℂ → ℝ) := by
  unfold frobSq
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (((continuous_apply j).comp (continuous_apply i)).norm).pow 2

lemma continuous_frobSq_mulQ (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Continuous fun Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ ↦ frobSq (Q * Y) :=
  continuous_frobSq.comp (continuous_const.matrix_mul continuous_id)

lemma measurableSet_baseY (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (Rw : ℝ) :
    MeasurableSet (baseY (D := D) Q Rw) :=
  measurableSet_le (continuous_frobSq_mulQ Q).measurable measurable_const

lemma volume_baseY_ne_zero (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) {Rw : ℝ}
    (hRw : 0 < Rw) : volume (baseY (D := D) Q Rw) ≠ 0 := by
  have hO : IsOpen {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ | frobSq (Q * Y) < Rw ^ 2} :=
    isOpen_lt (continuous_frobSq_mulQ Q) continuous_const
  have h0 : (0 : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) ∈
      {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ | frobSq (Q * Y) < Rw ^ 2} := by
    simp only [mem_ofPred_eq, Matrix.mul_zero, frobSq, Matrix.zero_apply, norm_zero]
    simp; positivity
  have hsub : {Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ | frobSq (Q * Y) < Rw ^ 2} ⊆
      baseY (D := D) Q Rw := fun Y hY ↦ show frobSq (Q * Y) ≤ Rw ^ 2 from le_of_lt hY
  exact (lt_of_lt_of_le (hO.measure_pos volume ⟨0, h0⟩) (measure_mono hsub)).ne'

lemma volume_ne_top_of_entry_le {m l : Type} [Fintype m] [DecidableEq m] [Fintype l]
    {s : Set (Matrix m l ℂ)} {C : ℝ} (h : ∀ Y ∈ s, ∀ i j, ‖Y i j‖ ≤ C) : volume s ≠ ⊤ := by
  have hsub : s ⊆ Set.pi univ fun _ : m ↦ Set.pi univ fun _ : l ↦ Metric.closedBall (0 : ℂ) C :=
    fun Y hY i _ j _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using h Y hY i j
  have hc : IsCompact (Set.pi univ fun _ : m ↦ Set.pi univ fun _ : l ↦
      Metric.closedBall (0 : ℂ) C) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  rw [New.volume_matrix_eq_pi]
  exact ne_top_of_le_ne_top (hc.measure_lt_top (μ := volume)).ne (measure_mono hsub)

open scoped Matrix.Norms.Frobenius in
lemma volume_baseY_ne_top {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det)
    {Rw : ℝ} (hRw : 0 ≤ Rw) : volume (baseY (D := D) Q Rw) ≠ ⊤ := by
  refine volume_ne_top_of_entry_le (C := ‖Q⁻¹‖ * Rw) fun Y hY i j ↦ ?_
  have hY' : ‖Q * Y‖ ≤ Rw := by
    have h := hY
    change frobSq (Q * Y) ≤ Rw ^ 2 at h
    rw [frobSq_eq_norm_sq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hRw two_ne_zero).1 h
  have e : Y = Q⁻¹ * (Q * Y) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  refine (norm_entry_le_frob Y i j).trans ?_
  calc ‖Y‖ = ‖Q⁻¹ * (Q * Y)‖ := by rw [← e]
    _ ≤ ‖Q⁻¹‖ * ‖Q * Y‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ‖Q⁻¹‖ * Rw := mul_le_mul_of_nonneg_left hY' (norm_nonneg _)

lemma measurableSet_box (RS : ℝ) :
    MeasurableSet {u : CellIdx D → ℝ | ∀ p, |u p| ≤ RS} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun p ↦ measurableSet_le (measurable_pi_apply p).abs measurable_const

lemma measurableSet_baseS (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (RS : ℝ) :
    MeasurableSet (baseS (D := D) Q RS) :=
  (skewChartL Q).continuous_of_finiteDimensional.measurable (measurableSet_box (D := D) RS)

lemma volume_baseS_eq {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det)
    {RS : ℝ} (hRS : 0 ≤ RS) :
    volume (baseS (D := D) Q RS) =
      Measure.addHaarScalarFactor (volume.map (skewChartE hQ)) volume *
        ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D) := by
  rw [show baseS (D := D) Q RS = {s | skewChartL Q s ∈ {u : CellIdx D → ℝ | ∀ p, |u p| ≤ RS}}
    from rfl, volume_preimage_skewChart hQ (measurableSet_box (D := D) RS), volume_box RS hRS]

lemma volume_baseS_ne_top {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det)
    {RS : ℝ} (hRS : 0 ≤ RS) : volume (baseS (D := D) Q RS) ≠ ⊤ := by
  rw [volume_baseS_eq hQ hRS]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

lemma volume_baseS_ne_zero {Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ} (hQ : IsUnit Q.det)
    {RS : ℝ} (hRS : 0 < RS) : volume (baseS (D := D) Q RS) ≠ 0 := by
  rw [volume_baseS_eq hQ hRS.le]
  refine mul_ne_zero ?_ (pow_ne_zero _ (ENNReal.ofReal_pos.2 (by linarith)).ne')
  exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

lemma tube_hc {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁}
    {Ω : Set D.shape.G₁} (L : SepLift D v γ Ω) :
    0 < D.shape.openCellConst * L.c ^ (D.shape.k - 1) :=
  mul_pos D.shape.openCellConst_pos (pow_pos L.c_pos _)

end Side

section Clip

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Sx` clipped to the node support `‖r + v‖ ≤ b` (it does not change `smoothP`). -/
def clipSx {Θ : Type} (b : ℝ) (v : Θ → X → E) (Sx : Θ → X → E → ι → ℝ) :
    Θ → X → E → ι → ℝ :=
  fun θ x r ↦ if ‖r + v θ x‖ ≤ b then Sx θ x r else 0

lemma smoothFamP_clipSx {Θ : Type} (b : ℝ) (c₁ : Θ → X → ℂ) (v : Θ → X → E)
    (Sx : Θ → X → E → ι → ℝ) (θ : Θ) :
    smoothFamP b c₁ v (clipSx b v Sx) θ = smoothFamP b c₁ v Sx θ := by
  funext ξ x
  by_cases h : ‖ξ.1 + v θ x‖ ≤ b
  · have e : clipSx b v Sx θ x ξ.1 = Sx θ x ξ.1 := by simp only [clipSx]; exact if_pos h
    simp only [smoothFamP, smoothP]
    split_ifs with h1 h2 h2 <;> simp_all
  · simp only [smoothFamP, smoothP, h, false_and, ite_false]

/-- Shifting `S_x` by a constant `s` is a translation of `ξ.2` in `smoothP`. -/
lemma smoothFamP_add_const {Θ : Type} (b : ℝ) (c₁ : Θ → X → ℂ) (v : Θ → X → E)
    (Sx : Θ → X → E → ι → ℝ) (s : ι → ℝ) (θ : Θ) (ξ : E × (ι → ℝ)) :
    smoothFamP b c₁ v (fun θ x r ↦ Sx θ x r + s) θ ξ =
      smoothFamP b c₁ v Sx θ (ξ + ((0 : E), s)) := by
  have e : ξ + ((0 : E), s) = (ξ.1, ξ.2 + s) := Prod.ext (add_zero _) rfl
  rw [e]; funext x
  have key : ξ.2 + s + Sx θ x ξ.1 = ξ.2 + (Sx θ x ξ.1 + s) := by abel
  simp only [smoothFamP, smoothP]
  split_ifs with h1 h2 h2 <;> simp_all

/-- **Step 2(a): the class shift `σ` is invisible to `supCost`** when the weight depends on `ξ.1`
only (translate `ξ.2`; `volume.prod volume` is translation invariant). -/
theorem supCost_smoothFamP_add_const {Θ : Type} (m : Measure X) (b : ℝ) (c₁ : Θ → X → ℂ)
    (v : Θ → X → E) (Sx : Θ → X → E → ι → ℝ) (s : ι → ℝ) (θ : Θ) (g : E → ℝ≥0∞) :
    supCost m ((volume : Measure E).prod (volume : Measure (ι → ℝ)))
        (smoothFamP b c₁ v (fun θ x r ↦ Sx θ x r + s) θ) (fun ξ ↦ g ξ.1) =
      supCost m ((volume : Measure E).prod (volume : Measure (ι → ℝ)))
        (smoothFamP b c₁ v Sx θ) (fun ξ ↦ g ξ.1) := by
  unfold supCost
  simp_rw [smoothFamP_add_const]
  convert lintegral_add_right_eq_self (μ := (volume : Measure E).prod (volume : Measure (ι → ℝ)))
    (fun ξ ↦ (∫⁻ x, ‖smoothFamP b c₁ v Sx θ ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * g ξ.1)
    ((0 : E), s) using 3 with ξ
  simp

/-- **`smoothFamFibre_le` with `|S_x|` bounded only on the node support** `‖r + v‖ ≤ b`
(`tdSx` carries the linear phase `ω(v, r)`, unbounded in `r`). -/
theorem smoothFamFibre_le_supp {Θ : Type} (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ)
    (m : Measure X) [SFinite m] {b a ε : ℝ} (hb : 0 < b) (ha : 0 < a) (hε0 : 0 < ε)
    (hε1 : ε < 1) (c₁ : Θ → X → ℂ) (v : Θ → X → E) (Sx : Θ → X → E → ι → ℝ) (θ : Θ)
    (hvm : Measurable (v θ)) (hSx : Measurable fun w : X × E ↦ Sx θ w.1 w.2)
    {𝔅 : Set X} (h𝔅 : MeasurableSet 𝔅) (hm : m 𝔅ᶜ = 0)
    {C₁ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hc₁ : ∀ x ∈ 𝔅, ‖c₁ θ x‖ₑ ≤ C₁)
    (hvK : ∀ x ∈ 𝔅, v θ x ∈ K) {R Rs : ℝ} (hR0 : 0 ≤ R) (hRs0 : 0 ≤ Rs)
    (hR : ∀ x ∈ 𝔅, ‖v θ x‖ ≤ R)
    (hRs : ∀ x ∈ 𝔅, ∀ r, ‖r + v θ x‖ ≤ b → ∀ q, |Sx θ x r q| ≤ Rs)
    {Q : E × (ι → ℝ) → ℝ≥0∞} {g : BlkT K L → ℝ≥0∞} (hgm : Measurable g)
    (hQ : ∀ ξ, Q ξ ≤ g (blockIso K L ξ.1).2) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    {c : EuclideanSpace ℝ (Fin (Module.finrank ℝ L))}
    (hg2 : ∀ t : BlkT K L, g t ^ 2 ≤ M * (closedBall c a).indicator
      (fun tP ↦ ENNReal.ofReal (fibreRad a (tP - c) ^ Module.finrank ℝ K)) t.fst) :
    supCost m (volume.prod volume) (smoothFamP b c₁ v Sx θ) Q ≤
      C₁ * (volume (closedBall (0 : E) b) *
        (ENNReal.ofReal ((b + R) ^ Module.finrank ℝ K) *
          ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι * m univ * M *
          ENNReal.ofReal ((a / b) ^ (Module.finrank ℝ K +
              Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)))) /
            (√(1 - ε ^ 2) ^ (Module.finrank ℝ K +
              Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)))) *
              ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ)))))) ^
          (1 / 2 : ℝ)) := by
  rw [← smoothFamP_clipSx]
  have hS : MeasurableSet {w : X × E | ‖w.2 + v θ w.1‖ ≤ b} :=
    measurableSet_le (measurable_snd.add (hvm.comp measurable_fst)).norm measurable_const
  have hSx' : Measurable fun w : X × E ↦ clipSx b v Sx θ w.1 w.2 :=
    Measurable.ite hS hSx measurable_const
  refine smoothFamFibre_le K L m hb ha hε0 hε1 c₁ v (clipSx b v Sx) θ hvm hSx' h𝔅 hm hC₁ hc₁
    hvK hR0 hRs0 hR (fun x hx r q ↦ ?_) hgm hQ hM hg2
  unfold clipSx
  split_ifs with h
  · exact hRs x hx r h q
  · simpa using hRs0

end Clip

/-! ### Sharp offset bound: the `√κ` and `√2` in `W` are bounding artefacts

`frob_frobVV_le` bounds `‖M Hᴴ‖_F ≤ ‖M‖_F‖H‖_F = √κ‖M‖_F`; Frobenius is unitarily invariant,
so `‖M Hᴴ‖_F = ‖M‖_F`. `frob_CEk_mul_le_Q` uses `η ≤ 1`; the piece gives `1 + η`, `η = 1/(ϱκ)`.
Hence `‖v‖ ≤ √(1+1/(ϱκ))·R_w + 2R_box` and `((b+‖v‖)λ/R_w)^{ϱκ} = e^{O(1)}` under `Rw_ge`. -/

section Sharp
open ProbabilityTheory
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder
variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ}

lemma frob_mul_conjTranspose_unitary {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (M : Matrix m l ℂ) {H : Matrix l l ℂ} (hH : H * Hᴴ = 1) : ‖M * Hᴴ‖ = ‖M‖ := by
  have hH' : Hᴴ * Hᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hH
  have h := frobSq_mul_unitary M hH'
  rw [frobSq_eq_norm_sq, frobSq_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **Sharp `|v_j|` bound**: `‖frobVV‖ ≤ Y₀ + 2R` (no `√κ`). -/
theorem frob_frobVV_le_sharp (b : SliceBase D γ) (j : Fin (mC D + 1)) {x : Coord (n D)}
    {R Y₀ : ℝ} (hR : 0 ≤ R) (hq : shearQ b.Z x ≤ R ^ 2) {f : D.shape.G₁} (hf : f ∈ besselFixer)
    (hY : ‖CEk b x * fcY f‖ ≤ Y₀) : ‖frobVV b j f x‖ ≤ Y₀ + 2 * R := by
  obtain ⟨hHH, -, -, -, -⟩ := fixerCols_spec hf
  have hB := fixer_Y_eq hf
  set M := CEk b x * (btK b f x)ᴴ
  have eM : M = -(CEk b x * fcY f * (fcH f)ᴴ) +
      (CEk b x * (cplus (CEk b x) * Kk b x)) * (fcH f - 1)ᴴ := by
    have hB' : (fcB f)ᴴ = -(fcY f * (fcH f)ᴴ) := by rw [hB, neg_neg]
    simp only [M, btK, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Ak_eq, hB']
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
  have hn : 1 ≤ √(nodes (mC D) j) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (one_le_nodes _ j)
  have hv : ‖frobVV b j f x‖ ≤ ‖M‖ := by
    have e1 : ‖frobL D (colK D M)‖ = ‖M‖ := by
      have := norm_frobL_sq (D := D) (colK D M)
      rw [frobSq_colK, frobSq_eq_norm_sq] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    show ‖(√(nodes (mC D) j))⁻¹ • frobL D (colK D M)‖ ≤ _
    rw [norm_smul, e1, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)
  have hK := frob_Kk_le b hR hq
  have hP : ‖CEk b x * (cplus (CEk b x) * Kk b x)‖ ≤ R :=
    frob_le_of_frobSq_le hR ((frobSq_proj_le _ (isUnit_CEk b x) _).trans
      ((frobSq_eq_norm_sq _).trans_le (pow_le_pow_left₀ (norm_nonneg _) hK 2)))
  set A := CEk b x * (cplus (CEk b x) * Kk b x)
  have hA1 : ‖A * (fcH f - 1)ᴴ‖ ≤ 2 * ‖A‖ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [frob_mul_conjTranspose_unitary A hHH]; linarith
  refine hv.trans ?_
  rw [eM]
  calc ‖-(CEk b x * fcY f * (fcH f)ᴴ) + A * (fcH f - 1)ᴴ‖
      ≤ ‖CEk b x * fcY f * (fcH f)ᴴ‖ + ‖A * (fcH f - 1)ᴴ‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ Y₀ + 2 * R := by
      rw [frob_mul_conjTranspose_unitary _ hHH]; linarith

/-- **Fine `|C_E N| ≤ √(1+η)·|Q N|`** on an `ofK` piece (`Pk_le_fine` at the centre). -/
lemma frob_CEk_mul_le_Q_fine (B : SliceBase D γ) (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D)
    (hϱ : 1 ≤ D.shape.ϱ) (k : ClassIdx B) (i : (CellInputP.ofK B hρ hρρ hϱ).J k)
    {x : Coord (n D)} (hx : x ∈ (CellInputP.ofK B hρ hρρ hϱ).piece k i) {l : Type*} [Fintype l]
    (N : Matrix (Fin D.shape.ϱ) l ℂ) :
    ‖CEk B x * N‖ ≤ √(1 + etaP D) * ‖(CellInputP.ofK B hρ hρρ hϱ).Q k i * N‖ := by
  have h := Pk_le_fine B hϱ card_kappa_pos k i.1.1 (centreP_mem B k i) hx
  have hη : 0 ≤ 1 + etaP D := by unfold etaP; positivity
  rw [Matrix.le_iff] at h
  have hLo : ((((1 + etaP D : ℝ)) : ℂ) • ((Qk B (centreP B k i))ᴴ * Qk B (centreP B k i)) -
      (CEk B x)ᴴ * CEk B x).PosSemidef := by
    rw [Qk_gram]; simpa using h
  have hf : frobSq (CEk B x * N) ≤ (1 + etaP D) * frobSq (Qk B (centreP B k i) * N) := by
    rw [frobSq_cols', frobSq_cols', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [col_mul', col_mul']
    exact nsq_le_of_loewner_c _ _ _ hLo _
  rw [frobSq_eq_norm_sq, frobSq_eq_norm_sq] at hf
  show ‖CEk B x * N‖ ≤ √(1 + etaP D) * ‖Qk B (centreP B k i) * N‖
  have h2 : (√(1 + etaP D) * ‖Qk B (centreP B k i) * N‖) ^ 2 =
      (1 + etaP D) * ‖Qk B (centreP B k i) * N‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2 ▸ hf)

end Sharp

/-! ### The sharp Følner ratio is `≤ e³` (no `κ`-linear exponent) -/

section SharpFolner
variable {P : Parameters} (D : Data P)

lemma n_le_bR : (n D : ℝ) ≤ bR D := by
  have hρ := one_le_ρ D
  have hn : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hR : 1 ≤ Rhat D := by
    unfold Rhat
    have h6 : (1 : ℝ) ≤ √(6 * n D) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have : (1 : ℝ) ≤ ρ D ^ 2 := one_le_pow₀ hρ
    nlinarith
  have hN : 2 * (n D : ℝ) ≤ Nhat D := by
    rw [Nhat_eq]; unfold NhatN; push_cast
    have : (0 : ℝ) ≤ D.shape.k := Nat.cast_nonneg _
    nlinarith
  unfold bR
  have : 0 ≤ Nhat D := by linarith
  nlinarith

end SharpFolner

/-! ### Step 1: sharp re-instantiation (`Y₀ = √(1+η)·R_w`, `U₀ = Y₀ + 2R_box + a + b`) -/

section SharpAssembly
open ProbabilityTheory
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder
variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}
  {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}
variable {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

variable (D) in
/-- The **sharp** node cut radius `U₀ = Y₀ + 2R_box + a + b` (`frob_frobVV_le_sharp`). -/
def U0K' (Y₀ : ℝ) : ℝ := Y₀ + 2 * Rbox D + aR D + bR D

lemma tdV_add_le' (c : CellInputP (sliceShearK b hρ hρρ)) (i : CellClassIdxP c)
    (L : SepLift D v γ Ω) {Y₀ : ℝ} (hY₀ : CYBound c i.1 L Y₀) {x : D.shape.FixerFactors}
    (hx : x ∈ L.𝔅) (θ : TubeΘ D) (hθ : θ.1 ∈ c.pc i.1) :
    ‖tdV (b := b) L θ x‖ + aR D + bR D ≤ U0K' D Y₀ := by
  have h := frob_frobVV_le_sharp (f := nodeFix b (L.t x)) b θ.2.1 Rbox_nonneg
    (shearQ_le_Rbox c i.1 hθ) (nodeFix_mem L x) (hY₀ x hx θ.1 hθ)
  show ‖frobVV b θ.2.1 (nodeFix b (L.t x)) θ.1‖ + aR D + bR D ≤ _
  unfold U0K'; linarith

/-- **`TubeCostInput` from the cost bound, sharp `U₀`** (`U0K'`). -/
def tubeCostInputOf' (c : CellInputP (sliceShearK b hρ hρρ)) (i : CellClassIdxP c)
    (L : SepLift D v γ Ω) {Y₀ : ℝ} (hY₀ : CYBound c i.1 L Y₀)
    (hcost : ∫⁻ θ, supCost ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (volume.prod volume)
      (smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L) (tdSx c i.1 i.2 L) θ)
        (fun ξ ↦ L.canonQ (phiTube c i.1 (CAof D (U0K' D Y₀)) θ ξ))
          ∂(tubeMeasure c i.1) ≤ ENNReal.ofReal (SepBound D γ)) :
    TubeCostInput c i L where
  U₀ := U0K' D Y₀
  V_le _ hx θ hθ := tdV_add_le' c i L hY₀ hx θ hθ
  CA := CAof D (U0K' D Y₀)
  JFA_le θ _ z _ hu := JFA_le_CAof c θ z hu
  JFA_bdd z _ θJ := JFA_bdd_box c i.1 z θJ
  CO x := jBound (n D) (wBound D (Rbox D) (Rbox D * ‖fcY (nodeFix b (L.t x))‖))
  JFO_le x θ hθ := norm_JFO_le _ (entry_lam_offK_le b Rbox_nonneg (shearQ_le_Rbox c i.1 hθ)
    (nodeFix_mem L x) ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (frob_CEk_le b Rbox_nonneg (shearQ_le_Rbox c i.1 hθ)) (norm_nonneg _)))) θ.2.2
  φ := phiTube c i.1 (CAof D (U0K' D Y₀))
  measurable_φ := measurable_phiTube c i.1 _
  q_le_φ θ ξ y _ := q_le_phiTube c i.1 L (fun θ _ z _ hu ↦ JFA_le_CAof c θ z hu) θ ξ y
  cost_le := hcost

/-- `tdSx` at class shift `σ` is the `σ = 0` one shifted by the constant `−σ`. -/
lemma tdSx_eq_add_const (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (σ : CellIdx D → ℤ) (L : SepLift D v γ Ω) :
    tdSx c p σ L = fun θ x r ↦ tdSx c p 0 L θ x r + -ofInt σ := by
  funext θ x r q
  simp only [tdSx, ofInt, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
    Int.cast_zero, sub_zero]
  ring

/-- **Step 2(a) at the tube**: the class shift `σ = i.2` drops out of the per-θ cost once the
weight depends on `ξ.1` only (`canonQ_phiTube_le_tubeGf`). -/
theorem supCost_tdSx_sigma (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c)
    (σ : CellIdx D → ℤ) (L : SepLift D v γ Ω) (m : Measure D.shape.FixerFactors)
    (θ : TubeΘ D) (g : AhatE D → ℝ≥0∞) :
    supCost m (volume.prod volume) (smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L)
        (tdSx c p σ L) θ) (fun ξ ↦ g ξ.1) =
      supCost m (volume.prod volume) (smoothFamP (bR D) (tdC1 (b := b) L) (tdV (b := b) L)
        (tdSx c p 0 L) θ) (fun ξ ↦ g ξ.1) := by
  rw [tdSx_eq_add_const c p σ L]
  exact supCost_smoothFamP_add_const m _ _ _ _ _ θ g

end SharpAssembly

end New.Strip34.Cover
