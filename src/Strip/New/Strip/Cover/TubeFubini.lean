module

public import Strip.New.Strip.Cover.TubeSplitK
public import Strip.New.Strip.Cover.SepGram
public import Strip.New.Strip.Cover.ShearJLam

set_option autoImplicit false

/-! # Fubini over `θ = (Λ, j, θ_J)`

* `shearJ_mul_unitary`: `J(A U) = J(A)` for `U Uᴴ = 1` (`J` depends on `AAᴴ` only).
* **`shearJ_AK_fixer`**: `J(AK(tz)) = Σ_{θ_J} JFA(AK z, θ_J)·JFO(offK_f, θ_J)` (`AK_fixer`,
  `shearJ_add_finiteRank`).
* `TubeIdx D = Fin (m̂+1) × JIdx` (discrete), `tubeMeasure c p = vol|_{B_p} ⊗ count` (finite).
* **`cellχsP_eq_integral`**: for `t ∈ besselFixer`, any smoothing input `d` at `sliceShearK`,
  `χ_{p,σ}(t z) = ∫ θ, JFA(AK z)·JFO(offK_f)·α_j·∫ node(tz, Λ) ∂(vol|_{B_p} ⊗ count)`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Metric

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

lemma shearJ_mul_unitary {r p : ℕ} (A : Matrix (Fin r) (Fin p) ℂ) {U : Matrix (Fin p) (Fin p) ℂ}
    (hU : U * Uᴴ = 1) : shearJ (A * U) = shearJ A := by
  apply Complex.ofReal_injective
  rw [shearJ_eq_prod_leadGram, shearJ_eq_prod_leadGram]
  have e : (A * U) * (A * U)ᴴ = A * Aᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul]
  simp only [leadGram, e]

variable (D) in
/-- The discrete part `(j, θ_J)` of the tube parameter. -/
def TubeIdx : Type := Fin (mC D + 1) × JIdx (n D) (sliceCols D.shape)

instance : Fintype (TubeIdx D) := inferInstanceAs (Fintype (Fin _ × JIdx _ _))
instance : MeasurableSpace (TubeIdx D) := ⊤
instance : MeasurableSingletonClass (TubeIdx D) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}
  {c : CellInputP (sliceShearK b hρ hρρ)}

/-- The tube parameter measure `vol|_{B_p} ⊗ count`. -/
def tubeMeasure (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) :
    Measure (Coord (n D) × TubeIdx D) :=
  (volume.restrict (c.pc p)).prod Measure.count

instance (p : PieceIdx c) : IsFiniteMeasure (tubeMeasure c p) := by
  haveI : IsFiniteMeasure (volume.restrict (c.pc p)) :=
    isFiniteMeasure_restrict.2 (volume_pc_lt_top c p).ne
  unfold tubeMeasure; infer_instance

lemma continuous_gramFO {m : Type} {p : ℕ} (i j : m) (k : Fin p × Bool × Bool) :
    Continuous fun O : Matrix m (Fin p) ℂ ↦ gramFO O i j k := by
  unfold gramFO; split_ifs <;> fun_prop

lemma continuous_gramFA {m : Type} {p : ℕ} (i j : m) (k : Fin p × Bool × Bool) :
    Continuous fun A : Matrix m (Fin p) ℂ ↦ gramFA A i j k := by
  unfold gramFA; split_ifs <;> fun_prop

lemma continuous_JFO {r p : ℕ} (θ : JIdx r p) :
    Continuous fun O : Matrix (Fin r) (Fin p) ℂ ↦ JFO O θ := by
  unfold JFO
  exact continuous_finsetProd _ fun b _ ↦ continuous_finsetProd _ fun i _ ↦
    continuous_gramFO _ _ _

lemma continuous_JFA {r p : ℕ} (θ : JIdx r p) :
    Continuous fun A : Matrix (Fin r) (Fin p) ℂ ↦ JFA A θ := by
  unfold JFA
  exact continuous_finsetProd _ fun b _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun i _ ↦ continuous_gramFA _ _ _)

/-- **`J(AK(tz))` in finite rank, normalised by `Λ⁻¹`**. -/
theorem shearJ_AK_fixerL (b : SliceBase D γ) {t : D.shape.G₁} (ht : t ∈ besselFixer)
    (z : D.shape.G₁) (x : Coord (n D)) :
    ((shearJ (AK b (t * z)) : ℝ) : ℂ) =
      ∑ θ : JIdx (n D) (sliceCols D.shape),
        JFA ((lam x)⁻¹ * AK b z) θ * JFO ((lam x)⁻¹ * offK b (nodeFix b t)) θ := by
  obtain ⟨hf, -⟩ := k₀_mul_fixer b ht z
  have hH := (fixerCols_spec hf).1
  have hU : diagK (D := D) (fcH (nodeFix b t))ᴴ * (diagK (fcH (nodeFix b t))ᴴ)ᴴ = 1 :=
    diagK_mul_conjTranspose (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hH)
  rw [← shearJ_lam_inv_mul x (AK b (t * z)), ← shearJ_mul_unitary _ hU, Matrix.mul_assoc,
    AK_fixer b ht z, Matrix.mul_add, shearJ_add_finiteRank]

lemma tubeMeasure_ae_mem (p : PieceIdx c) : ∀ᵐ θ ∂(tubeMeasure c p), θ.1 ∈ c.pc p := by
  rw [tubeMeasure]
  exact Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst)
    (ae_restrict_mem (c.measurableSet_piece p.1 p.2))

/-- The `θ`-integrand (before the kernel identity), `Λ⁻¹`-normalised. -/
def tubeG (d : SmoothInputP c) (p : PieceIdx c) (σ : CellIdx D → ℤ) (t z : D.shape.G₁)
    (θ : Coord (n D) × TubeIdx D) : ℂ :=
  JFA ((lam θ.1)⁻¹ * AK b z) θ.2.2 * JFO ((lam θ.1)⁻¹ * offK b (nodeFix b t)) θ.2.2 *
    (nodeW D θ.2.1 : ℂ) * ((∫ r, nodeIntP d p θ.2.1 σ (t * z) θ.1 r : ℝ) : ℂ)

lemma abs_integral_nodeIntP_le (d : SmoothInputP c) (p j σ z x) :
    |∫ r, nodeIntP d p j σ z x r| ≤ (volume (closedBall (0 : AhatE D) (bR D))).toReal := by
  rw [abs_of_nonneg (integral_nonneg fun r ↦ nodeIntP_nonneg d p j σ z x r)]
  calc ∫ r, nodeIntP d p j σ z x r
      ≤ ∫ r, (closedBall (0 : AhatE D) (bR D)).indicator (1 : AhatE D → ℝ) r :=
        integral_mono (integrable_nodeIntP d p j σ z x)
          ((integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).integrable_indicator
            measurableSet_closedBall)
          (nodeIntP_le d p j σ z x)
    _ = (volume (closedBall (0 : AhatE D) (bR D))).toReal := by
        rw [integral_indicator_one measurableSet_closedBall]; rfl

lemma measurable_integral_nodeIntP (d : SmoothInputP c) (p j σ) (z : D.shape.G₁) :
    Measurable fun x : Coord (n D) ↦ ∫ r, nodeIntP d p j σ z x r := by
  have h : Measurable fun w : D.shape.G₁ × Coord (n D) ↦ ∫ r, nodeIntP d p j σ w.1 w.2 r :=
    ((measurable_nodeIntP d p j σ).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (AhatE D)))).measurable
  exact h.comp (f := fun x : Coord (n D) ↦ (z, x)) (measurable_const.prodMk measurable_id)

instance : Countable (TubeIdx D) := inferInstanceAs (Countable (Fin _ × JIdx _ _))

/-- The `J`-term bound on a piece (at fixed `t`, `z`). -/
def JBound (c : CellInputP (sliceShearK b hρ hρρ)) (p : PieceIdx c) (t z : D.shape.G₁) : Prop :=
  ∀ θ : JIdx (n D) (sliceCols D.shape), ∃ K : ℝ, ∀ x ∈ c.pc p,
    ‖JFA ((lam x)⁻¹ * AK b z) θ * JFO ((lam x)⁻¹ * offK b (nodeFix b t)) θ‖ ≤ K

set_option maxHeartbeats 1000000 in
lemma integrable_tubeG (d : SmoothInputP c) (p : PieceIdx c) (σ : CellIdx D → ℤ)
    (t z : D.shape.G₁) (hJ : JBound c p t z) : Integrable (tubeG d p σ t z) (tubeMeasure c p) := by
  have hm : Measurable (tubeG d p σ t z) := by
    refine measurable_from_prod_countable_left (β := TubeIdx D) fun i ↦ ?_
    have h := Complex.measurable_ofReal.comp (measurable_integral_nodeIntP (c := c) d p i.1 σ (t * z))
    have hA : Measurable fun x : Coord (n D) ↦ JFA ((lam x)⁻¹ * AK b z) i.2 :=
      ((continuous_JFA i.2).comp (continuous_lam_inv_mul (D := D) _)).measurable
    have hO : Measurable fun x : Coord (n D) ↦ JFO ((lam x)⁻¹ * offK b (nodeFix b t)) i.2 :=
      ((continuous_JFO i.2).comp (continuous_lam_inv_mul (D := D) _)).measurable
    exact ((hA.mul hO).mul_const (nodeW D i.1 : ℂ)).mul h
  choose K hK using hJ
  set vb : ℝ := (volume (closedBall (0 : AhatE D) (bR D))).toReal
  set M : ℝ := ∑ i : TubeIdx D, |K i.2| * ‖(nodeW D i.1 : ℂ)‖ * vb
  refine Integrable.of_bound hm.aestronglyMeasurable M ((tubeMeasure_ae_mem p).mono fun θ hθ ↦ ?_)
  have h1 : ‖tubeG d p σ t z θ‖ ≤ |K θ.2.2| * ‖(nodeW D θ.2.1 : ℂ)‖ * vb := by
    have hI : ‖(((∫ r, nodeIntP d p θ.2.1 σ (t * z) θ.1 r : ℝ)) : ℂ)‖ ≤ vb := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_integral_nodeIntP_le d p _ σ _ _
    rw [tubeG, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ((hK θ.2.2 θ.1 hθ).trans (le_abs_self _))
      (norm_nonneg _)) hI (norm_nonneg _) (by positivity)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun i : TubeIdx D ↦ |K i.2| * ‖(nodeW D i.1 : ℂ)‖ * vb)
    (fun i _ ↦ by positivity) (Finset.mem_univ θ.2)

/-- **Fubini over `θ = (Λ, j, θ_J)`**. -/
theorem cellχsP_eq_integral (d : SmoothInputP c) (i : CellClassIdxP c) {t : D.shape.G₁}
    (ht : t ∈ besselFixer) (z : D.shape.G₁) (hJ : JBound c i.1 t z) :
    cellχsP d i (t * z) = ∫ θ, tubeG d i.1 i.2 t z θ ∂(tubeMeasure c i.1) := by
  rw [tubeMeasure, integral_prod _ (integrable_tubeG d i.1 i.2 t z hJ), cellχsP, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [smoothIntP]
  push_cast
  rw [show ((shearJ ((sliceShearK b hρ hρρ).A (t * z)) : ℝ) : ℂ) = _ from shearJ_AK_fixerL b ht z x]
  rw [show (∑ x_1 : TubeIdx D, tubeG d i.1 i.2 t z (x, x_1)) =
      ∑ j : Fin (mC D + 1), ∑ θ : JIdx (n D) (sliceCols D.shape), tubeG d i.1 i.2 t z (x, (j, θ))
    from Fintype.sum_prod_type _, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tubeG]
  ring

end New.Strip34.Cover
