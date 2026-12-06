module

public import Strip.New.Strip.Cover.CellPinv
public import Strip.New.Strip.Cover.SmoothFrob

set_option autoImplicit false

/-! # The η-fine Löwner pieces of a chart box

`𝒫(Λ) = Ξ·P_Λ⁻¹` takes values in `𝒦_K = {𝒫 ≥ 1, det 𝒫 ≤ e^K}` on every box
(`K = log(Ξ^{ϱ+1}T)`), so the factor-2 net `exists_loewnerNet ϱ K` covers it. A box is cut by
the **first** covering net element `i`, then by a grid of mesh `δ = η/(4ϱ)` on the real
coordinates of `M_i(Λ) = S_i𝒫(Λ)S_iᴴ` (`S_i = (N_i^{1/2})⁻¹`, `½ ≤ M_i ≤ 2`).

* `pieceSet`, `measurableSet_pieceSet`, `pieceSet_disjoint`, **`iUnion_pieceSet`**;
* **`Pk_le_fine`**: two points `Λ, Λ′` of one piece satisfy `P_{Λ′} ≤ (1 + η)P_Λ`
  (`le_of_conj_close` in `𝒫`-space, then `Pk_le_of_Pinv_le`); here `η = 1/(ϱκ)`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

variable (D) in
/-- The fineness `η = 1/(ϱκ)`. -/
def etaP : ℝ := 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ)

variable (D) in
/-- The grid mesh `δ = η/(4ϱ)`. -/
def deltaP : ℝ := etaP D / (4 * D.shape.ϱ)

/-- `K = log(Ξ^{ϱ+1}T)`. -/
def Kln (b : SliceBase D γ) : ℝ := Real.log (Xi D ^ (D.shape.ϱ + 1) * T D γ)

lemma Kln_nonneg (b : SliceBase D γ) : 0 ≤ Kln b :=
  Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_Xi) b.one_le_T)

lemma exp_Kln (b : SliceBase D γ) : Real.exp (Kln b) = Xi D ^ (D.shape.ϱ + 1) * T D γ :=
  Real.exp_log (by have := one_le_pow₀ (one_le_Xi (D := D)) (n := D.shape.ϱ + 1)
                   have := b.one_le_T; positivity)

/-- The factor-2 net. -/
def netP (b : SliceBase D γ) : Finset (Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :=
  (exists_loewnerNet D.shape.ϱ (Kln_nonneg b)).choose

lemma netP_spec (b : SliceBase D γ) :
    LoewnerNet D.shape.ϱ (Kln b) (netP b) ∧
      ((netP b).card : ℝ) ≤ D.shape.ϱ.factorial * ((⌊Kln b / loewnerEta⌋₊ : ℝ) + 2) ^ D.shape.ϱ *
        (128 * D.shape.ϱ / 7 : ℝ) ^ (D.shape.ϱ * (D.shape.ϱ - 1)) *
        Real.exp ((D.shape.ϱ - 1 : ℕ) * Kln b) :=
  (exists_loewnerNet D.shape.ϱ (Kln_nonneg b)).choose_spec

/-- The `i`-th net element. -/
def nmP (b : SliceBase D γ) (i : Fin (netP b).card) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  ((netP b).equivFin.symm i).1

lemma one_le_nmP (b : SliceBase D γ) (i : Fin (netP b).card) : 1 ≤ nmP b i :=
  (netP_spec b).1.one_le _ ((netP b).equivFin.symm i).2

/-- The cover set of net element `i`: `½N_i ≤ 𝒫 ≤ 2N_i`. -/
def covP (b : SliceBase D γ) (i : Fin (netP b).card) : Set (Coord (n D)) :=
  {x | (2⁻¹ : ℂ) • nmP b i ≤ Pinv b x ∧ Pinv b x ≤ (2 : ℂ) • nmP b i}

/-- `Λ` is cut by the **first** covering net element. -/
def firstP (b : SliceBase D γ) (i : Fin (netP b).card) : Set (Coord (n D)) :=
  covP b i ∩ ⋂ j ∈ Finset.univ.filter (· < i), (covP b j)ᶜ

/-- `S_i = (N_i^{1/2})⁻¹`. -/
def SmP (b : SliceBase D γ) (i : Fin (netP b).card) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  (CFC.sqrt (nmP b i))⁻¹

/-- `M_i(Λ) = S_i𝒫(Λ)S_iᴴ`. -/
def MmP (b : SliceBase D γ) (i : Fin (netP b).card) (x : Coord (n D)) :
    Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  SmP b i * Pinv b x * (SmP b i)ᴴ

/-- The grid cell of `Λ` inside net element `i`. -/
def cellP (b : SliceBase D γ) (i : Fin (netP b).card) (x : Coord (n D)) :
    Fin D.shape.ϱ × Fin D.shape.ϱ × Bool → ℤ :=
  cubeIdx (deltaP D) (normCoords (MmP b i x))

/-- The piece `(i, g)` of box `k`. -/
def pieceSet (b : SliceBase D γ) (k : ClassIdx b)
    (p : Fin (netP b).card × (Fin D.shape.ϱ × Fin D.shape.ϱ × Bool → ℤ)) : Set (Coord (n D)) :=
  chartBox (ϱ := n D) b.Z 1 k.1 ∩ firstP b p.1 ∩ {x | cellP b p.1 x = p.2}

/-! ### Measurability -/

lemma isClosed_le_set {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    IsClosed {M : Matrix (Fin m) (Fin m) ℂ | A ≤ M} := by
  have : {M : Matrix (Fin m) (Fin m) ℂ | A ≤ M} = (fun M ↦ M - A) ⁻¹' {M | M.PosSemidef} := by
    ext M; simp [Matrix.le_iff]
  rw [this]; exact isClosed_setOfPred_posSemidef.preimage (continuous_id.sub continuous_const)

lemma isClosed_ge_set {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    IsClosed {M : Matrix (Fin m) (Fin m) ℂ | M ≤ A} := by
  have : {M : Matrix (Fin m) (Fin m) ℂ | M ≤ A} = (fun M ↦ A - M) ⁻¹' {M | M.PosSemidef} := by
    ext M; simp [Matrix.le_iff]
  rw [this]; exact isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_id)

lemma measurableSet_covP (b : SliceBase D γ) (i : Fin (netP b).card) :
    MeasurableSet (covP b i) := by
  have hc := continuous_Pinv b
  exact ((isClosed_le_set _).preimage hc).measurableSet.inter
    ((isClosed_ge_set _).preimage hc).measurableSet

lemma measurableSet_firstP (b : SliceBase D γ) (i : Fin (netP b).card) :
    MeasurableSet (firstP b i) :=
  (measurableSet_covP b i).inter (Finset.measurableSet_biInter _ fun j _ ↦
    (measurableSet_covP b j).compl)

lemma continuous_normCoords {m : ℕ} : Continuous (normCoords (m := m)) := by
  refine continuous_pi fun p ↦ ?_
  by_cases h : p.2.2
  · simp only [normCoords, h, ite_true]
    exact Complex.continuous_re.comp ((continuous_apply p.2.1).comp (continuous_apply p.1))
  · simp only [normCoords, h, ite_false, Bool.false_eq_true]
    exact Complex.continuous_im.comp ((continuous_apply p.2.1).comp (continuous_apply p.1))

lemma measurable_cellP (b : SliceBase D γ) (i : Fin (netP b).card) : Measurable (cellP b i) :=
  (measurable_cubeIdx _).comp (continuous_normCoords.comp
    ((continuous_const.matrix_mul (continuous_Pinv b)).matrix_mul continuous_const)).measurable

lemma measurableSet_pieceSet (b : SliceBase D γ) (k : ClassIdx b) (p) :
    MeasurableSet (pieceSet b k p) :=
  ((measurableSet_chartBox (ϱ := n D) b.Z 1 k.1).inter (measurableSet_firstP b p.1)).inter
    (measurable_cellP b p.1 (measurableSet_singleton p.2))

/-! ### Disjointness and cover -/

lemma firstP_disjoint (b : SliceBase D γ) {i j : Fin (netP b).card} (hij : i ≠ j) :
    Disjoint (firstP b i) (firstP b j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (Set.mem_iInter₂.1 hj.2 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) hi.1
  · exact (Set.mem_iInter₂.1 hi.2 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) hj.1

lemma pieceSet_disjoint (b : SliceBase D γ) (k : ClassIdx b) {p q} (hpq : p ≠ q) :
    Disjoint (pieceSet b k p) (pieceSet b k q) := by
  rw [Set.disjoint_left]
  intro x hp hq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
    have e1 : cellP b p.1 x = p.2 := hp.2
    have e2 : cellP b q.1 x = q.2 := hq.2
    rw [h1] at e1; exact h2 (e1.symm.trans e2)
  · exact Set.disjoint_left.1 (firstP_disjoint b h1) hp.1.2 hq.1.2

/-- The net covers `𝒫(Λ)` on every box. -/
lemma exists_covP (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) : ∃ i, x ∈ covP b i := by
  obtain ⟨P', hP', h1, h2⟩ := (netP_spec b).1.cover (Pinv b x) (one_le_Pinv b k hx)
    ((det_Pinv_le b k hx).trans (exp_Kln b).ge)
  refine ⟨(netP b).equivFin ⟨P', hP'⟩, ?_, ?_⟩ <;> simp [nmP, h1, h2]

lemma exists_firstP (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) : ∃ i, x ∈ firstP b i := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_covP b k hx
  set F := Finset.univ.filter fun i ↦ x ∈ covP b i
  have hF : F.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨F.min' hF, (Finset.mem_filter.1 (F.min'_mem hF)).2, Set.mem_iInter₂.2 fun j hj ↦ ?_⟩
  intro hjx
  have hjF : j ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hjx⟩
  exact absurd (F.min'_le j hjF) (not_le.2 (Finset.mem_filter.1 hj).2)

/-! ### The normalised matrix lies in `[½, 2]` -/

lemma SmP_conj_nmP (b : SliceBase D γ) (i : Fin (netP b).card) :
    SmP b i * nmP b i * (SmP b i)ᴴ = 1 := by
  have hN := one_le_nmP b i
  have hN0 : 0 ≤ nmP b i := le_trans (by rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one) hN
  set R := CFC.sqrt (nmP b i)
  have hRR : R * R = nmP b i := CFC.sqrt_mul_sqrt_self _ hN0
  have hRh : Rᴴ = R := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hNd : IsUnit (nmP b i).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_of_one_le hN).isUnit
  have hRd : IsUnit R.det := by
    rw [← hRR, det_mul] at hNd; exact isUnit_of_mul_isUnit_left hNd
  show R⁻¹ * nmP b i * (R⁻¹)ᴴ = 1
  rw [conjTranspose_nonsing_inv, hRh, ← hRR, ← Matrix.mul_assoc, nonsing_inv_mul R hRd,
    Matrix.one_mul, mul_nonsing_inv R hRd]

lemma MmP_le_two (b : SliceBase D γ) (i : Fin (netP b).card) {x : Coord (n D)}
    (hx : x ∈ covP b i) : MmP b i x ≤ (2 : ℂ) • (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) := by
  have := conj_le_conj hx.2 (SmP b i)
  rwa [Matrix.mul_smul, Matrix.smul_mul, SmP_conj_nmP] at this

lemma half_le_MmP (b : SliceBase D γ) (i : Fin (netP b).card) {x : Coord (n D)}
    (hx : x ∈ covP b i) : (2⁻¹ : ℂ) • (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) ≤ MmP b i x := by
  have := conj_le_conj hx.1 (SmP b i)
  rwa [Matrix.mul_smul, Matrix.smul_mul, SmP_conj_nmP] at this

/-- `|M_i(Λ)|_F ≤ 2ϱ` on the cover set. -/
lemma eNorm'_normCoords_MmP_le (b : SliceBase D γ) (i : Fin (netP b).card) {x : Coord (n D)}
    (hx : x ∈ covP b i) : eNorm' (normCoords (MmP b i x)) ≤ 2 * D.shape.ϱ := by
  set M := MmP b i x
  have hM0 : 0 ≤ M := le_trans (by
    rw [Matrix.le_iff, sub_zero]
    exact PosSemidef.one.smul (by rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]; exact Complex.zero_le_real.2 (by norm_num))) (half_le_MmP b i hx)
  set B := CFC.sqrt M
  have hBB : B * B = M := CFC.sqrt_mul_sqrt_self _ hM0
  have hBh : Bᴴ = B := (CFC.sqrt_nonneg _).isSelfAdjoint
  -- `|M|_F² ≤ (∑|B_ij|²)² = (Re tr M)²`
  have h1 : frobS M ≤ frobSq B ^ 2 := by
    have := frobS_gram_le B; rwa [hBh, hBB] at this
  have h2 : frobSq B = (M.trace).re := by
    rw [frobSq_eq_trace, hBh, hBB]
  -- `Re tr M ≤ 2ϱ`
  have h3 : (M.trace).re ≤ 2 * D.shape.ϱ := by
    have hle := MmP_le_two b i hx
    have hd : ∀ j, (M j j).re ≤ 2 := by
      intro j
      have h := (Matrix.le_iff.1 hle).diag_nonneg (i := j)
      rw [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h
      have := (Complex.le_def.1 h).1
      simp at this; linarith
    rw [Matrix.trace, Complex.re_sum]
    calc ∑ j, (M j j).re ≤ ∑ _j : Fin D.shape.ϱ, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hd j
      _ = 2 * D.shape.ϱ := by simp; ring
  have hB0 : 0 ≤ frobSq B := frobSq_nonneg _
  have hsq : eNorm' (normCoords M) ^ 2 ≤ (2 * D.shape.ϱ) ^ 2 := by
    rw [eNorm'_normCoords_sq]
    refine h1.trans (pow_le_pow_left₀ hB0 ?_ 2)
    rw [h2]; exact h3
  exact (pow_le_pow_iff_left₀ (eNorm'_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The index range of the grid. -/
def gridRange (D : Data P) : Finset (Fin D.shape.ϱ × Fin D.shape.ϱ × Bool → ℤ) :=
  cubeRange (deltaP D) (2 * D.shape.ϱ)

lemma deltaP_pos (hϱ : 1 ≤ D.shape.ϱ) (hκ : 0 < Fintype.card D.shape.κ) : 0 < deltaP D := by
  unfold deltaP etaP
  have : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
  have : (0 : ℝ) < Fintype.card D.shape.κ := by exact_mod_cast hκ
  positivity

lemma cellP_mem (b : SliceBase D γ) (hϱ : 1 ≤ D.shape.ϱ) (hκ : 0 < Fintype.card D.shape.κ)
    (i : Fin (netP b).card) {x : Coord (n D)} (hx : x ∈ covP b i) : cellP b i x ∈ gridRange D :=
  cubeIdx_mem_cubeRange (deltaP_pos hϱ hκ) (eNorm'_normCoords_MmP_le b i hx)

lemma iUnion_pieceSet (b : SliceBase D γ) (hϱ : 1 ≤ D.shape.ϱ) (hκ : 0 < Fintype.card D.shape.κ)
    (k : ClassIdx b) {x : Coord (n D)} (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) :
    ∃ p, p.2 ∈ gridRange D ∧ x ∈ pieceSet b k p := by
  obtain ⟨i, hi⟩ := exists_firstP b k hx
  exact ⟨(i, cellP b i x), cellP_mem b hϱ hκ i hi.1, ⟨hx, hi⟩, rfl⟩

/-! ### The fineness -/

/-- **Two points of one piece**: `P_{Λ′} ≤ (1 + η)·P_Λ`. -/
theorem Pk_le_fine (b : SliceBase D γ) (hϱ : 1 ≤ D.shape.ϱ) (hκ : 0 < Fintype.card D.shape.κ)
    (k : ClassIdx b) (p) {x x' : Coord (n D)} (hx : x ∈ pieceSet b k p)
    (hx' : x' ∈ pieceSet b k p) :
    Pk b x' ≤ ((1 + etaP D : ℝ) : ℂ) • Pk b x := by
  have hδ := deltaP_pos hϱ hκ
  have hη : 0 < etaP D := by
    unfold etaP
    have : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
    have : (0 : ℝ) < Fintype.card D.shape.κ := by exact_mod_cast hκ
    positivity
  have hcell : cellP b p.1 x = cellP b p.1 x' := hx.2.trans hx'.2.symm
  have hF := frobS_sub_le_of_cubeIdx_eq hδ hcell
  have hϱr : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
  have hclose : frobS (MmP b p.1 x - MmP b p.1 x') ≤ (etaP D / 2) ^ 2 := by
    refine hF.trans ?_
    have e : 2 * (D.shape.ϱ : ℝ) ^ 2 * deltaP D ^ 2 = etaP D ^ 2 / 8 := by
      unfold deltaP; field_simp; ring
    rw [e]; nlinarith [sq_nonneg (etaP D)]
  have hlow : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • nmP b p.1 ≤ Pinv b x' := by
    have := hx'.1.2.1.1; simpa using this
  have hH : ∀ y, (Pinv b y).IsHermitian := by
    intro y
    have h0 := (Pk_posDef b y).inv.isHermitian
    unfold IsHermitian at h0 ⊢
    rw [Pinv, conjTranspose_smul, h0]; simp [Complex.conj_ofReal]
  have h := le_of_conj_close (one_le_nmP b p.1) (hH x) (hH x') hlow (by positivity) hclose
  rw [show 1 + 2 * (etaP D / 2) = 1 + etaP D by ring] at h
  exact Pk_le_of_Pinv_le b (by positivity) h

end New.Strip34.Cover
