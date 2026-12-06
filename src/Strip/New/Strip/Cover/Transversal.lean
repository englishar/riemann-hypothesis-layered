module

public import Strip.New.Strip.Cover.LiftCell2

set_option autoImplicit false

/-! # The cover: the Cholesky transversal volume

The source unfolding (`lintegral_indicator_mul_enorm_sq_le`) bounds the transversal (frame-matrix)
directions by the polydisc of radius `R²` in every entry: `(2R²)^{2n²}`. The dual-frame argument replaces this by the
Cholesky volume. Here:

* **Unfolding with a frame set** `lintegral_besselU_le_of_frameMatrix_mem`,
  `lintegral_mul_le_of_frameMatrix_mem`, `lintegral_indicator_mul_enorm_sq_le_of_frame`:
  any set `S` containing the frame matrices `frameMatrix s` of the `s ∈ 𝖴` with `y, s y ∈ A`, with
  `volume (unitriangularMatrix ⁻¹' S) ≤ V`, gives `∫_A ‖W‖² ≤ K · V · |I|` (no norm bound on `A`).
* **Step 4 (shear invariance)** `volume_unitriangular_preimage_shear`: for `N` upper unitriangular,
  `x ↦ (N · U(x))_{a<c}` is an affine map of determinant one, so the set of `x` with
  `‖(N·U(x))_{ac}‖ ≤ r_a` has volume `∏_{a<c} π r_a²`.
* **Steps 2–3 (entry bounds from the Cholesky form)** `cholFrameSet`: if
  `Σ_a d_a ‖(N M)_{ac}‖² ≤ C` for every column `c` (the quadratic form `m ↦ mᴴ(1+Q_*)⁻¹m` written
  as `Σ_a d_a |(Nm)_a|²`, `(1+Q_*)⁻¹ = Nᴴ diag(d) N`), then `‖(NM)_{ac}‖ ≤ (C/d_a)^{1/2}`.
* **The volume** `volume_cholFrameSet_le`: `≤ (πC)^{#(a<c)} · ∏_a d_a^{-ϱ}` for `0 < d_a ≤ 1`,
  i.e. `(πnρ²)^{ϱn/2} det(1+Q_*)^ϱ` at `C = nρ²`, `∏ d_a⁻¹ = det(1+Q_*)`.
* **The (MB) plug** `tubeMass_le_of_fibre_chol`: `tubeMass_le_of_fibre` with
  `(2R²)^{2n²}` replaced by `(πC)^{n(n-1)/2} ∏ d_a^{-ϱ}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix Fintype Norms.L2Operator Subgroup
open scoped ComplexOrder

namespace New.Strip34.Cover

open New.BesselSystem New.RealPlace

/-! ### Unfolding along `𝖴` with a frame set -/

section Unfold

variable {𝔰 : Shape}

/-- `lintegral_besselU_le_of_frameMatrix_le` with the polydisc replaced by any frame set `S`. -/
lemma lintegral_besselU_le_of_frameMatrix_mem {φ : 𝔰.G₁ → ℝ≥0∞} {K V : ℝ≥0∞}
    (S : Set (Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ)) (hφ : Measurable φ)
    (hK : ∀ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0, φ (u * y) ∂𝔰.besselHaar₀ ≤ K)
    (hS : ∀ y : 𝔰.G₁, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → frameMatrix s ∈ S)
    (hV : volume (unitriangularMatrix ⁻¹' S : Set (UpperEntries 𝔰.n)) ≤ V) (y : 𝔰.G₁) :
    ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) ∂𝔰.besselHaar ≤ K * V := by
  let box : Set (UpperEntries 𝔰.n) := unitriangularMatrix ⁻¹' S
  by_cases! hφy : ∀ u : (𝔰.middleGram (1 : ℂ)).besselU, φ (u * y) = 0
  · rw [lintegral_congr hφy, lintegral_zero]
    exact bot_le
  obtain ⟨u₀, hu₀⟩ := hφy
  have h_zero (x : UpperEntries 𝔰.n) (hx : x ∉ box) (u : (𝔰.middleGram (1 : ℂ)).besselU0) :
      φ (u * (liftUnitriangular x * (u₀ * y))) = 0 := by
    refine by_contra fun hu ↦ hx ?_
    obtain ⟨hu_mem, hu_frame⟩ := mem_besselU0_iff.1 u.prop
    have h_mem : frameMatrix (u * liftUnitriangular x : 𝔰.G₁) ∈ S :=
      hS _ hu₀ _ (mul_mem hu_mem (liftUnitriangular_mem_besselU x)) (by rwa [mul_assoc])
    have h_frame : frameMatrix (u * liftUnitriangular x : 𝔰.G₁) = unitriangularMatrix x := by
      simp [frameMatrix_mul, liftUnitriangular_mem_besselU, hu_frame]
    rw [h_frame] at h_mem
    exact h_mem
  calc
    _ = ∫⁻ x, ∫⁻ u, φ (u.val * (liftUnitriangular x * (u₀.val * y))) ∂𝔰.besselHaar₀ := by
      let coords (p : UpperEntries 𝔰.n × (𝔰.middleGram (1 : ℂ)).besselU0) :
          (𝔰.middleGram (1 : ℂ)).besselU :=
        ⟨p.2.val * liftUnitriangular p.1,
          mul_mem p.2.property.1 (liftUnitriangular_mem_besselU p.1)⟩
      have h_map : Continuous coords :=
        ((continuous_subtypeVal.comp continuous_snd).mul
          (continuous_liftUnitriangular.comp continuous_fst)).subtype_mk _
      have h_fn : Measurable fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦
          φ ((u * u₀ : (𝔰.middleGram (1 : ℂ)).besselU).val * y) :=
        hφ.comp ((continuous_subtypeVal.mul continuous_const).mul continuous_const).measurable
      have h_comp : AEMeasurable (fun p ↦ φ ((coords p * u₀).val * y))
          (volume.prod 𝔰.besselHaar₀) :=
        (h_fn.comp h_map.measurable).aemeasurable
      rw [← lintegral_mul_right_eq_self _ u₀, Shape.besselHaar,
        lintegral_map h_fn h_map.measurable, lintegral_prod _ h_comp]
      simp only [coords, Subgroup.coe_mul, mul_assoc]
    _ ≤ ∫⁻ x, (toMeasurable volume box).indicator (fun _ ↦ K) x := by
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ box
      · rw [Set.indicator_of_mem (subset_toMeasurable _ _ hx)]
        exact hK _
      · rw [lintegral_congr (h_zero x hx), lintegral_zero]
        exact bot_le
    _ = K * volume box := by
      rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable]
    _ ≤ K * V := mul_le_mul' le_rfl hV

/-- `lintegral_mul_le_of_frameMatrix_le` with a frame set. -/
lemma lintegral_mul_le_of_frameMatrix_mem {w φ : 𝔰.G₁ → ℝ≥0∞} {K V : ℝ≥0∞}
    (S : Set (Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ))
    (hw : Measurable w) (hφ : Measurable φ) (hw_inv : besselS.FixesLeft w)
    (hK : ∀ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU0, φ (u * y) ∂𝔰.besselHaar₀ ≤ K)
    (hS : ∀ y : 𝔰.G₁, φ y ≠ 0 → ∀ s ∈ besselU, φ (s * y) ≠ 0 → frameMatrix s ∈ S)
    (hV : volume (unitriangularMatrix ⁻¹' S : Set (UpperEntries 𝔰.n)) ≤ V) :
    ∫⁻ y : 𝔰.G₁, φ y * w y ≤ K * V * ∫⁻ y : 𝔰.G₁, w y ∂besselQuotMeasure := by
  have : MeasurableSMul₂ (𝔰.middleGram (1 : ℂ)).besselU 𝔰.G₁ :=
    ⟨((continuous_subtypeVal.comp continuous_fst).mul continuous_snd).measurable⟩
  have : SMulInvariantMeasure (𝔰.middleGram (1 : ℂ)).besselU 𝔰.G₁ volume :=
    ⟨fun c s _ ↦ measure_preimage_mul volume c.val s⟩
  calc _ = ∫⁻ y, ∫⁻ u, φ (u • y) * w (u • y) ∂𝔰.besselHaar ∂besselQuotMeasure :=
      (lintegral_orbitMeasure_lintegral (hφ.mul hw)).symm
    _ = ∫⁻ y, (∫⁻ u, φ (u.val * y) ∂𝔰.besselHaar) * w y ∂besselQuotMeasure := by
      refine lintegral_congr fun y ↦ ?_
      have h_meas : Measurable fun u : (𝔰.middleGram (1 : ℂ)).besselU ↦ φ (u.val * y) :=
        hφ.comp (continuous_subtypeVal.mul continuous_const).measurable
      rw [← lintegral_mul_const _ h_meas]
      refine lintegral_congr fun u ↦ ?_
      rw [Subgroup.smul_def, smul_eq_mul,
        hw_inv u.val (mem_besselS.2 ⟨u.val, u.prop, 1, one_mem _, (mul_one _).symm⟩)]
    _ ≤ _ := by
      grw [lintegral_besselU_le_of_frameMatrix_mem S hφ hK hS hV, lintegral_const_mul _ hw]

/-- **`∫_A ‖W‖² ≤ K · V · |I|`** for any frame set `S` of volume `≤ V` containing the frame matrices
of the `s ∈ 𝖴` moving a point of `A` into `A` (`lintegral_indicator_mul_enorm_sq_le` without the
polydisc). -/
theorem lintegral_indicator_mul_enorm_sq_le_of_frame {b : ℝ} {f : ℕ}
    (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁} {K V : ℝ≥0∞} (hA : MeasurableSet A)
    (S : Set (Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ))
    (h_fibre : ∀ y : 𝔰.G₁, ∫⁻ u : besselU0 (T := 𝔰.middleGram (1 : ℂ)),
      A.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤ K)
    (hS : ∀ y ∈ A, ∀ s ∈ besselU, s * y ∈ A → frameMatrix s ∈ S)
    (hV : volume (unitriangularMatrix ⁻¹' S : Set (UpperEntries 𝔰.n)) ≤ V) :
    ∫⁻ y : 𝔰.G₁, A.indicator 1 y * ‖X.besselFn .full y‖ₑ ^ 2 ≤ K * V * card X.Index := by
  have hW : IsBesselFunction X.rep (X.besselFn .full) := X.isCutPair.isBesselFunction .full
  have h_frame (y : 𝔰.G₁) (hy : A.indicator (1 : 𝔰.G₁ → ℝ≥0∞) y ≠ 0) (s : 𝔰.G₁)
      (hs : s ∈ besselU) (hsy : A.indicator (1 : 𝔰.G₁ → ℝ≥0∞) (s * y) ≠ 0) :
      frameMatrix s ∈ S :=
    hS y (Set.mem_of_indicator_ne_zero hy) s hs (Set.mem_of_indicator_ne_zero hsy)
  have h_invariant : besselS.FixesLeft fun y : 𝔰.G₁ ↦ ‖X.besselFn .full y‖ₑ ^ 2 :=
    fun s hs y ↦ by dsimp only; rw [hW.enorm_besselS_mul hs]
  have h_le := lintegral_mul_le_of_frameMatrix_mem S (hW.stronglyMeasurable.eNorm.pow_const 2)
    (measurable_one.indicator hA) h_invariant h_fibre h_frame hV
  rwa [X.isCutPair.lintegral_sq_full_eq] at h_le

end Unfold

/-! ### Step 4: shear invariance of the frame coordinates -/

section Shear

variable {j : ℕ}

/-- The strictly upper part of `unitriangularMatrix x`, linear in `x`. -/
def supMat (x : UpperEntries j) : Matrix (Fin j) (Fin j) ℂ :=
  of fun a b : Fin j ↦ if h : a < b then x ⟨(a, b), h⟩ else 0

lemma unitriangularMatrix_eq_one_add (x : UpperEntries j) :
    unitriangularMatrix x = 1 + supMat x := by
  ext a b
  simp only [unitriangularMatrix, supMat, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases h : a < b
  · simp [h, h.ne]
  · by_cases h' : a = b <;> simp [h, h']

/-- The linear part of the shear `x ↦ (N · U(x))_{a<c}`. -/
def shearLin (N : Matrix (Fin j) (Fin j) ℂ) : UpperEntries j →ₗ[ℝ] UpperEntries j where
  toFun x p := (N * supMat x) p.1.1 p.1.2
  map_add' x y := by
    funext p
    have : supMat (x + y) = supMat x + supMat y := by
      ext a b; by_cases h : a < b <;> simp [supMat, h]
    simp [this, Matrix.mul_add]
  map_smul' r x := by
    funext p
    have : supMat (r • x) = (r : ℂ) • supMat x := by
      ext a b; by_cases h : a < b <;> simp [supMat, h]
    simp only [this, Matrix.mul_smul, RingHom.id_apply, Pi.smul_apply, Matrix.smul_apply]
    rw [Complex.real_smul]; rfl

/-- `N` is upper unitriangular. -/
structure IsUnitriangular (N : Matrix (Fin j) (Fin j) ℂ) : Prop where
  diag : ∀ a, N a a = 1
  lower : ∀ a b, b < a → N a b = 0

lemma shearLin_sub_one_apply {N : Matrix (Fin j) (Fin j) ℂ} (hN : IsUnitriangular N)
    (x : UpperEntries j) (p : {p : Fin j × Fin j // p.1 < p.2}) :
    ((shearLin N - 1) x) p =
      ∑ b, (if p.1.1 < b then N p.1.1 b else 0) * supMat x b p.1.2 := by
  simp only [LinearMap.sub_apply, Module.End.one_apply, shearLin, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.sub_apply]
  rw [Matrix.mul_apply]
  have hx : x p = ∑ b, (if b = p.1.1 then N p.1.1 b else 0) * supMat x b p.1.2 := by
    rw [Finset.sum_eq_single p.1.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp [hN.diag, supMat, p.2]
  rw [hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases lt_trichotomy p.1.1 b with h | h | h
  · simp [h, h.ne']
  · subst h; simp
  · simp [h.not_gt, h.ne, hN.lower _ _ h]

lemma shearLin_sub_one_pow_apply {N : Matrix (Fin j) (Fin j) ℂ} (hN : IsUnitriangular N) (m : ℕ)
    (x : UpperEntries j) (p : {p : Fin j × Fin j // p.1 < p.2}) (hp : j ≤ (p.1.1 : ℕ) + m) :
    (((shearLin N - 1) ^ m) x) p = 0 := by
  induction m generalizing p with
  | zero => exact absurd hp (by omega)
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, shearLin_sub_one_apply hN]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : p.1.1 < b
    · simp only [supMat, of_apply]
      split_ifs with h
      · rw [ih ⟨(b, p.1.2), h⟩ (by have : (p.1.1 : ℕ) < b := hb; simp only; omega), mul_zero]
      · simp
    · simp [hb]

lemma isNilpotent_shearLin_sub_one {N : Matrix (Fin j) (Fin j) ℂ} (hN : IsUnitriangular N) :
    IsNilpotent (shearLin N - 1) :=
  ⟨j, LinearMap.ext fun x ↦ funext fun p ↦ shearLin_sub_one_pow_apply hN j x p (by omega)⟩

lemma det_one_add_of_isNilpotent {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Free ℝ E] [Module.Finite ℝ E] {L : Module.End ℝ E} (hL : IsNilpotent L) :
    LinearMap.det (1 + L) = 1 := by
  have h := LinearMap.eval_charpoly L (-1)
  rw [hL.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X] at h
  have e : (algebraMap ℝ (Module.End ℝ E) (-1) - L) = (-1 : ℝ) • (1 + L) := by
    rw [map_neg, map_one]; module
  rw [e, LinearMap.det_smul] at h
  have hne : ((-1 : ℝ) ^ Module.finrank ℝ E) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm))

lemma det_shearLin {N : Matrix (Fin j) (Fin j) ℂ} (hN : IsUnitriangular N) :
    LinearMap.det (shearLin N) = 1 := by
  have := det_one_add_of_isNilpotent (isNilpotent_shearLin_sub_one hN)
  rwa [add_sub_cancel] at this

/-- The shear `x ↦ (N · U(x))_{a<c}` is linear plus the constant `N_{a<c}`. -/
lemma mul_unitriangularMatrix_apply (N : Matrix (Fin j) (Fin j) ℂ) (x : UpperEntries j)
    (p : {p : Fin j × Fin j // p.1 < p.2}) :
    (N * unitriangularMatrix x) p.1.1 p.1.2 = shearLin N x p + N p.1.1 p.1.2 := by
  rw [unitriangularMatrix_eq_one_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply,
    add_comm]
  rfl

/-- **Step 4**: for `N` upper unitriangular and radii `r ≥ 0`,
`volume {x | ∀ a < c, ‖(N U(x))_{ac}‖ ≤ r_a} = ∏_{a<c} π r_a²`. -/
theorem volume_unitriangular_preimage_shear {N : Matrix (Fin j) (Fin j) ℂ}
    (hN : IsUnitriangular N) (r : Fin j → ℝ) (hr : ∀ a, 0 ≤ r a) :
    volume {x : UpperEntries j | ∀ p : {p : Fin j × Fin j // p.1 < p.2},
        ‖(N * unitriangularMatrix x) p.1.1 p.1.2‖ ≤ r p.1.1} =
      ∏ p : {p : Fin j × Fin j // p.1 < p.2}, ENNReal.ofReal (Real.pi * r p.1.1 ^ 2) := by
  set c : UpperEntries j := fun p ↦ N p.1.1 p.1.2
  set B : Set (UpperEntries j) :=
    Set.univ.pi fun p ↦ Metric.closedBall (-c p) (r p.1.1)
  have hset : {x : UpperEntries j | ∀ p : {p : Fin j × Fin j // p.1 < p.2},
      ‖(N * unitriangularMatrix x) p.1.1 p.1.2‖ ≤ r p.1.1} = shearLin N ⁻¹' B := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, Set.mem_univ_pi, Metric.mem_closedBall,
      dist_eq_norm, sub_neg_eq_add, mul_unitriangularMatrix_apply, c]
  rw [hset, Measure.addHaar_preimage_linearMap _ (by rw [det_shearLin hN]; norm_num),
    det_shearLin hN, inv_one, abs_one, ENNReal.ofReal_one, one_mul, volume_pi_pi]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Measure.addHaar_closedBall_center, New.volume_closedBall_eq_ofReal_pi_mul_sq (hr _)]

end Shear

/-! ### Steps 2–3: the Cholesky frame set and its volume -/

section Chol

variable {j : ℕ}

/-- **The Cholesky frame set**, on the frame `Fin (j+1)` with `j = ϱ`: the `M`
whose top rows satisfy `Σ_{a<ϱ} d_a ‖(N M)_{ac}‖² ≤ C` for every column `c`, i.e.
`m_cᴴ (1+Q_*)⁻¹ m_c ≤ C` with `(1+Q_*)⁻¹ = N'ᴴ diag(d) N'`, `N = diag(N', 1)`. -/
def cholFrameSet (N : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ) (d : Fin j → ℝ) (C : ℝ) :
    Set (Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ) :=
  {M | ∀ c, ∑ a : Fin j, d a * ‖(N * M) a.castSucc c‖ ^ 2 ≤ C}

/-- Step 3: `‖(N M)_{ac}‖ ≤ (C/d_a)^{1/2}` on the Cholesky frame set. -/
lemma norm_le_of_mem_cholFrameSet {N : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ} {d : Fin j → ℝ}
    {C : ℝ} (hd : ∀ a, 0 < d a) {M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ}
    (hM : M ∈ cholFrameSet N d C) (a : Fin j) (c : Fin (j + 1)) :
    ‖(N * M) a.castSucc c‖ ≤ Real.sqrt (C / d a) := by
  have h1 : d a * ‖(N * M) a.castSucc c‖ ^ 2 ≤ C :=
    (Finset.single_le_sum (f := fun a ↦ d a * ‖(N * M) a.castSucc c‖ ^ 2)
      (fun b _ ↦ mul_nonneg (hd b).le (sq_nonneg _)) (Finset.mem_univ a)).trans (hM c)
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (hd a)]; linarith

/-- The pairs `a < c` inject into `Fin n × Fin ϱ` (`c ↦ c − 1`). -/
def pairShift (p : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2}) : Fin (j + 1) × Fin j :=
  (p.1.1, ⟨p.1.2.val - 1, by have := p.1.2.isLt; have : (p.1.1 : ℕ) < p.1.2 := p.2; omega⟩)

lemma pairShift_injective : Function.Injective (pairShift (j := j)) := by
  rintro ⟨⟨a, c⟩, h⟩ ⟨⟨a', c'⟩, h'⟩ e
  simp only [pairShift, Prod.mk.injEq, Fin.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have : (a : ℕ) < c := h
  have : (a : ℕ) < c' := h'
  have : c = c' := Fin.ext (by omega)
  subst this; rfl

lemma prod_pairs_le {f : Fin (j + 1) → ℝ} (hf : ∀ a, 1 ≤ f a) :
    ∏ p : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2}, f p.1.1 ≤ ∏ a, f a ^ j := by
  classical
  have h0 : ∀ a, 0 ≤ f a := fun a ↦ zero_le_one.trans (hf a)
  calc ∏ p : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2}, f p.1.1
      = ∏ q ∈ Finset.univ.image pairShift, f q.1 := by
        rw [Finset.prod_image fun p _ q _ e ↦ pairShift_injective e]; rfl
    _ ≤ ∏ q : Fin (j + 1) × Fin j, f q.1 :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _) (fun q _ ↦ h0 _)
          (fun q _ _ ↦ hf _)
    _ = ∏ a, f a ^ j := by
        rw [Fintype.prod_prod_type]; simp

lemma ne_last_of_pair (p : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2}) :
    p.1.1 ≠ Fin.last j :=
  fun h ↦ absurd (h ▸ p.2 : Fin.last j < p.1.2) (not_lt.2 (Fin.le_last _))

/-- **The Cholesky transversal volume**: for `N` upper unitriangular,
`0 < d_a ≤ 1`, `0 ≤ C`, the frame coordinates of the Cholesky frame set have volume
`≤ (πC)^{#(a<c)} · ∏_a d_a^{-ϱ}` (`j = ϱ`, `n = ϱ + 1`, `#(a<c) = ϱn/2`). -/
theorem volume_cholFrameSet_le {N : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ}
    (hN : IsUnitriangular N) {d : Fin j → ℝ} (hd : ∀ a, 0 < d a) (hd1 : ∀ a, d a ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) :
    volume (unitriangularMatrix ⁻¹' cholFrameSet N d C : Set (UpperEntries (j + 1))) ≤
      ENNReal.ofReal ((Real.pi * C) ^ card {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2} *
        ∏ a, (d a)⁻¹ ^ j) := by
  set r : Fin (j + 1) → ℝ := Fin.lastCases 0 fun a ↦ Real.sqrt (C / d a)
  set g : Fin (j + 1) → ℝ := Fin.lastCases 1 fun a ↦ (d a)⁻¹
  have hr : ∀ a, 0 ≤ r a := fun a ↦ by
    refine Fin.lastCases ?_ (fun a ↦ ?_) a <;> simp [r, Real.sqrt_nonneg]
  have hsub : (unitriangularMatrix ⁻¹' cholFrameSet N d C : Set (UpperEntries (j + 1))) ⊆
      {x | ∀ p : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2},
        ‖(N * unitriangularMatrix x) p.1.1 p.1.2‖ ≤ r p.1.1} := by
    intro x hx p
    obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 (ne_last_of_pair p)
    have := norm_le_of_mem_cholFrameSet hd hx a p.1.2
    rw [ha] at this
    simpa [r, ← ha] using this
  refine (measure_mono hsub).trans ?_
  refine (le_of_eq (volume_unitriangular_preimage_shear hN r hr)).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun p _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∀ p : {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2},
      Real.pi * r p.1.1 ^ 2 = Real.pi * C * g p.1.1 := by
    intro p
    obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 (ne_last_of_pair p)
    rw [← ha]
    simp only [r, g, Fin.lastCases_castSucc]
    rw [Real.sq_sqrt (div_nonneg hC (hd _).le), div_eq_mul_inv, mul_assoc]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h0 : 0 ≤ (Real.pi * C) ^ card {p : Fin (j + 1) × Fin (j + 1) // p.1 < p.2} := by
    positivity
  refine mul_le_mul_of_nonneg_left ((prod_pairs_le fun a ↦ ?_).trans (le_of_eq ?_)) h0
  · refine Fin.lastCases ?_ (fun a ↦ ?_) a
    · simp [g]
    · simpa [g] using one_le_inv₀ (hd a) |>.2 (hd1 a)
  · rw [Fin.prod_univ_castSucc]; simp [g]

/-- `diag(N', 1)`. -/
def extN (N' : Matrix (Fin j) (Fin j) ℂ) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ :=
  of fun a b ↦ Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
    (fun a' ↦ Fin.lastCases 0 (fun b' ↦ N' a' b') b) a

lemma isUnitriangular_extN {N' : Matrix (Fin j) (Fin j) ℂ} (hN : IsUnitriangular N') :
    IsUnitriangular (extN N') where
  diag a := by
    refine Fin.lastCases ?_ (fun a ↦ ?_) a <;> simp [extN, hN.diag]
  lower a b hab := by
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast b => simp [extN]
    | cast a =>
      induction b using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast b => simpa [extN] using hN.lower a b (by simpa using hab)

lemma extN_mul_apply (N' : Matrix (Fin j) (Fin j) ℂ) (M : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ)
    (a : Fin j) (c : Fin (j + 1)) :
    (extN N' * M) a.castSucc c = (N' *ᵥ fun b ↦ M b.castSucc c) a := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [extN, Matrix.mulVec, dotProduct]

end Chol

/-! ### Steps 1–2: Cholesky of `(1+Q_*)⁻¹` and the column bound -/

section CholExist

variable {j : ℕ}

/-- The real quadratic form `v ↦ Re(vᴴ A v)`. -/
def qf (A : Matrix (Fin j) (Fin j) ℂ) (v : Fin j → ℂ) : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re

/-- **Step 1→2 (Loewner to the inverse form)**: `m mᴴ ≤ C·A` (as quadratic forms) gives
`mᴴ A⁻¹ m ≤ C`. -/
theorem qf_inv_le {A : Matrix (Fin j) (Fin j) ℂ} (hA : A.PosDef) {m : Fin j → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ w, ‖star w ⬝ᵥ m‖ ^ 2 ≤ C * qf A w) : qf A⁻¹ m ≤ C := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  have hH : (A⁻¹)ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, hA.1.eq]
  set z := star m ⬝ᵥ (A⁻¹ *ᵥ m)
  have h1 : star (A⁻¹ *ᵥ m) ⬝ᵥ m = z := by
    rw [star_mulVec, ← dotProduct_mulVec, hH]
  have h2 : star (A⁻¹ *ᵥ m) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ m)) = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, h1]
  have hw := h (A⁻¹ *ᵥ m)
  rw [h1, qf, h2] at hw
  show z.re ≤ C
  have hre : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    have := Complex.abs_re_le_norm z
    nlinarith [abs_nonneg z.re, sq_abs z.re]
  rcases le_or_gt z.re 0 with h0 | h0
  · linarith
  · nlinarith

lemma qf_one (w : Fin j → ℂ) : qf 1 w = ∑ b, ‖w b‖ ^ 2 := by
  simp only [qf, one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma qf_add (A B : Matrix (Fin j) (Fin j) ℂ) (w : Fin j → ℂ) : qf (A + B) w = qf A w + qf B w := by
  simp [qf, add_mulVec, dotProduct_add]

/-- **Cholesky of a positive definite form** (via Mathlib's LDL, normalised): `S = Nᴴ diag(d) N`
as quadratic forms, `N` upper unitriangular, `d > 0`, `det S = ∏ d`. -/
theorem exists_chol {S : Matrix (Fin j) (Fin j) ℂ} (hS : S.PosDef) :
    ∃ (N : Matrix (Fin j) (Fin j) ℂ) (d : Fin j → ℝ), IsUnitriangular N ∧ (∀ a, 0 < d a) ∧
      (∀ v, qf S v = ∑ a, d a * ‖(N *ᵥ v) a‖ ^ 2) ∧ S.det = ∏ a, (d a : ℂ) := by
  classical
  set Λ := LDL.lowerInv hS
  set L := LDL.lower hS
  set D := LDL.diagEntries hS
  have hLDL : L * diagonal D * Lᴴ = S := LDL.lower_conj_diag hS
  have hLlow : L.IsLowerTriangular := LDL.isLowerTriangular_lower hS
  have hΛu : IsUnit Λ.det := isUnit_det_of_invertible Λ
  have hΛL : Λ * L = 1 := mul_nonsing_inv _ hΛu
  have hLdet : L.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hΛL
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hLii : ∀ a, L a a ≠ 0 := by
    rw [det_of_isLowerTriangular L hLlow] at hLdet
    exact fun a ↦ (Finset.prod_ne_zero_iff.1 hLdet) a (Finset.mem_univ _)
  have hLlt : ∀ a b, a < b → L a b = 0 := fun a b h ↦ hLlow (by simpa using h)
  have hDpos : ∀ a, 0 < D a := by
    intro a
    have hPD : (Λ * S * Λᴴ).PosDef :=
      hS.mul_mul_conjTranspose_same ((vecMul_injective_iff_isUnit).2
        ((Matrix.isUnit_iff_isUnit_det _).2 hΛu))
    have := hPD.diag_pos (i := a)
    rwa [← LDL.diag_eq_lowerInv_conj hS, LDL.diag, diagonal_apply_eq] at this
  have hDre : ∀ a, (((D a).re : ℝ) : ℂ) = D a := fun a ↦ by
    have h := hDpos a
    rw [Complex.lt_def] at h
    exact Complex.ext (by simp) (by simp [h.2.symm])
  let N : Matrix (Fin j) (Fin j) ℂ := of fun a b ↦ star (L b a) / star (L a a)
  refine ⟨N, fun a ↦ (D a).re * ‖L a a‖ ^ 2, ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩, fun a ↦ ?_,
    fun v ↦ ?_, ?_⟩
  · simp [N, hLii a]
  · simp [N, hLlt b a hab]
  · have h := hDpos a
    rw [Complex.lt_def] at h
    have : 0 < ‖L a a‖ := norm_pos_iff.2 (hLii a)
    simp only [Complex.zero_re] at h
    exact mul_pos h.1 (by positivity)
  · -- `vᴴ S v = (Lᴴv)ᴴ D (Lᴴv)`, `(Lᴴv)_a = conj(L_aa)·(Nv)_a`
    have hu : ∀ a, (Lᴴ *ᵥ v) a = star (L a a) * (N *ᵥ v) a := fun a ↦ by
      simp only [mulVec, dotProduct, conjTranspose_apply, N, of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have : star (L a a) ≠ 0 := star_ne_zero.2 (hLii a)
      field_simp
    have hq : star v ⬝ᵥ (S *ᵥ v) = star (Lᴴ *ᵥ v) ⬝ᵥ (diagonal D *ᵥ (Lᴴ *ᵥ v)) := by
      rw [← hLDL, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
        conjTranspose_conjTranspose]
    rw [qf, hq]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hu a, ← hDre a]
    have e : star (star (L a a) * (N *ᵥ v) a) * (((D a).re : ℂ) * (star (L a a) * (N *ᵥ v) a)) =
        (((D a).re * ‖L a a‖ ^ 2 * ‖(N *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      simp only [star_mul', star_star, Complex.star_def, map_mul, Complex.conj_conj]
      ring
    rw [e, Complex.ofReal_re, Complex.ofReal_re]
  · rw [← hLDL, det_mul, det_mul, det_diagonal, det_conjTranspose,
      det_of_isLowerTriangular L hLlow, star_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← hDre a]
    push_cast
    rw [← Complex.mul_conj']
    simp only [Complex.star_def]
    ring

/-- **Step 2 of the Cholesky argument for `Q_*`**: `(1+Q)⁻¹ = Nᴴ diag(d) N` with `N` upper unitriangular,
`0 < d_a ≤ 1` and `∏ d_a⁻¹ = det(1+Q)`. -/
theorem exists_chol_one_add {Q : Matrix (Fin j) (Fin j) ℂ} (hQ : Q.PosSemidef) :
    ∃ (N : Matrix (Fin j) (Fin j) ℂ) (d : Fin j → ℝ), IsUnitriangular N ∧ (∀ a, 0 < d a) ∧
      (∀ a, d a ≤ 1) ∧ (∀ v, qf (1 + Q)⁻¹ v = ∑ a, d a * ‖(N *ᵥ v) a‖ ^ 2) ∧
      ∏ a, (d a)⁻¹ = (1 + Q).det.re := by
  classical
  have hA : (1 + Q).PosDef := PosDef.one.add_posSemidef hQ
  obtain ⟨N, d, hN, hd, hq, hdet⟩ := exists_chol hA.inv
  have hQq : ∀ w, 0 ≤ qf Q w := fun w ↦ hQ.re_dotProduct_nonneg w
  refine ⟨N, d, hN, hd, fun a ↦ ?_, hq, ?_⟩
  · -- `d_a ≤ (1+Q)⁻¹_{aa} ≤ 1`
    have h1 : qf (1 + Q)⁻¹ (Pi.single a 1) ≤ 1 := by
      refine qf_inv_le hA zero_le_one fun w ↦ ?_
      rw [one_mul, qf_add, qf_one]
      have hs : star w ⬝ᵥ Pi.single a 1 = star (w a) := by simp [dotProduct_single]
      rw [hs, norm_star]
      have := Finset.single_le_sum (f := fun b ↦ ‖w b‖ ^ 2) (fun b _ ↦ sq_nonneg _)
        (Finset.mem_univ a)
      linarith [hQq w]
    rw [hq] at h1
    have h2 := Finset.single_le_sum (f := fun b ↦ d b * ‖(N *ᵥ Pi.single a 1) b‖ ^ 2)
      (fun b _ ↦ mul_nonneg (hd b).le (sq_nonneg _)) (Finset.mem_univ a)
    have he : (N *ᵥ Pi.single a 1) a = 1 := by
      simp [mulVec, dotProduct, Pi.single_apply, hN.diag]
    rw [he, norm_one, one_pow, mul_one] at h2
    linarith
  · have hdet' : (1 + Q).det * (1 + Q)⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit), det_one]
    rw [hdet] at hdet'
    have hP : (∏ a, (d a : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a _ ↦ Complex.ofReal_ne_zero.2 (hd a).ne'
    have : (1 + Q).det = ((∏ a, (d a)⁻¹ : ℝ) : ℂ) := by
      rw [eq_div_of_mul_eq hP hdet']
      push_cast
      rw [Finset.prod_inv_distrib, one_div]
    rw [this, Complex.ofReal_re]

end CholExist

/-! ### The (MB) plug for -/

section TubeMassChol

variable {𝔰 : Shape} {b : ℝ} {f : ℕ}

/-- **(MB) with the Cholesky transversal**, raw form: `tubeMass_le_of_fibre` with the polydisc
`(2R²)^{2n²}` replaced by `(πC)^{#(a<c)} ∏_a d_a^{-ϱ}`, under the column bound
`Σ_{a<ϱ} d_a ‖(N·frameMatrix s)_{ac}‖² ≤ C` for `y, s y ∈ A`. No norm bound on `A` is used. -/
theorem tubeMass_le_of_fibre_cholRaw (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁}
    (hA : MeasurableSet A) {N : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ} (hN : IsUnitriangular N)
    {d : Fin 𝔰.ϱ → ℝ} (hd : ∀ a, 0 < d a) (hd1 : ∀ a, d a ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h_col : ∀ y ∈ A, ∀ s ∈ besselU, s * y ∈ A → frameMatrix s ∈ cholFrameSet N d C)
    {K : ℝ≥0∞} (h_fibre : ∀ y : 𝔰.G₁, ∫⁻ u : besselU0 (T := 𝔰.middleGram (1 : ℂ)),
      A.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤ K) (μB 𝔳 : ℝ≥0∞) {M : ℝ}
    (hnum : μB⁻¹ * 𝔳 * (K * .ofReal ((Real.pi * C) ^
        card {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2} *
        ∏ a, (d a)⁻¹ ^ 𝔰.ϱ) * card X.Index) ≤ ENNReal.ofReal M) :
    μB⁻¹ * 𝔳 * tubeMeas X A 1 .univ ≤ ENNReal.ofReal M := by
  rw [tubeMeas_univ]
  exact (mul_le_mul' le_rfl (lintegral_indicator_mul_enorm_sq_le_of_frame X hA
    (cholFrameSet N d C) h_fibre h_col (volume_cholFrameSet_le hN hd hd1 hC))).trans hnum

/-- **(MB) with the Cholesky transversal** — the plug for (MB) chain.
Hypothesis (step 1): for `y, s y ∈ A`, every column `m_c` of the top block of `frameMatrix s`
satisfies `m_c m_cᴴ ≤ C (1+Q)` (as quadratic forms; the dual-frame bound gives `M_top M_topᴴ ≤ nρ²(1+Q_*)`). Then
`(μ_c𝔅)⁻¹ 𝔳 ∫_A ‖W‖² ≤ (μ_c𝔅)⁻¹ 𝔳 K · (πC)^{ϱn/2} det(1+Q)^ϱ · |I|`
replaces `tubeMass_le_of_fibre`'s `(2R²)^{2n²}`. -/
theorem tubeMass_le_of_fibre_chol (X : BesselSystem 𝔰 b f) {A : Set 𝔰.G₁}
    (hA : MeasurableSet A) {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef) {C : ℝ}
    (hC : 0 ≤ C)
    (h_gram : ∀ y ∈ A, ∀ s ∈ besselU, s * y ∈ A → ∀ c (w : Fin 𝔰.ϱ → ℂ),
      ‖star w ⬝ᵥ (fun a ↦ frameMatrix s a.castSucc c)‖ ^ 2 ≤ C * qf (1 + Q) w)
    {K : ℝ≥0∞} (h_fibre : ∀ y : 𝔰.G₁, ∫⁻ u : besselU0 (T := 𝔰.middleGram (1 : ℂ)),
      A.indicator 1 (u * y) ∂𝔰.besselHaar₀ ≤ K) (μB 𝔳 : ℝ≥0∞) {M : ℝ}
    (hnum : μB⁻¹ * 𝔳 * (K * .ofReal ((Real.pi * C) ^
        card {p : Fin (𝔰.ϱ + 1) × Fin (𝔰.ϱ + 1) // p.1 < p.2} *
        (1 + Q).det.re ^ 𝔰.ϱ) * card X.Index) ≤ ENNReal.ofReal M) :
    μB⁻¹ * 𝔳 * tubeMeas X A 1 .univ ≤ ENNReal.ofReal M := by
  classical
  have hA1 : (1 + Q).PosDef := PosDef.one.add_posSemidef hQ
  obtain ⟨N', d, hN', hd, hd1, hq, hdet⟩ := exists_chol_one_add hQ
  refine tubeMass_le_of_fibre_cholRaw X hA (isUnitriangular_extN hN') hd hd1 hC ?_ h_fibre μB 𝔳 ?_
  · intro y hy s hs hsy c
    have := qf_inv_le hA1 hC (h_gram y hy s hs hsy c)
    rw [hq] at this
    simpa [extN_mul_apply] using this
  · rw [← hdet, ← Finset.prod_pow] at hnum
    exact hnum

end TubeMassChol

end New.Strip34.Cover
