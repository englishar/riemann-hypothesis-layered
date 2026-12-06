module

public import Strip.New.Strip.ShearHaar

set_option autoImplicit false

/-! # (group-free part): chart boxes, the box count, measurability, `#{a < b}`

(Theorem 3.1̂, Lemma 3.3̂).
Mathlib + `ShearHaar` only.

* `card_SLIdx`: `#{(b, a) : a < b < n} = n(n−1)/2` (so `m = m̂`).
* Lattice cubes `cube h k` (side `h`) in `ℝ^ι`, disjoint, measurable, of volume `h^{#ι}`.
* `shearPsi Z`: the real chart of Lemma 3.0 at the base matrix `Z` (`shearPhi` without `toLp`),
  `map_shearPsi : map ψ vol = J(Z)⁻¹ vol`.
* **Chart boxes** `chartBox Z h k := ψ⁻¹(cube h k)`; the index set `boxIdx Z h R₁` (cubes meeting
  the chart ball of radius `√(R₁² − r(Z)²)`, a `Finset`); they cover the class set
  `{q_Z ≤ R₁²}` and lie in its enlargement `{q_Z ≤ (R₁ + h√d)²}`.
* **`card_boxIdx_le`** (Lemma 3.3̂ + box count): `#K · h^{2m} ≤ (π(R₁ + h√(2m))²)^m / m!`, from
  `volume_classes_le` (class-set volume) and `card_mul_le_measure` (box count); `J(Z)` cancels.
* Column blocks: if `𝒜` contains the columns of an invertible `Z`, its rows are independent and
  `q_𝒜 ≥ q_Z` (`shearQ_le_of_cols`).
* Measurability of `rowGS`, `shearJ`, `shearR2` along a measurable family of matrices
  (Gram–Schmidt by strong induction), and joint measurability of `(z, Λ) ↦ q_{𝒜(z)}(Λ)`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix InnerProductSpace

namespace New.ShearHaar

/-! ### `#{a < b} = n(n−1)/2` -/

/-- `SLIdx n ≃ Σ b : Fin n, Fin b`. -/
def slIdxEquiv (n : ℕ) : SLIdx n ≃ Σ b : Fin n, Fin b where
  toFun q := ⟨q.1.1, ⟨q.1.2, q.2⟩⟩
  invFun s := ⟨(s.1, ⟨s.2, s.2.2.trans s.1.2⟩), s.2.2⟩
  left_inv q := rfl
  right_inv s := rfl

theorem card_SLIdx (n : ℕ) : Fintype.card (SLIdx n) = n * (n - 1) / 2 := by
  rw [Fintype.card_congr (slIdxEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, ← Finset.sum_range_id_mul_two n,
    Nat.mul_div_cancel _ two_pos]

theorem card_SLIdx_le (n : ℕ) : Fintype.card (SLIdx n) ≤ n ^ 2 := by
  calc Fintype.card (SLIdx n) ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
    _ = n ^ 2 := by simp [sq]

/-! ### Lattice cubes -/

section Cubes

variable {ι : Type*} [Fintype ι]

/-- The lattice index `⌊y_i / h⌋` of a point. -/
def cubeIdx (h : ℝ) (y : ι → ℝ) : ι → ℤ := fun i => ⌊y i / h⌋

/-- The half-open lattice cube of side `h` with index `k`. -/
def cube (h : ℝ) (k : ι → ℤ) : Set (ι → ℝ) := {y | cubeIdx h y = k}

theorem measurable_cubeIdx (h : ℝ) : Measurable (cubeIdx (ι := ι) h) :=
  measurable_pi_iff.2 fun i => Int.measurable_floor.comp
    (by fun_prop : Measurable fun y : ι → ℝ => y i / h)

theorem measurableSet_cube (h : ℝ) (k : ι → ℤ) : MeasurableSet (cube h k) :=
  measurable_cubeIdx h (measurableSet_singleton k)

theorem cube_disjoint (h : ℝ) : Pairwise (Function.onFun Disjoint (cube (ι := ι) h)) := by
  intro k k' hkk'
  refine Set.disjoint_left.2 fun y hy hy' => hkk' ?_
  exact hy.symm.trans hy'

theorem mem_cube_self (h : ℝ) (y : ι → ℝ) : y ∈ cube h (cubeIdx h y) := rfl

theorem cube_eq_pi {h : ℝ} (hh : 0 < h) (k : ι → ℤ) :
    cube h k = Set.univ.pi fun i => Set.Ico ((k i : ℝ) * h) ((k i : ℝ) * h + h) := by
  ext y
  simp only [cube, cubeIdx, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico,
    funext_iff, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ hh, div_lt_iff₀ hh, add_mul, one_mul]

theorem volume_cube {h : ℝ} (hh : 0 < h) (k : ι → ℤ) :
    volume (cube h k) = ENNReal.ofReal (h ^ Fintype.card ι) := by
  rw [cube_eq_pi hh, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left]
  rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hh.le]

/-- Euclidean length of a real vector. -/
def eNorm' (y : ι → ℝ) : ℝ := ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖

theorem eNorm'_sq (y : ι → ℝ) : eNorm' y ^ 2 = ∑ i, y i ^ 2 := by
  rw [eNorm', EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem eNorm'_nonneg (y : ι → ℝ) : 0 ≤ eNorm' y := norm_nonneg _

/-- Two points of one cube are within `h√#ι`. -/
theorem eNorm'_le_of_mem_cube {h : ℝ} (hh : 0 < h) {k : ι → ℤ} {y y' : ι → ℝ}
    (hy : y ∈ cube h k) (hy' : y' ∈ cube h k) :
    eNorm' y ≤ eNorm' y' + h * √(Fintype.card ι) := by
  rw [cube_eq_pi hh] at hy hy'
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico] at hy hy'
  have hd : eNorm' (y - y') ≤ h * √(Fintype.card ι) := by
    have h2 : eNorm' (y - y') ^ 2 ≤ (h * √(Fintype.card ι)) ^ 2 := by
      rw [eNorm'_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ i, (y - y') i ^ 2 ≤ ∑ _i : ι, h ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have a1 := hy i; have a2 := hy' i
            simp only [Pi.sub_apply]
            exact sq_le_sq' (by linarith [a1.1, a1.2, a2.1, a2.2]) (by linarith [a1.1, a1.2, a2.1, a2.2])
        _ = h ^ 2 * Fintype.card ι := by simp [mul_comm]
    exact (sq_le_sq₀ (eNorm'_nonneg _) (by positivity)).1 h2
  calc eNorm' y = ‖(WithLp.toLp 2 (y - y') : EuclideanSpace ℝ ι) +
        WithLp.toLp 2 y'‖ := by rw [eNorm', ← WithLp.toLp_add, sub_add_cancel]
    _ ≤ eNorm' (y - y') + eNorm' y' := norm_add_le _ _
    _ ≤ eNorm' y' + h * √(Fintype.card ι) := by linarith

theorem abs_le_eNorm' (y : ι → ℝ) (i : ι) : |y i| ≤ eNorm' y := by
  have h1 : y i ^ 2 ≤ eNorm' y ^ 2 := by
    rw [eNorm'_sq]
    exact Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq' h1 (eNorm'_nonneg _) |> fun h => abs_le.2 h

/-- The cube indices that can meet the ball `eNorm' ≤ a` (a finite range). -/
def cubeRange (h a : ℝ) [DecidableEq ι] : Finset (ι → ℤ) :=
  Finset.Icc (fun _ => -⌈a / h⌉ - 1) (fun _ => ⌈a / h⌉ + 1)

theorem cubeIdx_mem_cubeRange [DecidableEq ι] {h a : ℝ} (hh : 0 < h) {y : ι → ℝ}
    (hy : eNorm' y ≤ a) : cubeIdx h y ∈ cubeRange h a := by
  rw [cubeRange, Finset.mem_Icc]
  have hb : ∀ i, |y i / h| ≤ a / h := fun i => by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right ((abs_le_eNorm' y i).trans hy) hh.le
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := (abs_le.1 (hb i)).1
    have h2 : -⌈a / h⌉ ≤ ⌊y i / h⌋ := Int.le_floor.2 (by
      push_cast; linarith [Int.le_ceil (a / h)])
    show -⌈a / h⌉ - 1 ≤ ⌊y i / h⌋
    omega
  · have h1 := (abs_le.1 (hb i)).2
    have h2 : ⌊y i / h⌋ ≤ ⌈a / h⌉ :=
      Int.cast_le.1 ((Int.floor_le _).trans (h1.trans (Int.le_ceil _)))
    show ⌊y i / h⌋ ≤ ⌈a / h⌉ + 1
    omega

end Cubes


/-! ### The real chart at the base matrix and the chart boxes -/

section ChartBoxes

variable {ϱ p : ℕ} (Z : Matrix (Fin ϱ) (Fin p) ℂ)

/-- The real chart of Lemma 3.0 at `Z` (`shearPhi` before `toLp`): `Λ ↦ ((Λ⁻¹L_Z)_{ba} d_a)`. -/
def shearPsi (x : Coord ϱ) : SLIdx ϱ ⊕ SLIdx ϱ → ℝ := scaleL Z (realEquiv (subst (gsL Z) x))

theorem measurable_shearPsi : Measurable (shearPsi Z) :=
  (LinearMap.continuous_of_finiteDimensional (scaleL Z)).measurable.comp
    (realEquiv.measurable.comp (measurable_subst (isLU_gsL Z)))

theorem shearQ_eq_psi (x : Coord ϱ) : shearQ Z x = shearR2 Z + eNorm' (shearPsi Z x) ^ 2 :=
  shearQ_eq Z x

variable {Z}

theorem map_shearPsi (hZ : LinearIndependent ℂ (rowVec Z)) :
    Measure.map (shearPsi Z) (volume : Measure (Coord ϱ)) =
      ENNReal.ofReal (shearJ Z)⁻¹ • volume := by
  have hRS := measurePreserving_realEquiv.comp (measurePreserving_subst (isLU_gsL Z))
  have hdet : LinearMap.det (scaleL Z) ≠ 0 := by rw [det_scaleL]; exact (shearJ_pos Z hZ).ne'
  have hD : Measurable (scaleL Z) :=
    (LinearMap.continuous_of_finiteDimensional (scaleL Z)).measurable
  have e : shearPsi Z = scaleL Z ∘ (realEquiv ∘ subst (gsL Z)) := rfl
  rw [e, ← Measure.map_map hD hRS.measurable, hRS.map_eq,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, det_scaleL,
    abs_of_pos (inv_pos.2 (shearJ_pos Z hZ))]

variable (Z)

/-- The chart radius available to classes: `√(R₁² − r(Z)²)` (`0` if negative). -/
def chartRad (R₁ : ℝ) : ℝ := √(R₁ ^ 2 - shearR2 Z)

/-- **Chart box** of side `h` and index `k`: `{Λ : ψ_Z(Λ) ∈ cube h k}`. -/
def chartBox (h : ℝ) (k : SLIdx ϱ ⊕ SLIdx ϱ → ℤ) : Set (Coord ϱ) := shearPsi Z ⁻¹' cube h k

/-- The box indices: cubes meeting the chart ball of radius `chartRad Z R₁`. -/
def boxIdx (h R₁ : ℝ) : Finset (SLIdx ϱ ⊕ SLIdx ϱ → ℤ) := by
  classical
  exact (cubeRange h (chartRad Z R₁)).filter
    fun k => shearR2 Z ≤ R₁ ^ 2 ∧ ∃ y, eNorm' y ≤ chartRad Z R₁ ∧ y ∈ cube h k

theorem measurableSet_chartBox (h : ℝ) (k) : MeasurableSet (chartBox Z h k) :=
  measurable_shearPsi Z (measurableSet_cube h k)

theorem chartBox_disjoint (h R₁ : ℝ) :
    Pairwise (Function.onFun Disjoint (fun k : boxIdx Z h R₁ => chartBox Z h k.1)) := by
  intro k k' hkk'
  exact (cube_disjoint h (fun e => hkk' (Subtype.ext e))).preimage _

/-- **The boxes cover the class set** `{Λ : |Λ⁻¹Z|_F ≤ R₁}`. -/
theorem mem_iUnion_chartBox {h R₁ : ℝ} (hh : 0 < h) {x : Coord ϱ} (hx : shearQ Z x ≤ R₁ ^ 2) :
    x ∈ ⋃ k : boxIdx Z h R₁, chartBox Z h k.1 := by
  classical
  have hR2 : shearR2 Z ≤ R₁ ^ 2 := by
    rw [shearQ_eq_psi] at hx; nlinarith [sq_nonneg (eNorm' (shearPsi Z x))]
  have hy : eNorm' (shearPsi Z x) ≤ chartRad Z R₁ := by
    rw [chartRad]
    refine Real.le_sqrt_of_sq_le ?_
    rw [shearQ_eq_psi] at hx; linarith
  refine Set.mem_iUnion.2 ⟨⟨cubeIdx h (shearPsi Z x), ?_⟩, mem_cube_self h _⟩
  simp only [boxIdx, Finset.mem_filter]
  exact ⟨cubeIdx_mem_cubeRange hh hy, hR2, _, hy, mem_cube_self h _⟩

/-- Every box lies in the enlarged class set `{q_Z ≤ (R₁ + h√d)²}`. -/
theorem chartBox_subset {h R₁ : ℝ} (hh : 0 < h) (hR : 0 ≤ R₁) (hr : 0 ≤ shearR2 Z)
    (k : boxIdx Z h R₁) :
    chartBox Z h k.1 ⊆
      {x | shearQ Z x ≤ (R₁ + h * √(Fintype.card (SLIdx ϱ ⊕ SLIdx ϱ))) ^ 2} := by
  classical
  intro x hx
  obtain ⟨-, hR2, y, hy, hyk⟩ := Finset.mem_filter.1 k.2
  have h1 := eNorm'_le_of_mem_cube hh hx hyk
  set c := h * √(Fintype.card (SLIdx ϱ ⊕ SLIdx ϱ))
  have hc : 0 ≤ c := by positivity
  set a := chartRad Z R₁
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : shearR2 Z + a ^ 2 ≤ R₁ ^ 2 := by
    have e : a ^ 2 = R₁ ^ 2 - shearR2 Z := Real.sq_sqrt (by linarith)
    linarith
  have haR : a ≤ R₁ := by nlinarith
  show shearQ Z x ≤ (R₁ + c) ^ 2
  rw [shearQ_eq_psi]
  have h3 : eNorm' (shearPsi Z x) ^ 2 ≤ (a + c) ^ 2 :=
    pow_le_pow_left₀ (eNorm'_nonneg _) (h1.trans (by linarith)) 2
  nlinarith

theorem volume_chartBox (hZ : LinearIndependent ℂ (rowVec Z)) {h : ℝ} (hh : 0 < h) (k) :
    volume (chartBox Z h k) =
      ENNReal.ofReal (shearJ Z)⁻¹ * ENNReal.ofReal (h ^ Fintype.card (SLIdx ϱ ⊕ SLIdx ϱ)) := by
  rw [chartBox, ← Measure.map_apply (measurable_shearPsi Z) (measurableSet_cube h k),
    map_shearPsi hZ, Measure.smul_apply, smul_eq_mul, volume_cube hh]

/-- **The class count**: the class-set volume `volume_classes_le`
of the enlarged class set and `card_mul_le_measure` give
`#K · h^{2m} ≤ (π(R₁ + h√(2m))²)^m / m!`; the Jacobian `J(Z)` cancels. -/
theorem card_boxIdx_le (hZ : LinearIndependent ℂ (rowVec Z)) (hϱ : 2 ≤ ϱ) {h R₁ : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R₁) :
    ((boxIdx Z h R₁).card : ℝ) * h ^ (2 * Fintype.card (SLIdx ϱ)) ≤
      (Real.pi * (R₁ + h * √(2 * Fintype.card (SLIdx ϱ))) ^ 2) ^ Fintype.card (SLIdx ϱ) /
        (Fintype.card (SLIdx ϱ)).factorial := by
  set m := Fintype.card (SLIdx ϱ)
  have hd : Fintype.card (SLIdx ϱ ⊕ SLIdx ϱ) = 2 * m := by rw [Fintype.card_sum]; ring
  have hJ := shearJ_pos Z hZ
  set R := R₁ + h * √(2 * (m : ℝ))
  have hR' : 0 ≤ R := by positivity
  have hsub := chartBox_subset Z hh hR (Finset.sum_nonneg fun a _ => sq_nonneg _)
  rw [hd] at hsub
  push_cast at hsub
  have key := ShearHaar.card_mul_le_measure (μ := (volume : Measure (Coord ϱ)))
    (fun k : boxIdx Z h R₁ => measurableSet_chartBox Z h k.1) (chartBox_disjoint Z h R₁)
    (S := {x | shearQ Z x ≤ R ^ 2}) hsub
    (v := ENNReal.ofReal (shearJ Z)⁻¹ * ENNReal.ofReal (h ^ (2 * m)))
    (fun k => by rw [volume_chartBox Z hZ hh, hd])
  have hvol := volume_classes_le Z hZ hϱ hR'
  have h2 := key.trans hvol
  rw [Fintype.card_coe, ← ENNReal.ofReal_mul (inv_nonneg.2 hJ.le),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [le_div_iff₀ (by positivity)] at h2
  rw [le_div_iff₀ hm]
  have e : (boxIdx Z h R₁).card * ((shearJ Z)⁻¹ * h ^ (2 * m)) * (m.factorial * shearJ Z) =
      (boxIdx Z h R₁).card * h ^ (2 * m) * m.factorial := by field_simp
  linarith

end ChartBoxes

/-! ### Column blocks -/

section Cols

variable {ϱ p : ℕ}

/-- If `𝒜` contains the columns of `Z` (via `c`), then `q_Z ≤ q_𝒜`. -/
theorem shearQ_le_of_cols {A : Matrix (Fin ϱ) (Fin p) ℂ} {Z : Matrix (Fin ϱ) (Fin ϱ) ℂ}
    (c : Fin ϱ ↪ Fin p) (hc : ∀ i a, A i (c a) = Z i a) (x : Coord ϱ) :
    shearQ Z x ≤ shearQ A x := by
  refine Finset.sum_le_sum fun b _ => ?_
  have e : ∀ a, ((lam x)⁻¹ * Z) b a = ((lam x)⁻¹ * A) b (c a) := fun a => by
    simp only [Matrix.mul_apply, hc]
  simp_rw [e]
  rw [← Finset.sum_map Finset.univ c (fun j => ‖((lam x)⁻¹ * A) b j‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- If `𝒜` contains the columns of an invertible `Z`, its rows are independent. -/
theorem linearIndependent_rowVec_of_cols {A : Matrix (Fin ϱ) (Fin p) ℂ}
    {Z : Matrix (Fin ϱ) (Fin ϱ) ℂ} (hZ : Z.det ≠ 0) (c : Fin ϱ ↪ Fin p)
    (hc : ∀ i a, A i (c a) = Z i a) : LinearIndependent ℂ (rowVec A) := by
  let L : EuclideanSpace ℂ (Fin p) →ₗ[ℂ] (Fin ϱ → ℂ) :=
    { toFun := fun v a => v.ofLp (c a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hZr : LinearIndependent ℂ (fun i => Z i) :=
    Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det Z).2 (isUnit_iff_ne_zero.2 hZ))
  refine LinearIndependent.of_comp L ?_
  convert hZr using 1
  funext i a
  exact hc i a

end Cols

/-! ### Measurability along a family of matrices -/

section Meas

variable {ϱ p : ℕ} {G : Type*} [MeasurableSpace G] {A : G → Matrix (Fin ϱ) (Fin p) ℂ}

theorem measurable_rowVec (hA : ∀ i j, Measurable fun z => A z i j) (a : Fin ϱ) :
    Measurable fun z => rowVec (A z) a :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j => hA a j)

set_option maxHeartbeats 1000000 in
theorem measurable_gsRow (hA : ∀ i j, Measurable fun z => A z i j) (a : Fin ϱ) :
    Measurable fun z => gsRow (A z) a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    have e : ∀ z, gsRow (A z) a = rowVec (A z) a - ∑ i ∈ Finset.Iio a,
        (inner ℂ (gsRow (A z) i) (rowVec (A z) a) / (‖gsRow (A z) i‖ : ℂ) ^ 2) •
          gsRow (A z) i := fun z => by
      rw [eq_sub_iff_add_eq]; exact (gramSchmidt_def'' ℂ (rowVec (A z)) a).symm
    simp_rw [e]
    refine (measurable_rowVec hA a).sub (Finset.measurable_sum _ fun i hi => ?_)
    have hi' := ih i (Finset.mem_Iio.1 hi)
    have hc : Measurable fun z => inner ℂ (gsRow (A z) i) (rowVec (A z) a) /
        (‖gsRow (A z) i‖ : ℂ) ^ 2 :=
      ((continuous_inner (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin p))).measurable2 hi' (measurable_rowVec hA a)).div
        ((Complex.measurable_ofReal.comp hi'.norm).pow_const 2)
    exact continuous_smul.measurable2 hc hi'

theorem measurable_rowGS (hA : ∀ i j, Measurable fun z => A z i j) (a : Fin ϱ) :
    Measurable fun z => rowGS (A z) a := (measurable_gsRow hA a).norm

theorem measurable_shearJ (hA : ∀ i j, Measurable fun z => A z i j) :
    Measurable fun z => shearJ (A z) :=
  Finset.measurable_prod _ fun q _ => (measurable_rowGS hA _).pow_const 2

theorem continuous_lam : Continuous (lam (ϱ := ϱ)) := by
  refine continuous_const.add (continuous_pi fun b => continuous_pi fun a => ?_)
  unfold toMat
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem lam_inv_eq_adjugate (x : Coord ϱ) : (lam x)⁻¹ = (lam x).adjugate := by
  rw [Matrix.inv_def, (isLU_lam x).det, Ring.inverse_one, one_smul]

theorem continuous_lam_inv : Continuous fun x : Coord ϱ => (lam x)⁻¹ := by
  simp_rw [lam_inv_eq_adjugate]
  exact continuous_lam.matrix_adjugate

/-- Joint measurability of `(z, Λ) ↦ q_{𝒜(z)}(Λ)`. -/
theorem measurable_shearQ_uncurry (hA : ∀ i j, Measurable fun z => A z i j) :
    Measurable fun w : G × Coord ϱ => shearQ (A w.1) w.2 := by
  unfold shearQ
  refine Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.pow_const (Measurable.norm ?_) 2
  simp only [Matrix.mul_apply]
  refine Finset.measurable_sum _ fun c _ => Measurable.mul ?_ ((hA c j).comp measurable_fst)
  exact ((continuous_apply c).comp ((continuous_apply b).comp continuous_lam_inv)).measurable.comp
    measurable_snd

end Meas

end New.ShearHaar
