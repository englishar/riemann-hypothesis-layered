module

public import Strip.New.Strip.ShearPartition

set_option autoImplicit false

/-! # Haar measure on `N⁻_ϱ` and the chart of Lemma 3.0

 (Lemma 3.0) (ϱ → n).
Group-free: `N⁻_ϱ` is parametrised by its strictly lower entries `x : SLIdx ϱ → ℂ` with Lebesgue
measure (`lam x = 1 + toMat x`).

* `map_subst`: `Λ ↦ Λ⁻¹B` (`B` lower unitriangular) preserves Lebesgue measure: the map is a
  bijection with derivative `h ↦ −Λ⁻¹hΛ⁻¹B`, a unipotent sandwich of determinant `±1`
  (`det_sand`, via `det(1 + nilpotent) = 1`). So Lebesgue measure is Haar measure, invariant
  under inversion and translations.
* Gram–Schmidt `𝒜 = L_𝒜 G` (`gsL`, `gsRow`, `rowGS = d_a`), `|NG|_F² = ∑ |N_{ba}|² d_a²`.
* `shearChart`: the `ShearChart` of `ShearPartition` with `J = ∏_{a<b} d_a²`, `r² = ∑ d_a²`.
* `integral_triangular_shear` (Lemma 3.0), `integral_partition_eq_one_nminus`,
  `integral_abs_partition_le_nminus` (Theorem 3.1 (1), (2) on `N⁻_ϱ`).
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix InnerProductSpace

namespace New.ShearHaar

variable {ϱ : ℕ}

/-- Strictly-lower index pairs `(b, a)`, `a < b`. -/
abbrev SLIdx (ϱ : ℕ) := {p : Fin ϱ × Fin ϱ // p.2 < p.1}

/-- Coordinates of `N⁻_ϱ`: the strictly lower entries. -/
abbrev Coord (ϱ : ℕ) := SLIdx ϱ → ℂ

abbrev Mat (ϱ : ℕ) := Matrix (Fin ϱ) (Fin ϱ) ℂ

def toMat (x : Coord ϱ) : Mat ϱ := fun b a => if h : a < b then x ⟨(b, a), h⟩ else 0

def ofMat (M : Mat ϱ) : Coord ϱ := fun p => M p.1.1 p.1.2

def toMatₗ : Coord ϱ →ₗ[ℝ] Mat ϱ where
  toFun := toMat
  map_add' x y := by ext b a; simp only [toMat, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    ext b a; simp only [toMat, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [Complex.real_smul]

def ofMatₗ : Mat ϱ →ₗ[ℝ] Coord ϱ where
  toFun := ofMat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Strictly lower. -/
def IsSL (M : Mat ϱ) : Prop := ∀ b a, ¬ a < b → M b a = 0
/-- Lower (non-strict). -/
def IsLow (M : Mat ϱ) : Prop := ∀ b a, b < a → M b a = 0
/-- Lower unitriangular. -/
def IsLU (P : Mat ϱ) : Prop := IsSL (P - 1)

theorem isSL_toMat (x : Coord ϱ) : IsSL (toMat x) := fun b a h => by simp [toMat, h]

@[simp] theorem ofMat_toMat (x : Coord ϱ) : ofMat (toMat x) = x := by
  funext p; simp only [ofMat, toMat, dif_pos p.2]

theorem toMat_ofMat {M : Mat ϱ} (h : IsSL M) : toMat (ofMat M) = M := by
  ext b a; simp only [toMat, ofMat]; split_ifs with hab
  · rfl
  · exact (h b a hab).symm

theorem IsSL.isLow {M : Mat ϱ} (h : IsSL M) : IsLow M := fun b a hba =>
  h b a (fun h' => lt_asymm hba h')

theorem isLow_one : IsLow (1 : Mat ϱ) := fun b a h => by simp [Matrix.one_apply, h.ne]

theorem IsLow.mul {M N : Mat ϱ} (hM : IsLow M) (hN : IsLow N) : IsLow (M * N) := by
  intro b a hba
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hbc : b < c
  · simp [hM b c hbc]
  · have : c < a := lt_of_le_of_lt (not_lt.1 hbc) hba
    simp [hN c a this]

theorem IsLow.pow {M : Mat ϱ} (h : IsLow M) (k : ℕ) : IsLow (M ^ k) := by
  induction k with
  | zero => simpa using isLow_one
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem IsLow.mul_isSL {M N : Mat ϱ} (hM : IsLow M) (hN : IsSL N) : IsSL (M * N) := by
  intro b a hba
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hbc : b < c
  · simp [hM b c hbc]
  · have : ¬ a < c := fun h => hba (lt_of_lt_of_le h (not_lt.1 hbc))
    simp [hN c a this]

theorem IsSL.mul_isLow {M N : Mat ϱ} (hM : IsSL M) (hN : IsLow N) : IsSL (M * N) := by
  intro b a hba
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hbc : c < b
  · have : c < a := lt_of_lt_of_le hbc (not_lt.1 hba)
    simp [hN c a this]
  · simp [hM b c hbc]

theorem IsSL.add {M N : Mat ϱ} (hM : IsSL M) (hN : IsSL N) : IsSL (M + N) := fun b a h => by
  simp [hM b a h, hN b a h]

theorem IsSL.neg {M : Mat ϱ} (hM : IsSL M) : IsSL (-M) := fun b a h => by simp [hM b a h]

theorem isSL_zero : IsSL (0 : Mat ϱ) := fun _ _ _ => rfl

theorem IsLU.isLow {P : Mat ϱ} (h : IsLU P) : IsLow P := by
  have : P = (P - 1) + 1 := by abel
  intro b a hba; rw [this]; simp [IsSL.isLow h b a hba, Matrix.one_apply, hba.ne]

theorem isLU_one_add {S : Mat ϱ} (h : IsSL S) : IsLU (1 + S) := by
  simpa [IsLU] using h

theorem IsLU.mul {P Q : Mat ϱ} (hP : IsLU P) (hQ : IsLU Q) : IsLU (P * Q) := by
  have : P * Q - 1 = (P - 1) * Q + (Q - 1) := by noncomm_ring
  unfold IsLU; rw [this]
  exact IsSL.add (IsSL.mul_isLow hP hQ.isLow) hQ

/-- Depth-`k` strictly lower: `M b a = 0` unless `a + k ≤ b`. -/
def IsDepth (k : ℕ) (M : Mat ϱ) : Prop := ∀ b a : Fin ϱ, (b : ℕ) < a + k → M b a = 0

theorem IsDepth.mul {k : ℕ} {M N : Mat ϱ} (hM : IsDepth k M) (hN : IsSL N) :
    IsDepth (k + 1) (M * N) := by
  intro b a hba
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hac : a < c
  · have : (b : ℕ) < c + k := by have := Fin.lt_def.1 hac; omega
    simp [hM b c this]
  · simp [hN c a hac]

theorem IsSL.pow_eq_zero {S : Mat ϱ} (h : IsSL S) : S ^ ϱ = 0 := by
  have key : ∀ k, IsDepth k (S ^ k) := by
    intro k; induction k with
    | zero =>
      intro b a hba
      have hne : b ≠ a := fun e => by subst e; simp at hba
      rw [pow_zero, Matrix.one_apply, if_neg hne]
    | succ k ih => rw [pow_succ]; exact ih.mul h
  ext b a; exact key ϱ b a (by have := a.2; have := b.2; omega)

theorem IsLU.det {P : Mat ϱ} (h : IsLU P) : P.det = 1 := by
  have hl : P.BlockTriangular OrderDual.toDual := fun b a hba => h.isLow b a hba
  rw [Matrix.det_of_isLowerTriangular P hl]
  refine Finset.prod_eq_one fun a _ => ?_
  have := h a a (lt_irrefl a)
  simpa [sub_eq_zero] using this

theorem IsLU.inv {P : Mat ϱ} (h : IsLU P) : IsLU P⁻¹ := by
  set S := P - 1
  have hP : P = 1 + S := by simp [S]
  set Q : Mat ϱ := ∑ i ∈ Finset.range ϱ, (-S) ^ i
  have hPQ : P * Q = 1 := by
    have := mul_neg_geom_sum (-S) ϱ
    have h0 : (-S) ^ ϱ = 0 := (IsSL.neg h).pow_eq_zero
    rw [h0, sub_zero, sub_neg_eq_add] at this
    rw [hP]; exact this
  have hinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  rw [hinv]
  unfold IsLU
  have hQ : Q - 1 = ∑ i ∈ Finset.range ϱ, ((-S) ^ i - if i = 0 then 1 else 0) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    by_cases hϱ : ϱ = 0
    · subst hϱ; ext b a; exact b.elim0
    · rw [Finset.sum_ite_eq']; simp [Nat.pos_of_ne_zero hϱ]
  rw [hQ]
  refine Finset.sum_induction _ IsSL (fun _ _ => IsSL.add) isSL_zero fun i _ => ?_
  rcases i with _ | i
  · simpa using isSL_zero
  · simp only [Nat.succ_ne_zero, if_false, sub_zero, pow_succ]
    exact IsLow.mul_isSL ((IsSL.neg h).isLow.pow i) (IsSL.neg h)

/-! ### Determinants of unipotent sandwich maps -/

theorem det_one_add_of_isNilpotent_mat {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsNilpotent M) : (1 + M).det = 1 := by
  have hu := Matrix.isUnit_charpolyRev_of_isNilpotent hM.neg
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 hu
  have key : ∀ t : ℝ, (Matrix.charpolyRev (-M)).eval t = (1 + t • M).det := by
    intro t
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j
    simp [Matrix.one_apply]
    split_ifs <;> simp [mul_comm]
  have h0 := key 0
  have h1 := key 1
  rw [← hr] at h0 h1
  simp only [Polynomial.eval_C, zero_smul, add_zero, det_one, one_smul] at h0 h1
  rw [← h1, h0]

theorem det_one_add_of_isNilpotent {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {N : V →ₗ[ℝ] V} (hN : IsNilpotent N) :
    LinearMap.det (1 + N) = 1 := by
  let b := Module.finBasis ℝ V
  have e : ∀ f : V →ₗ[ℝ] V, LinearMap.toMatrix b b f = LinearMap.toMatrixAlgEquiv b f :=
    fun f => by ext i j; rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [← LinearMap.det_toMatrix b, e, map_add, map_one]
  exact det_one_add_of_isNilpotent_mat (hN.map (LinearMap.toMatrixAlgEquiv b))

/-- `h ↦ M · h` on strictly lower coordinates. -/
def lmul (M : Mat ϱ) : Coord ϱ →ₗ[ℝ] Coord ϱ :=
  ofMatₗ ∘ₗ LinearMap.mulLeft ℝ M ∘ₗ toMatₗ

/-- `h ↦ h · M` on strictly lower coordinates. -/
def rmul (M : Mat ϱ) : Coord ϱ →ₗ[ℝ] Coord ϱ :=
  ofMatₗ ∘ₗ LinearMap.mulRight ℝ M ∘ₗ toMatₗ

@[simp] theorem lmul_apply (M : Mat ϱ) (h : Coord ϱ) : lmul M h = ofMat (M * toMat h) := rfl
@[simp] theorem rmul_apply (M : Mat ϱ) (h : Coord ϱ) : rmul M h = ofMat (toMat h * M) := rfl

theorem lmul_mul {M M' : Mat ϱ} (hM' : IsLow M') : lmul (M * M') = lmul M ∘ₗ lmul M' := by
  refine LinearMap.ext fun h => ?_
  simp [toMat_ofMat (hM'.mul_isSL (isSL_toMat h)), mul_assoc]

theorem rmul_mul {M M' : Mat ϱ} (hM' : IsLow M') : rmul (M' * M) = rmul M ∘ₗ rmul M' := by
  refine LinearMap.ext fun h => ?_
  simp [toMat_ofMat ((isSL_toMat h).mul_isLow hM'), mul_assoc]

theorem lmul_pow {S : Mat ϱ} (hS : IsLow S) (k : ℕ) : lmul S ^ k = lmul (S ^ k) := by
  induction k with
  | zero => refine LinearMap.ext fun h => ?_; simp
  | succ k ih => rw [pow_succ', ih, pow_succ', lmul_mul (hS.pow k)]; rfl

theorem rmul_pow {S : Mat ϱ} (hS : IsLow S) (k : ℕ) : rmul S ^ k = rmul (S ^ k) := by
  induction k with
  | zero => refine LinearMap.ext fun h => ?_; simp
  | succ k ih => rw [pow_succ, ih, pow_succ', rmul_mul hS]; rfl

theorem IsLow.isLow_sub_one {P : Mat ϱ} (h : IsLow P) : IsLow (P - 1) := fun b a hba => by
  simp [h b a hba, Matrix.one_apply, hba.ne]

theorem det_lmul {P : Mat ϱ} (hP : IsLU P) : LinearMap.det (lmul P) = 1 := by
  have e : lmul P = 1 + lmul (P - 1) := by
    refine LinearMap.ext fun h => ?_
    simp only [LinearMap.add_apply, Module.End.one_apply, lmul_apply]
    rw [sub_mul, Matrix.one_mul]
    show ofMat (P * toMat h) = h + ofMat (P * toMat h - toMat h)
    rw [show ofMat (P * toMat h - toMat h) = ofMat (P * toMat h) - ofMat (toMat h) from rfl,
      ofMat_toMat]; abel
  rw [e]
  refine det_one_add_of_isNilpotent ⟨ϱ, ?_⟩
  rw [lmul_pow hP.isLow.isLow_sub_one, IsSL.pow_eq_zero hP]
  refine LinearMap.ext fun h => ?_
  simp only [lmul_apply, rmul_apply, zero_mul, mul_zero, LinearMap.zero_apply]; rfl

theorem det_rmul {P : Mat ϱ} (hP : IsLU P) : LinearMap.det (rmul P) = 1 := by
  have e : rmul P = 1 + rmul (P - 1) := by
    refine LinearMap.ext fun h => ?_
    simp only [LinearMap.add_apply, Module.End.one_apply, rmul_apply]
    rw [mul_sub, Matrix.mul_one]
    show ofMat (toMat h * P) = h + ofMat (toMat h * P - toMat h)
    rw [show ofMat (toMat h * P - toMat h) = ofMat (toMat h * P) - ofMat (toMat h) from rfl,
      ofMat_toMat]; abel
  rw [e]
  refine det_one_add_of_isNilpotent ⟨ϱ, ?_⟩
  rw [rmul_pow hP.isLow.isLow_sub_one, IsSL.pow_eq_zero hP]
  refine LinearMap.ext fun h => ?_
  simp only [lmul_apply, rmul_apply, zero_mul, mul_zero, LinearMap.zero_apply]; rfl

/-- The sandwich `h ↦ P h Q`. -/
def sand (P Q : Mat ϱ) : Coord ϱ →ₗ[ℝ] Coord ϱ := lmul P ∘ₗ rmul Q

theorem sand_apply {P Q : Mat ϱ} (hQ : IsLow Q) (h : Coord ϱ) :
    sand P Q h = ofMat (P * toMat h * Q) := by
  simp [sand, toMat_ofMat ((isSL_toMat h).mul_isLow hQ), mul_assoc]

theorem det_sand {P Q : Mat ϱ} (hP : IsLU P) (hQ : IsLU Q) : LinearMap.det (sand P Q) = 1 := by
  rw [sand, LinearMap.det_comp, det_lmul hP, det_rmul hQ, one_mul]

/-! ### The substitution `Λ ↦ Λ⁻¹ B` preserves Lebesgue measure on `N⁻_ϱ` -/

/-- The lower unitriangular matrix with strictly lower entries `x`. -/
def lam (x : Coord ϱ) : Mat ϱ := 1 + toMat x

theorem isLU_lam (x : Coord ϱ) : IsLU (lam x) := isLU_one_add (isSL_toMat x)

theorem ofMat_sub_one (M : Mat ϱ) : ofMat (M - 1) = ofMat M := by
  funext p; simp [ofMat, Matrix.one_apply, p.2.ne']

theorem lam_ofMat {M : Mat ϱ} (h : IsLU M) : lam (ofMat M) = M := by
  rw [lam, ← ofMat_sub_one, toMat_ofMat h]; abel

@[simp] theorem ofMat_lam (x : Coord ϱ) : ofMat (lam x) = x := by
  rw [← ofMat_sub_one, lam, add_sub_cancel_left, ofMat_toMat]

theorem isUnit_of_isLU {P : Mat ϱ} (h : IsLU P) : IsUnit P :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by rw [h.det]; exact isUnit_one)

/-- `Λ ↦ Λ⁻¹ B` in coordinates. -/
def subst (B : Mat ϱ) (x : Coord ϱ) : Coord ϱ := ofMat ((lam x)⁻¹ * B)

theorem lam_subst {B : Mat ϱ} (hB : IsLU B) (x : Coord ϱ) :
    lam (subst B x) = (lam x)⁻¹ * B :=
  lam_ofMat ((isLU_lam x).inv.mul hB)

theorem subst_injective {B : Mat ϱ} (hB : IsLU B) : Function.Injective (subst B) := by
  intro x y hxy
  have h := congrArg lam hxy
  rw [lam_subst hB, lam_subst hB] at h
  have hBu := isUnit_of_isLU hB
  have h' : (lam x)⁻¹ = (lam y)⁻¹ := by
    have := congrArg (· * B⁻¹) h
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu)]
      using this
  have h'' : lam x = lam y := by
    have := congrArg (·⁻¹) h'
    rwa [Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_isLU (isLU_lam x))),
      Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_isLU (isLU_lam y)))] at this
  simpa using congrArg ofMat h''

theorem subst_surjective {B : Mat ϱ} (hB : IsLU B) : Function.Surjective (subst B) := by
  intro y
  refine ⟨ofMat (B * (lam y)⁻¹), ?_⟩
  have hl : lam (ofMat (B * (lam y)⁻¹)) = B * (lam y)⁻¹ := lam_ofMat (hB.mul (isLU_lam y).inv)
  have hyu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_isLU (isLU_lam y))
  have hBu := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_isLU hB)
  rw [subst, hl, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hyu, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hBu, Matrix.mul_one, ofMat_lam]

section Deriv

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The derivative of `subst B` at `x`: `h ↦ −(Λ⁻¹ h Λ⁻¹ B)`. -/
def substDeriv (B : Mat ϱ) (x : Coord ϱ) : Coord ϱ →L[ℝ] Coord ϱ :=
  -LinearMap.toContinuousLinearMap (sand (lam x)⁻¹ ((lam x)⁻¹ * B))

theorem hasFDerivAt_subst {B : Mat ϱ} (hB : IsLU B) (x : Coord ϱ) :
    HasFDerivAt (subst B) (substDeriv B x) x := by
  have hu : IsUnit (lam x) := isUnit_of_isLU (isLU_lam x)
  have h1 : HasFDerivAt (fun y : Coord ϱ ↦ lam y)
      (LinearMap.toContinuousLinearMap (toMatₗ (ϱ := ϱ))) x := by
    have := (LinearMap.toContinuousLinearMap (toMatₗ (ϱ := ϱ))).hasFDerivAt (x := x)
    exact this.const_add 1
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  rw [hu.unit_spec] at h2
  have h3 := ((ContinuousLinearMap.mul ℝ (Mat ϱ)).flip B).hasFDerivAt.comp x (h2.comp x h1)
  have h4 := (LinearMap.toContinuousLinearMap (ofMatₗ (ϱ := ϱ))).hasFDerivAt.comp x h3
  have hinv : ((hu.unit⁻¹ : (Mat ϱ)ˣ) : Mat ϱ) = (lam x)⁻¹ := by
    rw [← Ring.inverse_unit, hu.unit_spec, Matrix.nonsing_inv_eq_ringInverse]
  rw [hinv] at h4
  have e1 : (⇑(LinearMap.toContinuousLinearMap (ofMatₗ (ϱ := ϱ))) ∘
      ⇑((ContinuousLinearMap.mul ℝ (Mat ϱ)).flip B) ∘ Ring.inverse ∘ lam) = subst B := by
    funext y; simp only [Function.comp, subst, Matrix.nonsing_inv_eq_ringInverse]; rfl
  rw [e1] at h4
  refine h4.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  have hQ : IsLow ((lam x)⁻¹ * B) := ((isLU_lam x).inv.mul hB).isLow
  change ofMat ((-((lam x)⁻¹ * toMat h * (lam x)⁻¹)) * B) =
    -(sand (lam x)⁻¹ ((lam x)⁻¹ * B) h)
  rw [sand_apply hQ]
  funext q
  simp [ofMat, Matrix.mul_assoc, Matrix.neg_mul]

end Deriv

theorem abs_det_substDeriv {B : Mat ϱ} (hB : IsLU B) (x : Coord ϱ) :
    |(substDeriv B x).det| = 1 := by
  have e : ((substDeriv B x : Coord ϱ →L[ℝ] Coord ϱ) : Coord ϱ →ₗ[ℝ] Coord ϱ) =
      (-1 : ℝ) • sand (lam x)⁻¹ ((lam x)⁻¹ * B) := by
    refine LinearMap.ext fun h => ?_; simp [substDeriv]
  rw [ContinuousLinearMap.det, e, LinearMap.det_smul,
    det_sand (isLU_lam x).inv ((isLU_lam x).inv.mul hB)]
  simp

theorem measurable_subst {B : Mat ϱ} (hB : IsLU B) : Measurable (subst B) :=
  (continuous_iff_continuousAt.2 fun x ↦
    (hasFDerivAt_subst hB x).continuousAt).measurable

/-- **Haar measure on `N⁻_ϱ`**: `Λ ↦ Λ⁻¹ B` (inversion followed by a right translation) preserves
Lebesgue measure in the strictly lower entries. -/
theorem map_subst {B : Mat ϱ} (hB : IsLU B) :
    Measure.map (subst B) (volume : Measure (Coord ϱ)) = volume := by
  have := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure (Coord ϱ)))
    (s := Set.univ) nullMeasurableSet_univ
    (fun x _ ↦ (hasFDerivAt_subst hB x).hasFDerivWithinAt) (subst_injective hB).injOn
  simp only [Measure.restrict_univ, Set.image_univ, (subst_surjective hB).range_eq,
    abs_det_substDeriv hB, ENNReal.ofReal_one] at this
  rwa [show (fun _ : Coord ϱ ↦ (1 : ENNReal)) = 1 from rfl, withDensity_one] at this

theorem measurePreserving_subst {B : Mat ϱ} (hB : IsLU B) :
    MeasurePreserving (subst B) (volume : Measure (Coord ϱ)) volume :=
  ⟨measurable_subst hB, map_subst hB⟩

/-! ### Gram–Schmidt and the chart -/

section GS

variable {p : ℕ} (A : Matrix (Fin ϱ) (Fin p) ℂ)

/-- Rows of `A` as vectors. -/
def rowVec (a : Fin ϱ) : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (A a)

/-- Gram–Schmidt rows `g_a` (`𝒜 = L_𝒜 G`). -/
def gsRow (a : Fin ϱ) : EuclideanSpace ℂ (Fin p) := gramSchmidt ℂ (rowVec A) a

/-- `d_a = |g_a|` (`rowGS`). -/
def rowGS (a : Fin ϱ) : ℝ := ‖gsRow A a‖

/-- The Gram–Schmidt factor `L_𝒜` (lower unitriangular). -/
def gsL : Mat ϱ := fun b a =>
  if a < b then inner ℂ (gsRow A a) (rowVec A b) / (‖gsRow A a‖ : ℂ) ^ 2
  else if a = b then 1 else 0

/-- `J(𝒜) = ∏_{a<b} d_a²`. -/
def shearJ : ℝ := ∏ q : SLIdx ϱ, rowGS A q.1.2 ^ 2

/-- `r(𝒜)² = ∑_a d_a²`. -/
def shearR2 : ℝ := ∑ a, rowGS A a ^ 2

/-- `q(Λ) = |Λ⁻¹ 𝒜|_F²`. -/
def shearQ (x : Coord ϱ) : ℝ := ∑ b, ∑ j, ‖((lam x)⁻¹ * A) b j‖ ^ 2

theorem isLU_gsL : IsLU (gsL A) := by
  intro b a hab
  by_cases h : a = b
  · subst h; simp [gsL]
  · simp [gsL, hab, h, Matrix.one_apply, Ne.symm h]

theorem rowVec_eq_sum (b : Fin ϱ) :
    rowVec A b = ∑ a, gsL A b a • gsRow A a := by
  have h := gramSchmidt_def'' ℂ (rowVec A) b
  have e : ∀ a, gsL A b a • gsRow A a =
      (if a < b then (inner ℂ (gsRow A a) (rowVec A b) / (‖gsRow A a‖ : ℂ) ^ 2) • gsRow A a
        else 0) + (if a = b then gsRow A a else 0) := by
    intro a
    by_cases h1 : a < b
    · simp [gsL, h1, h1.ne]
    · by_cases h2 : a = b
      · subst h2; simp [gsL]
      · simp [gsL, h1, h2]
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hI : (Finset.univ.filter fun a : Fin ϱ => a < b) = Finset.Iio b := by ext a; simp
  rw [← Finset.sum_filter, hI, add_comm]
  exact h

theorem gsRow_orth {a a' : Fin ϱ} (h : a ≠ a') : inner ℂ (gsRow A a) (gsRow A a') = 0 :=
  gramSchmidt_orthogonal ℂ _ h

theorem norm_sq_sum_smul_gsRow (c : Fin ϱ → ℂ) :
    ‖∑ a, c a • gsRow A a‖ ^ 2 = ∑ a, ‖c a‖ ^ 2 * rowGS A a ^ 2 := by
  have h1 : ((‖∑ a, c a • gsRow A a‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (∑ a, c a • gsRow A a) (∑ a, c a • gsRow A a) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : inner ℂ (∑ a, c a • gsRow A a) (∑ a, c a • gsRow A a) =
      ∑ a, ((‖c a‖ ^ 2 * rowGS A a ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, rowGS]
      push_cast
      rw [← Complex.mul_conj', ]
      ring_nf
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro a' _ h; rw [inner_smul_left, inner_smul_right, gsRow_orth A (Ne.symm h)]; simp
    · simp
  have := h1.trans h2
  push_cast at this ⊢
  exact_mod_cast this

/-- `𝒜 = L_𝒜 G` entrywise. -/
theorem A_eq_mul (b : Fin ϱ) (j : Fin p) :
    A b j = ∑ a, gsL A b a * (gsRow A a).ofLp j := by
  have := congrArg (fun v : EuclideanSpace ℂ (Fin p) => v.ofLp j) (rowVec_eq_sum A b)
  simpa [rowVec, WithLp.ofLp_sum] using this

theorem row_norm_sq (N : Mat ϱ) (b : Fin ϱ) :
    ∑ j, ‖(N * (Matrix.of fun a j => (gsRow A a).ofLp j)) b j‖ ^ 2 =
      ∑ a, ‖N b a‖ ^ 2 * rowGS A a ^ 2 := by
  rw [← norm_sq_sum_smul_gsRow A, EuclideanSpace.norm_sq_eq]
  congr 1; ext j
  simp [Matrix.mul_apply, WithLp.ofLp_sum]

end GS

/-! ### Splitting `|Λ G|_F²` -/

theorem sum_SL (F : SLIdx ϱ → ℝ) :
    ∑ b, ∑ a, (if h : a < b then F ⟨(b, a), h⟩ else 0) = ∑ q, F q := by
  rw [← Fintype.sum_prod_type' (f := fun b a => if h : a < b then F ⟨(b, a), h⟩ else 0)]
  rw [← Finset.sum_filter_of_ne (p := fun q : Fin ϱ × Fin ϱ => q.2 < q.1)
    (fun q _ hq => by by_contra hc; exact hq (dif_neg hc))]
  rw [Finset.sum_subtype (Finset.univ.filter fun q : Fin ϱ × Fin ϱ => q.2 < q.1)
    (p := fun q : Fin ϱ × Fin ϱ => q.2 < q.1) (by simp)]
  exact Finset.sum_congr rfl fun q _ => dif_pos q.2

theorem sum_norm_lam_sq (y : Coord ϱ) (c : Fin ϱ → ℝ) :
    ∑ b, ∑ a, ‖lam y b a‖ ^ 2 * c a = ∑ a, c a + ∑ q : SLIdx ϱ, ‖y q‖ ^ 2 * c q.1.2 := by
  have e : ∀ b a, ‖lam y b a‖ ^ 2 * c a = (if a = b then c a else 0) +
      (if h : a < b then ‖y ⟨(b, a), h⟩‖ ^ 2 * c a else 0) := by
    intro b a
    by_cases h1 : a < b
    · simp [lam, toMat, h1, h1.ne, Matrix.one_apply, h1.ne']
    · by_cases h2 : a = b
      · subst h2; simp [lam, toMat]
      · simp [lam, toMat, h1, h2, Matrix.one_apply, Ne.symm h2]
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [sum_SL (fun q => ‖y q‖ ^ 2 * c q.1.2)]

/-! ### Real coordinates and the diagonal scaling -/

/-- `ℂ^{SL} ≃ ℝ^{SL ⊕ SL}` (real and imaginary parts). -/
def realEquiv : Coord ϱ ≃ᵐ (SLIdx ϱ ⊕ SLIdx ϱ → ℝ) :=
  (MeasurableEquiv.piCongrRight fun _ => Complex.measurableEquivRealProd).trans
    ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (SLIdx ϱ)).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm)

theorem measurePreserving_realEquiv :
    MeasurePreserving (realEquiv (ϱ := ϱ)) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : SLIdx ϱ => Complex.measurableEquivRealProd)
      volume volume :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_real_prod)
  have h2 := volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (SLIdx ϱ)
  have h3 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : SLIdx ϱ ⊕ SLIdx ϱ => ℝ)
  exact h3.comp (h2.comp h1)

theorem sum_sq_realEquiv (y : Coord ϱ) (c : SLIdx ϱ → ℝ) :
    ∑ i, (Sum.elim c c i * realEquiv y i) ^ 2 = ∑ q, c q ^ 2 * ‖y q‖ ^ 2 := by
  rw [Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : realEquiv y (Sum.inl q) = (y q).re := rfl
  have e2 : realEquiv y (Sum.inr q) = (y q).im := rfl
  simp only [Sum.elim_inl, Sum.elim_inr, e1, e2, Complex.sq_norm, Complex.normSq_apply]
  ring

section Chart

variable {p : ℕ} (A : Matrix (Fin ϱ) (Fin p) ℂ)
  (hA : LinearIndependent ℂ (rowVec A))

include hA in
theorem rowGS_pos (a : Fin ϱ) : 0 < rowGS A a :=
  norm_pos_iff.2 (gramSchmidt_ne_zero a hA)

/-- The scaling weights `d_{a(q)}` on `SL ⊕ SL`. -/
def wts : SLIdx ϱ ⊕ SLIdx ϱ → ℝ := Sum.elim (fun q => rowGS A q.1.2) (fun q => rowGS A q.1.2)

/-- The diagonal scaling `η_{ba} = M_{ba} d_a` in real coordinates. -/
def scaleL : (SLIdx ϱ ⊕ SLIdx ϱ → ℝ) →ₗ[ℝ] (SLIdx ϱ ⊕ SLIdx ϱ → ℝ) :=
  Matrix.toLin' (Matrix.diagonal (wts A))

theorem det_scaleL : LinearMap.det (scaleL A) = shearJ A := by
  rw [scaleL, LinearMap.det_toLin', Matrix.det_diagonal, Fintype.prod_sum_type, shearJ,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp [wts, sq]

/-- **The chart of Lemma 3.0**: `Λ ↦ η = ((Λ⁻¹ L_𝒜)_{ba} d_a)_{a<b}` in `ℝ^{2m}`. -/
def shearPhi (x : Coord ϱ) : EuclideanSpace ℝ (SLIdx ϱ ⊕ SLIdx ϱ) :=
  WithLp.toLp 2 (scaleL A (realEquiv (subst (gsL A) x)))

theorem shearQ_eq (x : Coord ϱ) : shearQ A x = shearR2 A + ‖shearPhi A x‖ ^ 2 := by
  set Gm : Matrix (Fin ϱ) (Fin p) ℂ := Matrix.of fun a j => (gsRow A a).ofLp j
  have hAm : A = gsL A * Gm := by
    ext b j; rw [Matrix.mul_apply]; exact A_eq_mul A b j
  have h1 : (lam x)⁻¹ * A = lam (subst (gsL A) x) * Gm := by
    rw [show (lam x)⁻¹ * A = (lam x)⁻¹ * (gsL A * Gm) from by rw [← hAm], ← Matrix.mul_assoc,
      ← lam_subst (isLU_gsL A)]
  have h2 : shearQ A x = ∑ b, ∑ a, ‖lam (subst (gsL A) x) b a‖ ^ 2 * rowGS A a ^ 2 := by
    rw [shearQ, h1]
    exact Finset.sum_congr rfl fun b _ => row_norm_sq A _ b
  rw [h2, sum_norm_lam_sq, shearR2, EuclideanSpace.norm_sq_eq]
  congr 1
  have h3 := sum_sq_realEquiv (subst (gsL A) x) (fun q => rowGS A q.1.2)
  simp only [shearPhi, scaleL, Matrix.toLin'_apply, Matrix.mulVec_diagonal, PiLp.toLp_apply,
    Real.norm_eq_abs, sq_abs]
  rw [show (∑ i, (wts A i * realEquiv (subst (gsL A) x) i) ^ 2) = _ from h3]
  exact Finset.sum_congr rfl fun q _ => by ring

include hA in
theorem shearJ_pos : 0 < shearJ A :=
  Finset.prod_pos fun q _ => pow_pos (rowGS_pos A hA _) 2

include hA in
theorem map_shearPhi :
    Measure.map (shearPhi A) (volume : Measure (Coord ϱ)) =
      ENNReal.ofReal (shearJ A)⁻¹ • volume := by
  have hRS := measurePreserving_realEquiv.comp (measurePreserving_subst (isLU_gsL A))
  have hdet : LinearMap.det (scaleL A) ≠ 0 := by rw [det_scaleL]; exact (shearJ_pos A hA).ne'
  have hD : Measurable (scaleL A) :=
    (LinearMap.continuous_of_finiteDimensional (scaleL A)).measurable
  have hT := PiLp.volume_preserving_toLp (SLIdx ϱ ⊕ SLIdx ϱ)
  have e : shearPhi A = WithLp.toLp 2 ∘ scaleL A ∘ (realEquiv ∘ subst (gsL A)) := rfl
  rw [e, ← Measure.map_map hT.measurable (hD.comp hRS.measurable),
    ← Measure.map_map hD hRS.measurable, hRS.map_eq,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, Measure.map_smul, hT.map_eq,
    det_scaleL, abs_of_pos (inv_pos.2 (shearJ_pos A hA))]
  exact hT.measurable.aemeasurable

include hA in
/-- **Lemma 3.0's change of variables, proved**: Lebesgue (= Haar) measure on `N⁻_ϱ`, the
Gram–Schmidt factorisation `𝒜 = L_𝒜 G`, the substitution `M = Λ⁻¹L_𝒜` and the diagonal scaling
`η_{ba} = M_{ba}d_a` give a `ShearChart` with `J = ∏_{a<b} d_a²` and `r² = ∑_a d_a²`. -/
theorem shearChart :
    New.ShearPartition.ShearChart (volume : Measure (Coord ϱ))
      (EuclideanSpace ℝ (SLIdx ϱ ⊕ SLIdx ϱ)) (Fintype.card (SLIdx ϱ)) (shearQ A)
      (shearJ A) (shearR2 A) where
  finrank_eq := by rw [finrank_euclideanSpace, Fintype.card_sum, two_mul]
  J_pos := shearJ_pos A hA
  r2_nonneg := Finset.sum_nonneg fun a _ => sq_nonneg _
  exists_map := ⟨shearPhi A,
    (PiLp.volume_preserving_toLp _).measurable.comp
      ((LinearMap.continuous_of_finiteDimensional (scaleL A)).measurable.comp
        (realEquiv.measurable.comp (measurable_subst (isLU_gsL A)))),
    map_shearPhi A hA, shearQ_eq A⟩

theorem card_SLIdx_pos (hϱ : 2 ≤ ϱ) : 0 < Fintype.card (SLIdx ϱ) :=
  Fintype.card_pos_iff.2 ⟨⟨(⟨1, by omega⟩, ⟨0, by omega⟩), by simp [Fin.lt_def]⟩⟩

end Chart

/-! ### Lemma 3.3̂: the volume of the class set, and the box count -/

section Volume

variable {L : Type*} [MeasurableSpace L] {μ : Measure L} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ} {q : L → ℝ} {J r2 : ℝ}

/-- The class set `{Λ : q(Λ) ≤ R²}` of a chart has measure `≤ (πR²)^m / (m!·J)`. -/
theorem measure_sublevel_le (h : New.ShearPartition.ShearChart μ E m q J r2) (hm : 0 < m)
    {R : ℝ} (hR : 0 ≤ R) :
    μ {Λ | q Λ ≤ R ^ 2} ≤ ENNReal.ofReal ((Real.pi * R ^ 2) ^ m / (m.factorial * J)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h.finrank_eq]; omega)
  obtain ⟨φ, hφ, hmap, hq⟩ := h.exists_map
  have hsub : {Λ | q Λ ≤ R ^ 2} ⊆ φ ⁻¹' Metric.closedBall 0 R := by
    intro Λ hΛ
    simp only [Set.mem_setOf_eq] at hΛ
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖φ Λ‖ ^ 2 ≤ R ^ 2 := by have := hq Λ; nlinarith [h.r2_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) hR).1 h1
  calc μ {Λ | q Λ ≤ R ^ 2} ≤ μ (φ ⁻¹' Metric.closedBall 0 R) := measure_mono hsub
    _ = (μ.map φ) (Metric.closedBall 0 R) :=
        (Measure.map_apply hφ Metric.isClosed_closedBall.measurableSet).symm
    _ = ENNReal.ofReal ((Real.pi * R ^ 2) ^ m / (m.factorial * J)) := by
        rw [hmap, Measure.smul_apply, smul_eq_mul, InnerProductSpace.volume_closedBall,
          h.finrank_eq]
        have h1 : ((2 * m : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 1 := by push_cast; ring
        rw [h1, Real.Gamma_nat_eq_factorial, ← ENNReal.ofReal_pow hR,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (inv_nonneg.2 h.J_pos.le)]
        congr 1
        rw [pow_mul (√Real.pi), Real.sq_sqrt Real.pi_pos.le, mul_pow, ← pow_mul]
        have hJ := h.J_pos
        field_simp

/-- **Box count**: `#K · v ≤ μ S` for pairwise disjoint measurable boxes of measure `≥ v`
inside `S`. -/
theorem card_mul_le_measure {K : Type*} [Fintype K] {B : K → Set L}
    (hB : ∀ k, MeasurableSet (B k)) (hdisj : Pairwise (Function.onFun Disjoint B))
    {S : Set L} (hS : ∀ k, B k ⊆ S) {v : ENNReal} (hv : ∀ k, v ≤ μ (B k)) :
    (Fintype.card K : ENNReal) * v ≤ μ S := by
  calc (Fintype.card K : ENNReal) * v = ∑ _k : K, v := by simp
    _ ≤ ∑ k, μ (B k) := Finset.sum_le_sum fun k _ => hv k
    _ = μ (⋃ k, B k) := by rw [measure_iUnion hdisj hB, tsum_fintype]
    _ ≤ μ S := measure_mono (Set.iUnion_subset hS)

end Volume

section ClassSet

variable {p : ℕ} (A : Matrix (Fin ϱ) (Fin p) ℂ) (hA : LinearIndependent ℂ (rowVec A))

include hA in
/-- **Lemma 3.3̂ (class-set volume)**: `vol{Λ ∈ N⁻_ϱ : |Λ⁻¹𝒜|_F ≤ R₁} ≤ (πR₁²)^m/(m!·J(𝒜))`,
`J(𝒜) = ∏_{a<b} d_a²` (the paper has `∏_a a!` in place of `m!`, a weaker bound). -/
theorem volume_classes_le (hϱ : 2 ≤ ϱ) {R₁ : ℝ} (hR : 0 ≤ R₁) :
    volume {x : Coord ϱ | shearQ A x ≤ R₁ ^ 2} ≤
      ENNReal.ofReal ((Real.pi * R₁ ^ 2) ^ Fintype.card (SLIdx ϱ) /
        ((Fintype.card (SLIdx ϱ)).factorial * shearJ A)) :=
  measure_sublevel_le (shearChart A hA) (card_SLIdx_pos hϱ) hR

end ClassSet

/-! ### Lemma 1.2 (2): the tall block, by Schur complement -/

section TallBlock

open scoped ComplexOrder

theorem re_nonneg_of_nonneg {z : ℂ} (h : 0 ≤ z) : 0 ≤ z.re := (Complex.nonneg_iff.1 h).1

theorem im_eq_zero_of_nonneg {z : ℂ} (h : 0 ≤ z) : z.im = 0 := (Complex.nonneg_iff.1 h).2.symm

/-- `A *ᵥ (v, 0) = A_E *ᵥ v`. -/
theorem mulVec_snoc_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (v : Fin n → ℂ) :
    A *ᵥ (Fin.snoc v 0 : Fin (n + 1) → ℂ) = A.submatrix id Fin.castSucc *ᵥ v := by
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- **Lemma 1.2 (2) (tall block)**: `|det A|² ≤ det(A_EᴴA_E)·|a|²` for `A = [A_E, a]`
(base times height), proved by the Schur complement of `A_EᴴA_E` in `AᴴA`. -/
theorem normSq_det_le_tallBlock {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ‖A.det‖ ^ 2 ≤
      ((A.submatrix id Fin.castSucc)ᴴ * A.submatrix id Fin.castSucc).det.re *
        ∑ i, ‖A i (Fin.last n)‖ ^ 2 := by
  set AE := A.submatrix id Fin.castSucc with hAE
  set P := AEᴴ * AE with hP
  have hPsd : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self AE
  have hdet0 : 0 ≤ P.det := hPsd.det_nonneg
  by_cases hA : A.det = 0
  · rw [hA, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (re_nonneg_of_nonneg hdet0) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hinj : Function.Injective AE.mulVec := by
    intro v w hvw
    have h0 : A *ᵥ (Fin.snoc (v - w) 0 : Fin (n + 1) → ℂ) = 0 := by
      rw [mulVec_snoc_zero, Matrix.mulVec_sub, hvw, sub_self]
    have h1 := Matrix.eq_zero_of_mulVec_eq_zero hA h0
    funext j
    have := congrFun h1 (Fin.castSucc j)
    simp only [Fin.snoc_castSucc, Pi.sub_apply, Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  have hPd : P.PosDef := Matrix.PosDef.conjTranspose_mul_self AE hinj
  haveI : Invertible P := (hPd.isUnit).invertible
  -- the reindexed Gram matrix
  set G := Aᴴ * A with hG
  set e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  set G' := G.submatrix e e
  have h11 : G'.toBlocks₁₁ = P := by
    ext i j; simp [G', G, P, AE, e, Matrix.toBlocks₁₁, Matrix.mul_apply]; rfl
  set u : Fin n → ℂ := fun i => G' (Sum.inl i) (Sum.inr 0)
  have h12 : ∀ i, G'.toBlocks₁₂ i 0 = u i := fun i => rfl
  have h21 : ∀ j, G'.toBlocks₂₁ 0 j = star (u j) := by
    intro j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, u, G', Matrix.submatrix_apply, G]
    rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h22 : G'.toBlocks₂₂ 0 0 = ((∑ i, ‖A i (Fin.last n)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, G', Matrix.submatrix_apply, G,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : e (Sum.inr 0) = Fin.last n := Fin.ext (by simp [e])
    rw [he, Complex.star_def, Complex.conj_mul']
  have hschur : (G'.toBlocks₂₁ * ⅟P * G'.toBlocks₁₂) 0 0 = star u ⬝ᵥ (P⁻¹ *ᵥ u) := by
    simp only [Matrix.mul_apply, h12, h21, dotProduct, Matrix.mulVec, Pi.star_apply,
      Matrix.invOf_eq_nonsing_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hr : 0 ≤ (star u ⬝ᵥ (P⁻¹ *ᵥ u)).re :=
    re_nonneg_of_nonneg (hPsd.inv.dotProduct_mulVec_nonneg u)
  have hdetG : G.det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [hG, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hdetG' : G'.det = G.det := Matrix.det_submatrix_equiv_self e G
  have key : ((‖A.det‖ ^ 2 : ℝ) : ℂ) =
      P.det * (((∑ i, ‖A i (Fin.last n)‖ ^ 2 : ℝ) : ℂ) - star u ⬝ᵥ (P⁻¹ *ᵥ u)) := by
    rw [← hdetG, ← hdetG', ← Matrix.fromBlocks_toBlocks G', h11, Matrix.det_fromBlocks₁₁,
      Matrix.det_fin_one]
    congr 1
    rw [Matrix.sub_apply, h22, hschur]
  have hre := congrArg Complex.re key
  rw [Complex.ofReal_re, Complex.mul_re, im_eq_zero_of_nonneg hdet0, zero_mul, sub_zero,
    Complex.sub_re, Complex.ofReal_re] at hre
  rw [hre]
  exact mul_le_mul_of_nonneg_left (by linarith) (re_nonneg_of_nonneg hdet0)

end TallBlock

end New.ShearHaar
