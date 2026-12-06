module

import Aesop.BuiltinRules
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Strip.Lib.Analytic.ThetaTori.AppellHumbertData
import Strip.Lib.General.Groups.CongruenceSubgroups
import TauCeti.FieldTheory.Galois.Complex

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Matrix

namespace New.Strip34.Cover

/-- The skew-Hermitian matrix with real coordinates `y` (inverse of `skewCoords`). -/
def skewOf {n : ℕ} (y : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i < j then ⟨y (i, j), y (j, i)⟩ else if i = j then ⟨0, y (i, i)⟩
    else ⟨-y (j, i), y (i, j)⟩

lemma skewOf_conjTranspose {n : ℕ} (y : Fin n × Fin n → ℝ) : (skewOf y)ᴴ = -skewOf y := by
  ext i j
  simp only [conjTranspose_apply, Matrix.neg_apply]
  unfold skewOf
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt, h.ne', Complex.ext_iff]
  · simp [Complex.ext_iff]
  · simp [h, h.not_gt, h.ne', Complex.ext_iff]

/-- `Re (x̄ᵀ S x) = 0` for `S` skew-Hermitian. -/
lemma re_star_dot_skew {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) (hS : Sᴴ = -S) (x : Fin n → ℂ) :
    (star x ⬝ᵥ (S *ᵥ x)).re = 0 := by
  have h : star (star x ⬝ᵥ (S *ᵥ x)) = -(star x ⬝ᵥ (S *ᵥ x)) := by
    rw [← star_dotProduct, star_mulVec, ← dotProduct_mulVec, hS, neg_mulVec, dotProduct_neg]
  have := congrArg Complex.re h
  simp at this; linarith


/-- `det(1 + S)` with `S = skewOf y`, as a squared modulus. -/
def detW {n : ℕ} (y : Fin n × Fin n → ℝ) : ℝ := Complex.normSq (det (1 + skewOf y))

section Block

variable {n : ℕ} (Y : Fin (n + 1) × Fin (n + 1) → ℝ)

/-- The leading `n × n` block coordinates. -/
def lead : Fin n × Fin n → ℝ := fun p => Y (p.1.castSucc, p.2.castSucc)

/-- The last column `v`. -/
def lastCol : Fin n → ℂ := fun i => ⟨Y (i.castSucc, Fin.last n), Y (Fin.last n, i.castSucc)⟩

lemma castAdd_one_eq' (i : Fin n) : Fin.castAdd 1 i = i.castSucc := rfl

/-- The blocks. -/
def blkB : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => lastCol Y i
def blkC : Matrix (Fin 1) (Fin n) ℂ := Matrix.of fun _ j => -star (lastCol Y j)
def blkD : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 1 + ⟨0, Y (Fin.last n, Fin.last n)⟩

lemma one_add_skewOf_block :
    (1 + skewOf Y).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (1 + skewOf (lead Y)) (blkB Y) (blkC Y) (blkD Y) := by
  have hl : ∀ k : Fin 1, (finSumFinEquiv (Sum.inr k : Fin n ⊕ Fin 1)) = Fin.last n := by
    intro k; rw [Subsingleton.elim k 0]; rfl
  ext (i | i) (j | j)
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, fromBlocks_apply₁₁, Matrix.add_apply,
      castAdd_one_eq']
    rw [Matrix.one_apply, Matrix.one_apply]
    simp [skewOf, lead, Fin.castSucc_lt_castSucc_iff]
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, fromBlocks_apply₁₂, Matrix.add_apply, hl,
      castAdd_one_eq', blkB, of_apply]
    simp [Matrix.one_apply, skewOf, lastCol, Fin.castSucc_lt_last, (Fin.castSucc_lt_last i).ne]
  · simp only [submatrix_apply, finSumFinEquiv_apply_left, fromBlocks_apply₂₁, Matrix.add_apply, hl,
      castAdd_one_eq', blkC, of_apply]
    simp [Matrix.one_apply, skewOf, lastCol, Fin.castSucc_lt_last, (Fin.castSucc_lt_last j).ne',
      (Fin.castSucc_lt_last j).not_gt, Complex.ext_iff]
  · simp only [submatrix_apply, fromBlocks_apply₂₂, Matrix.add_apply, hl, blkD, of_apply]
    simp [skewOf]

/-- **The Schur step**: with `A = 1 + S′` and `v = A x`,
`|det(1 + S)|² = |det A|²·((1 + |x|²)² + (t − Im x̄ᵀS′x)²)`. -/
theorem detW_succ (x : Fin n → ℂ) (hA : det (1 + skewOf (lead Y)) ≠ 0)
    (hv : lastCol Y = (1 + skewOf (lead Y)) *ᵥ x) :
    detW Y = detW (lead Y) * ((1 + ∑ i, Complex.normSq (x i)) ^ 2 +
      (Y (Fin.last n, Fin.last n) - (star x ⬝ᵥ (skewOf (lead Y) *ᵥ x)).im) ^ 2) := by
  set A := 1 + skewOf (lead Y)
  set S' := skewOf (lead Y)
  haveI : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.2 hA)
  have hdet : det (1 + skewOf Y) = det A * (1 + ⟨0, Y (Fin.last n, Fin.last n)⟩ +
      star (lastCol Y) ⬝ᵥ (⅟A *ᵥ lastCol Y)) := by
    rw [← det_submatrix_equiv_self finSumFinEquiv, one_add_skewOf_block]
    erw [det_fromBlocks₁₁]
    congr 1
    rw [det_unique]
    simp only [sub_eq_add_neg, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, of_apply, blkB, blkC, blkD,
      dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, Pi.star_apply, neg_mul,
      Finset.sum_neg_distrib, neg_neg]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hx : ⅟A *ᵥ lastCol Y = x := by rw [hv, mulVec_mulVec, invOf_mul_self, one_mulVec]
  have hstar : star (lastCol Y) ⬝ᵥ x = star x ⬝ᵥ x - star x ⬝ᵥ (S' *ᵥ x) := by
    rw [hv, star_mulVec, ← dotProduct_mulVec]
    have : Aᴴ = 1 - S' := by
      simp only [A, S', conjTranspose_add, conjTranspose_one, skewOf_conjTranspose]; abel
    rw [this, sub_mulVec, one_mulVec, dotProduct_sub]
  have hre : (star x ⬝ᵥ (S' *ᵥ x)).re = 0 := re_star_dot_skew S' (skewOf_conjTranspose _) x
  have hxx : star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  unfold detW
  rw [hdet, Complex.normSq_mul, hx, hstar, hxx]
  congr 1
  rw [Complex.normSq_apply]
  simp [hre]
  ring

end Block

theorem one_le_detW : ∀ {n : ℕ} (y : Fin n × Fin n → ℝ), 1 ≤ detW y
  | 0, y => by simp [detW]
  | n + 1, Y => by
    have h1 := one_le_detW (lead Y)
    have hA : det (1 + skewOf (lead Y)) ≠ 0 := by
      intro h; simp [detW, h] at h1; linarith
    have hu : IsUnit (1 + skewOf (lead Y)) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA)
    rw [detW_succ Y ((1 + skewOf (lead Y))⁻¹ *ᵥ lastCol Y) hA (by
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec])]
    have hs : 0 ≤ ∑ i, Complex.normSq (((1 + skewOf (lead Y))⁻¹ *ᵥ lastCol Y) i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    nlinarith [sq_nonneg (Y (Fin.last n, Fin.last n) -
      (star ((1 + skewOf (lead Y))⁻¹ *ᵥ lastCol Y) ⬝ᵥ
        (skewOf (lead Y) *ᵥ ((1 + skewOf (lead Y))⁻¹ *ᵥ lastCol Y))).im)]

lemma detW_ne_zero {n : ℕ} (y : Fin n × Fin n → ℝ) : det (1 + skewOf y) ≠ 0 := by
  intro h; have := one_le_detW y; simp [detW, h] at this; linarith

/-! ### Coordinates -/

section Coords

variable (n : ℕ)

/-- The split index type: the leading block, the last column (real and imaginary parts), the corner. -/
abbrev Idx : Type := (Fin n × Fin n) ⊕ ((Fin n ⊕ Fin n) ⊕ Fin 1)

def idxF : Idx n → Fin (n + 1) × Fin (n + 1)
  | .inl p => (p.1.castSucc, p.2.castSucc)
  | .inr (.inl (.inl i)) => (i.castSucc, Fin.last n)
  | .inr (.inl (.inr i)) => (Fin.last n, i.castSucc)
  | .inr (.inr _) => (Fin.last n, Fin.last n)

lemma idxF_injective : Function.Injective (idxF n) := by
  rintro (⟨i, j⟩ | (i | i) | i) (⟨k, l⟩ | (k | k) | k) h <;>
    simp [idxF, Prod.ext_iff, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact Subsingleton.elim _ _

def idxE : Idx n ≃ Fin (n + 1) × Fin (n + 1) :=
  Equiv.ofBijective (idxF n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨idxF_injective n, by simp [Fintype.card_sum]; ring⟩)

/-- The coordinates `(a, u, w)` reassembled. -/
def joinY (a : Fin n × Fin n → ℝ) (u : Fin n ⊕ Fin n → ℝ) (w : Fin 1 → ℝ) :
    Fin (n + 1) × Fin (n + 1) → ℝ :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (idxE n)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Idx n => ℝ)).symm
      (a, (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n ⊕ Fin n) ⊕ Fin 1 => ℝ)).symm (u, w)))

variable {n}

lemma joinY_idxE (a : Fin n × Fin n → ℝ) (u : Fin n ⊕ Fin n → ℝ) (w : Fin 1 → ℝ) (k : Idx n) :
    joinY n a u w (idxE n k) =
      Sum.elim a (Sum.elim u w) k := by
  unfold joinY
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rcases k with k | k | k <;> rfl

/-- The complex vector of `u`. -/
def cplx (u : Fin n ⊕ Fin n → ℝ) : Fin n → ℂ := fun i => ⟨u (.inl i), u (.inr i)⟩

lemma lead_joinY (a : Fin n × Fin n → ℝ) (u : Fin n ⊕ Fin n → ℝ) (w : Fin 1 → ℝ) :
    lead (joinY n a u w) = a := by
  funext p; exact joinY_idxE a u w (.inl p)

lemma lastCol_joinY (a : Fin n × Fin n → ℝ) (u : Fin n ⊕ Fin n → ℝ) (w : Fin 1 → ℝ) :
    lastCol (joinY n a u w) = cplx u := by
  funext i
  simp only [lastCol, cplx]
  rw [show (i.castSucc, Fin.last n) = idxE n (.inr (.inl (.inl i))) from rfl,
    show (Fin.last n, i.castSucc) = idxE n (.inr (.inl (.inr i))) from rfl, joinY_idxE, joinY_idxE]
  rfl

lemma corner_joinY (a : Fin n × Fin n → ℝ) (u : Fin n ⊕ Fin n → ℝ) (w : Fin 1 → ℝ) :
    joinY n a u w (Fin.last n, Fin.last n) = w 0 :=
  joinY_idxE a u w (.inr (.inr 0))

/-- `∫⁻ over Fin (n+1)² = ∫⁻ a ∫⁻ u ∫⁻ w` (an upper bound suffices). -/
lemma lintegral_split_le (Φ : (Fin (n + 1) × Fin (n + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ y, Φ y ≤ ∫⁻ a, ∫⁻ u, ∫⁻ w, Φ (joinY n a u w) := by
  have e1 := volume_measurePreserving_piCongrLeft (fun _ => ℝ) (idxE n)
  rw [← e1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have e2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Idx n => ℝ)
  rw [← e2.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod_le _).trans (lintegral_mono fun a => ?_)
  have e3 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : (Fin n ⊕ Fin n) ⊕ Fin 1 => ℝ)
  rw [← e3.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  exact lintegral_prod_le _

end Coords

/-! ### The change of variables `v = A x` -/

section Change

variable {n : ℕ}

/-- `ℝ^{2n} ≅ ℂ^n`. -/
def cplxEquiv : (Fin n ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℂ) where
  toFun := cplx
  invFun v := Sum.elim (fun i => (v i).re) (fun i => (v i).im)
  map_add' u u' := by funext i; simp [cplx, Complex.ext_iff]
  map_smul' c u := by funext i; simp [cplx, Complex.ext_iff]
  left_inv u := by funext j; rcases j with j | j <;> rfl
  right_inv v := by funext i; rfl

/-- `u ↦ A u` in real coordinates. -/
def mulEquiv (A : Matrix (Fin n) (Fin n) ℂ) [Invertible A] :
    (Fin n ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  (cplxEquiv.trans ((Matrix.toLinearEquiv' A ‹_›).restrictScalars ℝ)).trans cplxEquiv.symm

lemma cplx_mulEquiv (A : Matrix (Fin n) (Fin n) ℂ) [Invertible A] (u : Fin n ⊕ Fin n → ℝ) :
    cplx (mulEquiv A u) = A *ᵥ cplx u := by
  have : cplx (mulEquiv A u) = cplxEquiv (mulEquiv A u) := rfl
  rw [this]; simp [mulEquiv, Matrix.toLinearEquiv'_apply]; rfl

lemma det_mulEquiv (A : Matrix (Fin n) (Fin n) ℂ) [Invertible A] :
    LinearMap.det (mulEquiv A).toLinearMap =
      Complex.normSq (det A) := by
  have h : (mulEquiv A).toLinearMap =
      ((cplxEquiv.symm : (Fin n → ℂ) ≃ₗ[ℝ] _) : _ →ₗ[ℝ] _) ∘ₗ
        ((Matrix.toLin' A).restrictScalars ℝ) ∘ₗ
          ((cplxEquiv.symm.symm : (Fin n ⊕ Fin n → ℝ) ≃ₗ[ℝ] _) : _ →ₗ[ℝ] _) := by
    ext u : 1; rfl
  rw [h, LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin',
    Algebra.norm_complex_apply]

lemma lintegral_mulEquiv (A : Matrix (Fin n) (Fin n) ℂ) [Invertible A]
    (Ψ : (Fin n ⊕ Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ u, Ψ u = ENNReal.ofReal (Complex.normSq (det A)) * ∫⁻ u, Ψ (mulEquiv A u) := by
  set L := mulEquiv A
  have hd : 0 < Complex.normSq (det A) :=
    Complex.normSq_pos.2 (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det A).1 (isUnit_of_invertible A)))
  have hL : LinearMap.det L.toLinearMap ≠ 0 := by rw [det_mulEquiv]; exact hd.ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n ⊕ Fin n → ℝ)) hL
  set e : (Fin n ⊕ Fin n → ℝ) ≃ᵐ (Fin n ⊕ Fin n → ℝ) :=
    L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : ∀ u, e u = L u := fun u => rfl
  have h1 : ∫⁻ u, Ψ (L u) = ENNReal.ofReal |(Complex.normSq (det A))⁻¹| * ∫⁻ u, Ψ u := by
    simp_rw [← he]
    rw [← lintegral_map_equiv Ψ e]
    have : Measure.map (⇑e) volume = Measure.map (⇑L.toLinearMap) volume := rfl
    rw [this, hmap, det_mulEquiv, lintegral_smul_measure]; rfl
  rw [h1, abs_of_pos (inv_pos.2 hd), ← mul_assoc, ← ENNReal.ofReal_mul hd.le, mul_inv_cancel₀ hd.ne',
    ENNReal.ofReal_one, one_mul]

end Change

/-! ### The two elementary integrals -/

lemma lintegral_fin1_le (c m : ℝ) (hc : 0 ≤ c) :
    ∫⁻ w : Fin 1 → ℝ, ENNReal.ofReal (c * (1 + (w 0 - m) ^ 2)⁻¹) = ENNReal.ofReal (c * Real.pi) := by
  have e := volume_preserving_funUnique (Fin 1) ℝ
  have h := e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun t => ENNReal.ofReal (c * (1 + (t - m) ^ 2)⁻¹))
  simp only [MeasurableEquiv.funUnique_apply] at h
  rw [show (default : Fin 1) = 0 from rfl] at h
  refine h.trans ?_
  have h2 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t => ENNReal.ofReal (c * (1 + t ^ 2)⁻¹)) (-m)
  simp only [← sub_eq_add_neg] at h2
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal (integrable_inv_one_add_sq.const_mul c)
    (Filter.Eventually.of_forall fun t => by positivity), integral_const_mul,
    integral_univ_inv_one_add_sq]

lemma lintegral_prod_inv_le {ι : Type*} [Fintype ι] (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ u : ι → ℝ, ENNReal.ofReal (c * ∏ j, (1 + u j ^ 2)⁻¹) =
      ENNReal.ofReal (c * Real.pi ^ Fintype.card ι) := by
  have hint : Integrable fun u : ι → ℝ => ∏ j, (1 + u j ^ 2)⁻¹ := by
    have := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun _ x => (1 + x ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq
    simpa [volume_pi] using this
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul c)
    (Filter.Eventually.of_forall fun u => by positivity), integral_const_mul,
    integral_fintype_prod_volume_eq_pow (fun x : ℝ => (1 + x ^ 2)⁻¹), integral_univ_inv_one_add_sq]

/-! ### The induction -/

/-- The pointwise bound after the change of variables. -/
lemma detW_joinY_bound {n K : ℕ} (hK : n + 1 ≤ K) (a : Fin n × Fin n → ℝ)
    [Invertible (1 + skewOf a)] (u : Fin n ⊕ Fin n → ℝ) (w : Fin 1 → ℝ) :
    (detW (joinY n a (mulEquiv (1 + skewOf a) u) w))⁻¹ ^ K ≤
      ((detW a)⁻¹ ^ K * ∏ j, (1 + u j ^ 2)⁻¹) *
        (1 + (w 0 - (star (cplx u) ⬝ᵥ (skewOf a *ᵥ cplx u)).im) ^ 2)⁻¹ := by
  set Y := joinY n a (mulEquiv (1 + skewOf a) u) w
  have hl : lead Y = a := lead_joinY _ _ _
  have hA : det (1 + skewOf (lead Y)) ≠ 0 := hl ▸ detW_ne_zero a
  have hv : lastCol Y = (1 + skewOf (lead Y)) *ᵥ cplx u := by
    rw [lastCol_joinY, cplx_mulEquiv, hl]
  have hY := detW_succ Y (cplx u) hA hv
  have hc : Y (Fin.last n, Fin.last n) = w 0 := corner_joinY _ _ _
  rw [hl, hc] at hY
  set m := (star (cplx u) ⬝ᵥ (skewOf a *ᵥ cplx u)).im
  set σ := ∑ i, Complex.normSq (cplx u i)
  have hσ : σ = ∑ j, u j ^ 2 := by
    simp only [σ, cplx, Complex.normSq_mk, Fintype.sum_sum_type]
    rw [← Finset.sum_add_distrib]; congr 1; funext i; ring
  have hσ0 : 0 ≤ σ := hσ ▸ Finset.sum_nonneg fun j _ => sq_nonneg _
  set d := detW a
  have hd : 1 ≤ d := one_le_detW a
  set g := (1 + σ) ^ 2 + (w 0 - m) ^ 2
  have hP : ∏ j, (1 + u j ^ 2) ≤ (1 + σ) ^ (n + n) := by
    calc ∏ j, (1 + u j ^ 2) ≤ ∏ _j : Fin n ⊕ Fin n, (1 + σ) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
            rw [hσ]; gcongr
            exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ j)
      _ = (1 + σ) ^ (n + n) := by simp
  have hP0 : 0 < ∏ j, (1 + u j ^ 2) := Finset.prod_pos fun j _ => by positivity
  have hg1 : 1 + (w 0 - m) ^ 2 ≤ g := by simp only [g]; nlinarith
  have hg2 : (1 + σ) ^ 2 ≤ g := by simp only [g]; nlinarith [sq_nonneg (w 0 - m)]
  have hgK : (1 + (w 0 - m) ^ 2) * ∏ j, (1 + u j ^ 2) ≤ g ^ K := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have hg0 : 0 ≤ g := by linarith [sq_nonneg (w 0 - m)]
    rw [pow_succ g K', mul_comm (1 + (w 0 - m) ^ 2)]
    refine mul_le_mul ?_ hg1 (by positivity) (pow_nonneg hg0 _)
    calc ∏ j, (1 + u j ^ 2) ≤ (1 + σ) ^ (n + n) := hP
      _ ≤ (1 + σ) ^ (2 * K') := pow_le_pow_right₀ (by linarith) (by omega)
      _ = ((1 + σ) ^ 2) ^ K' := by rw [pow_mul]
      _ ≤ g ^ K' := pow_le_pow_left₀ (by positivity) hg2 K'
  rw [hY]
  have hpos : 0 < (1 + (w 0 - m) ^ 2) * ∏ j, (1 + u j ^ 2) := by positivity
  have hd0 : 0 < d := by linarith
  rw [Finset.prod_inv_distrib, mul_inv, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_pow, ← mul_inv]
  exact inv_anti₀ (by rw [mul_comm]; exact hpos) (by rw [mul_comm]; exact hgK)

theorem lintegral_detW_le : ∀ (n K : ℕ), n ≤ K →
    ∫⁻ y : Fin n × Fin n → ℝ, ENNReal.ofReal ((detW y)⁻¹ ^ K) ≤
      ENNReal.ofReal (Real.pi ^ (n ^ 2))
  | 0, K, _ => by
    have h1 : ∀ y : Fin 0 × Fin 0 → ℝ, detW y = 1 := fun y => by simp [detW]
    simp only [h1, inv_one, one_pow, ENNReal.ofReal_one, lintegral_const, one_mul, pow_two,
      mul_zero, pow_zero]
    rw [MeasureTheory.volume_pi, Measure.pi_of_empty (x := fun _ => 0)]; simp
  | n + 1, K, hK => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have IH := lintegral_detW_le n K' (by omega)
    refine (lintegral_split_le _).trans ?_
    have hstep : ∀ a : Fin n × Fin n → ℝ,
        ∫⁻ u : Fin n ⊕ Fin n → ℝ, ∫⁻ w : Fin 1 → ℝ, ENNReal.ofReal ((detW (joinY n a u w))⁻¹ ^ (K' + 1)) ≤
          ENNReal.ofReal (Real.pi ^ (2 * n + 1)) * ENNReal.ofReal ((detW a)⁻¹ ^ K') := by
      intro a
      have : Invertible (1 + skewOf a) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (detW_ne_zero a))
      have hd : 1 ≤ detW a := one_le_detW a
      have hd0 : 0 < detW a := by linarith
      rw [lintegral_mulEquiv (1 + skewOf a)]
      have hdet : Complex.normSq (det (1 + skewOf a)) = detW a := rfl
      rw [hdet]
      calc ENNReal.ofReal (detW a) * ∫⁻ u : Fin n ⊕ Fin n → ℝ, ∫⁻ w : Fin 1 → ℝ,
            ENNReal.ofReal ((detW (joinY n a (mulEquiv (1 + skewOf a) u) w))⁻¹ ^ (K' + 1))
          ≤ ENNReal.ofReal (detW a) * ∫⁻ u : Fin n ⊕ Fin n → ℝ, ENNReal.ofReal
              (((detW a)⁻¹ ^ (K' + 1) * ∏ j, (1 + u j ^ 2)⁻¹) * Real.pi) := by
            gcongr with u
            rw [← lintegral_fin1_le _ _ (by positivity)]
            exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal
              (detW_joinY_bound (n := n) (K := K' + 1) (by omega) a u w)
        _ = ENNReal.ofReal (detW a) * ∫⁻ u : Fin n ⊕ Fin n → ℝ, ENNReal.ofReal
              (((detW a)⁻¹ ^ (K' + 1) * Real.pi) * ∏ j, (1 + u j ^ 2)⁻¹) := by
            congr 1; refine lintegral_congr fun u => ?_; congr 1; ring
        _ = ENNReal.ofReal (detW a) * ENNReal.ofReal
              (((detW a)⁻¹ ^ (K' + 1) * Real.pi) * Real.pi ^ (n + n)) := by
            rw [lintegral_prod_inv_le _ (by positivity)]; simp
        _ = ENNReal.ofReal (Real.pi ^ (2 * n + 1)) * ENNReal.ofReal ((detW a)⁻¹ ^ K') := by
            rw [← ENNReal.ofReal_mul hd0.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h := mul_inv_cancel₀ hd0.ne'
            rw [pow_succ]
            linear_combination ((detW a)⁻¹ ^ K' * Real.pi * Real.pi ^ (n + n)) * h
    calc ∫⁻ a, ∫⁻ u : Fin n ⊕ Fin n → ℝ, ∫⁻ w : Fin 1 → ℝ, ENNReal.ofReal ((detW (joinY n a u w))⁻¹ ^ (K' + 1))
        ≤ ∫⁻ a, ENNReal.ofReal (Real.pi ^ (2 * n + 1)) * ENNReal.ofReal ((detW a)⁻¹ ^ K') :=
          lintegral_mono hstep
      _ = ENNReal.ofReal (Real.pi ^ (2 * n + 1)) * ∫⁻ a, ENNReal.ofReal ((detW a)⁻¹ ^ K') :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.pi ^ (2 * n + 1)) * ENNReal.ofReal (Real.pi ^ (n ^ 2)) := by gcongr
      _ = ENNReal.ofReal (Real.pi ^ ((n + 1) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← pow_add]; congr 2; ring

lemma continuous_skewOf {n : ℕ} : Continuous (skewOf (n := n)) := by
  have hmk : ∀ f g : (Fin n × Fin n → ℝ) → ℝ, Continuous f → Continuous g →
      Continuous fun y => (⟨f y, g y⟩ : ℂ) := fun f g hf hg => by
    simp_rw [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [skewOf]
  split_ifs
  · exact hmk _ _ (continuous_apply _) (continuous_apply _)
  · exact hmk _ _ continuous_const (continuous_apply _)
  · exact hmk _ _ (continuous_apply _).neg (continuous_apply _)

lemma continuous_detW {n : ℕ} : Continuous (detW (n := n)) :=
  Complex.continuous_normSq.comp (continuous_const.add continuous_skewOf).matrix_det

/-- **The S-cell volume bound** (route (c), Schur-complement change of variables `v = (1 + S′)x`,
no eigenvalue decomposition): for `𝒟 ≥ 1`,
`vol{y ∈ ℝ^{n²} : |det(1 + S(y))|² ≤ 𝒟} ≤ π^{n²}·𝒟^n`, where `S(y) = skewOf y` is the
skew-Hermitian matrix with real coordinates `y` (and `|det(1 + S)|² = det(1 + SᴴS)`). -/
theorem volume_detW_le (n : ℕ) (Dd : ℝ) (hD : 1 ≤ Dd) :
    volume {y : Fin n × Fin n → ℝ | detW y ≤ Dd} ≤
      ENNReal.ofReal (Real.pi ^ (n ^ 2) * Dd ^ n) := by
  set K := n
  have hD0 : 0 < Dd := by linarith
  calc volume {y : Fin n × Fin n → ℝ | detW y ≤ Dd}
      = ∫⁻ y, Set.indicator {y : Fin n × Fin n → ℝ | detW y ≤ Dd} 1 y := by
        rw [lintegral_indicator_one (measurableSet_le continuous_detW.measurable measurable_const)]
    _ ≤ ∫⁻ y, ENNReal.ofReal (Dd ^ K) * ENNReal.ofReal ((detW y)⁻¹ ^ K) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : detW y ≤ Dd
        · rw [Set.indicator_of_mem hy, Pi.one_apply, ← ENNReal.ofReal_mul (by positivity),
            ENNReal.one_le_ofReal, ← mul_pow]
          have h1 := one_le_detW y
          exact one_le_pow₀ (by rw [← div_eq_mul_inv, one_le_div (by linarith)]; exact hy)
        · rw [Set.indicator_of_notMem hy]; exact bot_le
    _ = ENNReal.ofReal (Dd ^ K) * ∫⁻ y, ENNReal.ofReal ((detW y)⁻¹ ^ K) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Dd ^ K) * ENNReal.ofReal (Real.pi ^ (n ^ 2)) := by
        gcongr; exact lintegral_detW_le n K (by omega)
    _ = ENNReal.ofReal (Real.pi ^ (n ^ 2) * Dd ^ K) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]

end New.Strip34.Cover
