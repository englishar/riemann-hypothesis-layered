module

public import Strip.New.Strip.LoewnerNet
public import Strip.New.Strip.Cover.ClassBoxes

set_option autoImplicit false

/-! # Refining a factor-2 Löwner piece to ratio `1 + ε`

Generic matrix facts for the η-net: inside a piece `½N ≤ Pp ≤ 2N` of the factor-2 net,
the normalised matrix `M = SPpSᴴ` (`S = (N^{1/2})⁻¹`) lies in `[½, 2]`; a grid of mesh `δ` on the
real coordinates of `M` gives `Pp ≤ (1 + 2√2·m·δ)Pp′` for two points of one grid cell.

* `herm_le_frob`: a Hermitian `H` satisfies `H ≤ ‖H‖_F·1`.
* `normCoords`, `frobSq_sub_le_of_cubeIdx_eq`, `eNorm'_normCoords_le`.
* **`le_of_conj_close`**: if `½N ≤ Pp′`, `‖SPpSᴴ − SPp′Sᴴ‖_F ≤ ε`, then `Pp ≤ (1 + 2ε)Pp′`.
-/

@[expose] public section

noncomputable section

open Matrix
open Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace New.RealPlace

variable {m : ℕ}

/-- `∑|H_ij|²`. -/
def frobS (H : Matrix (Fin m) (Fin m) ℂ) : ℝ := ∑ i, ∑ j, ‖H i j‖ ^ 2

lemma frobS_nonneg (H : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ frobS H := by unfold frobS; positivity

/-- **A Hermitian matrix is at most its Frobenius norm**: `H ≤ √(∑|H_ij|²)·1`. -/
lemma herm_le_frob {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) :
    H ≤ ((√(frobS H) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_real_smul_one _).sub hH, fun x ↦ ?_⟩
  rw [sub_mulVec, dotProduct_sub, qf_smul_one]
  -- `star x ⬝ᵥ H x` is real and bounded by `‖x‖‖Hx‖`.
  have hreal : star x ⬝ᵥ (H *ᵥ x) = (((star x ⬝ᵥ (H *ᵥ x)).re : ℝ) : ℂ) := by
    have h1 : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := hH.star_dotProduct_mulVec_comm x x
    exact (Complex.conj_eq_iff_re.1 h1).symm
  rw [hreal, ← Complex.ofReal_sub, Complex.zero_le_real]
  have hin : star x ⬝ᵥ (H *ᵥ x) = ⟪WithLp.toLp 2 x, WithLp.toLp 2 (H *ᵥ x)⟫_ℂ := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x) (WithLp.toLp 2 (H *ᵥ x))
  rw [← hin] at hcs
  have hre := Complex.re_le_norm (star x ⬝ᵥ (H *ᵥ x))
  have hF := norm_mulVec_le_frobenius H x
  have hF' : ‖WithLp.toLp 2 (H *ᵥ x)‖ ≤ √(frobS H) * ‖WithLp.toLp 2 x‖ := by
    have h0 : 0 ≤ √(frobS H) * ‖WithLp.toLp 2 x‖ := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (frobS_nonneg H)]; exact hF
  have := mul_le_mul_of_nonneg_left hF' (norm_nonneg (WithLp.toLp 2 x))
  nlinarith [norm_nonneg (WithLp.toLp 2 x)]

/-- The real coordinates `(i, j, b) ↦ Re/Im M_ij` of a matrix. -/
def normCoords (M : Matrix (Fin m) (Fin m) ℂ) : Fin m × Fin m × Bool → ℝ :=
  fun p ↦ if p.2.2 then (M p.1 p.2.1).re else (M p.1 p.2.1).im

lemma eNorm'_normCoords_sq (M : Matrix (Fin m) (Fin m) ℂ) :
    New.ShearHaar.eNorm' (normCoords M) ^ 2 = frobS M := by
  rw [New.ShearHaar.eNorm'_sq, Fintype.sum_prod_type, frobS]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [normCoords, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [← Complex.sq_norm_sub_sq_re, Complex.sq_norm]; ring_nf

lemma abs_sub_lt_of_floor_eq {δ a a' : ℝ} (hδ : 0 < δ) (h : ⌊a / δ⌋ = ⌊a' / δ⌋) : |a - a'| < δ := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
  exact this

/-- **Same grid cell ⇒ close in Frobenius**: `∑|M_ij − M′_ij|² ≤ 2m²δ²`. -/
lemma frobS_sub_le_of_cubeIdx_eq {δ : ℝ} (hδ : 0 < δ) {M M' : Matrix (Fin m) (Fin m) ℂ}
    (h : New.ShearHaar.cubeIdx δ (normCoords M) = New.ShearHaar.cubeIdx δ (normCoords M')) :
    frobS (M - M') ≤ 2 * m ^ 2 * δ ^ 2 := by
  have hc : ∀ p, |normCoords M p - normCoords M' p| < δ := fun p ↦
    abs_sub_lt_of_floor_eq hδ (congrFun h p)
  have hij : ∀ i j, ‖(M - M') i j‖ ^ 2 ≤ 2 * δ ^ 2 := by
    intro i j
    have h1 := hc (i, j, true)
    have h2 := hc (i, j, false)
    simp only [normCoords, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    rw [Matrix.sub_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    have a1 := (sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2)
    have a2 := (sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2)
    nlinarith
  calc frobS (M - M') ≤ ∑ _i : Fin m, ∑ _j : Fin m, 2 * δ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
    _ = 2 * m ^ 2 * δ ^ 2 := by simp; ring

/-- **The refinement step**: with `R = N^{1/2}`, `S = R⁻¹` (`N ≥ 1`), if `½N ≤ Pp′` and the
normalised matrices `SPpSᴴ`, `SPp′Sᴴ` are `ε`-close in Frobenius, then `Pp ≤ (1 + 2ε)Pp′`. -/
theorem le_of_conj_close {N Pp Pq : Matrix (Fin m) (Fin m) ℂ} (hN : 1 ≤ N)
    (hPp : Pp.IsHermitian) (hPq : Pq.IsHermitian)
    (hlow : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • N ≤ Pq) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : frobS ((CFC.sqrt N)⁻¹ * Pp * ((CFC.sqrt N)⁻¹)ᴴ -
      (CFC.sqrt N)⁻¹ * Pq * ((CFC.sqrt N)⁻¹)ᴴ) ≤ ε ^ 2) :
    Pp ≤ (((1 + 2 * ε : ℝ)) : ℂ) • Pq := by
  set R := CFC.sqrt N
  have hN0 : 0 ≤ N := le_trans (by rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one) hN
  have hRR : R * R = N := CFC.sqrt_mul_sqrt_self N hN0
  have hRh : Rᴴ = R := (CFC.sqrt_nonneg N).isSelfAdjoint
  have hNd : IsUnit N.det := by
    have hpd : N.PosDef := by
      have h1 : (N - 1).PosSemidef := (Matrix.le_iff).1 hN
      have : N = 1 + (N - 1) := by abel
      rw [this]; exact PosDef.one.add_posSemidef h1
    exact isUnit_iff_ne_zero.2 hpd.det_pos.ne'
  have hRd : IsUnit R.det := by
    rw [← hRR, det_mul] at hNd; exact isUnit_of_mul_isUnit_left hNd
  set S := R⁻¹
  have hSh : Sᴴ = S := by rw [conjTranspose_nonsing_inv, hRh]
  have hSR : S * R = 1 := nonsing_inv_mul R hRd
  have hRS : R * S = 1 := mul_nonsing_inv R hRd
  have hSNS : S * N * Sᴴ = 1 := by
    rw [hSh, ← hRR, ← Matrix.mul_assoc, hSR, Matrix.one_mul, hRS]
  set M := S * Pp * Sᴴ
  set M' := S * Pq * Sᴴ
  have hHerm : (M - M').IsHermitian := by
    refine IsHermitian.sub ?_ ?_
    · simp only [M, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hPp.eq,
        Matrix.mul_assoc]
    · simp only [M', IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hPq.eq,
        Matrix.mul_assoc]
  have h1 : M - M' ≤ ((ε : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    refine (herm_le_frob hHerm).trans (real_smul_le_real_smul (by
      rw [Matrix.le_iff, sub_zero]; exact PosSemidef.one) ?_)
    rw [show ε = √(ε ^ 2) from (Real.sqrt_sq hε).symm]
    exact Real.sqrt_le_sqrt hclose
  have h2 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ M' := by
    have := conj_le_conj hlow S
    rwa [Matrix.mul_smul, Matrix.smul_mul, hSNS] at this
  have h3 : M ≤ (((1 + 2 * ε : ℝ)) : ℂ) • M' := by
    have h4 : ((ε : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ≤ ((2 * ε : ℝ) : ℂ) • M' := by
      have := smul_le_smul_real h2 (by linarith : (0 : ℝ) ≤ 2 * ε)
      rwa [smul_smul_real, show 2 * ε * 2⁻¹ = ε by ring] at this
    have e : (((1 + 2 * ε : ℝ)) : ℂ) • M' = M' + ((2 * ε : ℝ) : ℂ) • M' := by
      rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul]
    rw [e]
    have := add_le_add_left (h1.trans h4) M'
    simpa [sub_add_cancel, add_comm] using this
  have h5 := conj_le_conj h3 R
  have eM : R * M * Rᴴ = Pp := by
    simp only [M, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R S, hRS, Matrix.one_mul, hSh, hRh, hSR, Matrix.mul_one]
  have eM' : R * M' * Rᴴ = Pq := by
    simp only [M', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R S, hRS, Matrix.one_mul, hSh, hRh, hSR, Matrix.mul_one]
  rwa [Matrix.mul_smul, Matrix.smul_mul, eM, eM'] at h5

end New.RealPlace
