module

public import Strip.New.Strip.Cover.SliceK
public import Strip.New.Strip.Cover.ClassSmooth

set_option autoImplicit false

/-! # The concrete smoothing input (the `𝔸`-isometry), and Lemma 4.0 (2) on `𝒜̂`

* `frobL`: the `ℝ`-linear isometry `Matrix (Fin n) (Fin p) ℂ → 𝔸 = ℝ^{N̂}` (`N̂ = 2n(k+n)`,
  real and imaginary parts), `‖frobL M‖² = |M|_F²` (`norm_frobL_sq`).
* `SmoothInput.frob`: `X_j(z, Λ) = x_j^{-1/2}·frobL(Λ⁻¹𝒜̂(z))` (the paper's `ρ̂`-coordinates of
  `Λ⁻¹𝒜̂`), for any admissible phase `ω` (`SmoothInput.frobRadial`: `ω = 0`).
* `sliceShearK_A_fixer` (Lemma 4.0 (2) on the whole slice matrix, `k₀z` chart): for
  `t ∈ besselFixer` there are a unitary `U` (`diag(H⁻¹, 1)`, reindexed) and an offset `O_t` with
  `𝒜̂(t z)·U = 𝒜̂(z) + O_t` for all `z`.
* `frob_X_fixer`: hence `frobL(Λ⁻¹𝒜̂(t z)·U) = frobL(Λ⁻¹𝒜̂(z)) + frobL(Λ⁻¹O_t)` — the
  `u(z) + v(t)` split of `X_j`, up to the isometry `M ↦ M·U` (`frobSq_mul_unitary`).
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

/-! ### Unitary invariance of `|·|_F` -/

lemma frobSq_eq_trace {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) :
    frobSq M = (M * Mᴴ).trace.re := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma frobSq_mul_unitary {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l]
    (M : Matrix m l ℂ) {U : Matrix l l ℂ} (hU : U * Uᴴ = 1) : frobSq (M * U) = frobSq M := by
  rw [frobSq_eq_trace, frobSq_eq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, hU, Matrix.one_mul]

/-! ### The `𝔸`-isometry -/

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

variable (D) in
lemma card_frobIdx :
    Fintype.card (Fin (n D) × Fin (sliceCols D.shape) × Bool) = NhatN D := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, sliceCols,
    Fintype.card_sum, Fintype.card_fin]
  show _ = 2 * n D * (Fintype.card D.shape.κ + n D)
  have : n D = D.shape.ϱ + 1 := rfl
  rw [← this]; simp only [Fintype.card_fin, this]; ring

variable (D) in
/-- The coordinate labelling `Fin N̂ ≃ (row, column, re/im)`. -/
def frobIdx : Fin (NhatN D) ≃ Fin (n D) × Fin (sliceCols D.shape) × Bool :=
  (Fintype.equivFinOfCardEq (card_frobIdx D)).symm

/-- The real/imaginary coordinate. -/
def reIm (z : ℂ) : Bool → ℝ := fun b => if b then z.re else z.im

lemma reIm_sq_sum (z : ℂ) : ∑ b : Bool, reIm z b ^ 2 = ‖z‖ ^ 2 := by
  have := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at this
  simp [reIm, sq]; linarith

variable (D) in
/-- **The `𝔸`-isometry** `M ↦ (Re/Im of the entries of M)`. -/
def frobL : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ →ₗ[ℝ] AhatE D where
  toFun M := WithLp.toLp 2 fun i => reIm (M (frobIdx D i).1 (frobIdx D i).2.1) (frobIdx D i).2.2
  map_add' M N := by
    ext i; simp only [reIm, Matrix.add_apply, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c M := by
    ext i; simp only [reIm, Matrix.smul_apply, PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem norm_frobL_sq (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    ‖frobL D M‖ ^ 2 = frobSq M := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [frobL, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
  rw [show (∑ i, reIm (M (frobIdx D i).1 (frobIdx D i).2.1) (frobIdx D i).2.2 ^ 2) =
      ∑ t : Fin (n D) × Fin (sliceCols D.shape) × Bool, reIm (M t.1 t.2.1) t.2.2 ^ 2 from
      Equiv.sum_comp (frobIdx D) (fun t => reIm (M t.1 t.2.1) t.2.2 ^ 2)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => reIm_sq_sum _

/-! ### The concrete smoothing input -/

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- `𝒜̂` in the `k₀z` chart (`= (sliceShearK b hρ hρρ).A`, definitionally). -/
abbrev AK (b : SliceBase D γ) (z : D.shape.G₁) : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ :=
  sliceMatP (gramSection b.Z) (b.k₀ * z)

lemma measurable_lam_inv_mul_A (b : SliceBase D γ) :
    Measurable fun w : D.shape.G₁ × Coord (n D) => frobL D ((lam w.2)⁻¹ * AK b w.1) := by
  have hM : ∀ i j, Measurable fun w : D.shape.G₁ × Coord (n D) => ((lam w.2)⁻¹ * AK b w.1) i j := by
    intro i j
    simp only [Matrix.mul_apply]
    refine Finset.measurable_sum _ fun c _ => Measurable.mul ?_
      (((measurable_sliceMatP_apply (gramSection b.Z) c j).comp
        (continuous_const.mul continuous_id).measurable).comp measurable_fst)
    exact ((continuous_apply c).comp ((continuous_apply i).comp continuous_lam_inv)).measurable.comp
      measurable_snd
  -- coordinates of `frobL` are entries' re/im
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  simp only [reIm]
  split_ifs
  · exact Complex.measurable_re.comp (hM _ _)
  · exact Complex.measurable_im.comp (hM _ _)

/-! ### Lemma 4.0 (2) on `𝒜̂` in the `k₀z` chart -/

/-- The block unitary `diag(H, 1)` on the columns `κ ⊕ Fin n`, reindexed to `Fin p`. -/
def diagK (H : Matrix D.shape.κ D.shape.κ ℂ) : Matrix (Fin (sliceCols D.shape)) (Fin (sliceCols D.shape)) ℂ :=
  (fromBlocks H 0 0 1).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm

lemma diagK_mul_conjTranspose {H : Matrix D.shape.κ D.shape.κ ℂ} (hH : H * Hᴴ = 1) :
    diagK (D := D) H * (diagK H)ᴴ = 1 := by
  rw [diagK, conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
    fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, hH,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one, fromBlocks_one, submatrix_one_equiv]

end New.Strip34.Cover
