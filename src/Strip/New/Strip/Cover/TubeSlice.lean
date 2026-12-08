module

public import Strip.New.Strip.BallVolume
public import Strip.New.Strip.Cover.TubeDet

/-!
# Cover integration: the slice factor and the class-tube (MB)

* **`det_dualGram_le_slice_explicit`**: for `Z ∈ openCell`, `w ∈ 𝖴`,
  `x ∈ frameBox ρ`, with `Φ = (wγ_Z x)⁻¹F` and `Z' = Z(wγ_Z)`,
  `det P(x) ≤ 2^ϱ · (‖Z'ᴴ‖² + ‖√2Φ‖²)^{ϱ+1} / |det Z|² · (1 + ‖X‖²)(1 + ‖Rᴴ‖²)`,
  where `X = √2 Φ_E(x)·c` and `c`, `R` are the column/row factors of the rank-one corner
  `K_Z = ½ ũ ũᴴ` (OCB:265 as `inv_mul_dualCols_eq`). The rank-one term costs `1 + ‖·‖²` once,
  not `(1 + ‖·‖²)^ϱ`: this is what keeps the `T`-exponent `O(1)`.
* **`det_dualGram_le_slice`**: on a slice point (`x ∈ frameBox ρ`,
  `besselLength (γ_Z x) ≤ ρ`), with `|det Z|⁻² ≤ T`, `T ≥ 1`, `ρ ≥ 3n²`:
  **`det P(x) ≤ T³ ρ^{18n+8}`**.
* **`det_dualGram_leviElement_mul_le`**: `det P(ℓ(β)x) ≤ det(1 + ββᴴ) · det P(x)`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open Matrix Matrix.Norms.L2Operator Fin
open scoped ComplexOrder MatrixOrder ENNReal

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

/-! ### Generic determinant inequalities -/

section Gram

variable {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq m]

/-- `(a+b)ᴴ(a+b) ≤ 2aᴴa + 2bᴴb`. -/
lemma gram_add_le_two (a b : Matrix m k ℂ) :
    (a + b)ᴴ * (a + b) ≤ (2 : ℂ) • (aᴴ * a) + (2 : ℂ) • (bᴴ * b) := by
  rw [le_iff]
  have : (2 : ℂ) • (aᴴ * a) + (2 : ℂ) • (bᴴ * b) - (a + b)ᴴ * (a + b) = (a - b)ᴴ * (a - b) := by
    simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, two_smul]
    abel
  rw [this]; exact posSemidef_conjTranspose_mul_self _

/-- `√2` as a complex scalar. -/
abbrev sq2 : ℂ := ((√2 : ℝ) : ℂ)

lemma sq2_gram (a : Matrix m k ℂ) : (sq2 • a)ᴴ * (sq2 • a) = (2 : ℂ) • (aᴴ * a) := by
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `det(1 + (a+b)ᴴ(a+b)) ≤ det(1 + 2aᴴa) · det(1 + 2bᴴb)`. -/
lemma det_one_add_gram_add_le (a b : Matrix m k ℂ) :
    (1 + (a + b)ᴴ * (a + b)).det ≤
      (1 + (sq2 • a)ᴴ * (sq2 • a)).det * (1 + (sq2 • b)ᴴ * (sq2 • b)).det := by
  have h1 : (1 + (a + b)ᴴ * (a + b)).det ≤
      (1 + (sq2 • a)ᴴ * (sq2 • a) + (sq2 • b)ᴴ * (sq2 • b)).det := by
    refine PosSemidef.det_le_det (PosSemidef.one.add (posSemidef_conjTranspose_mul_self _)) ?_
    rw [le_iff]
    have e : 1 + (sq2 • a)ᴴ * (sq2 • a) + (sq2 • b)ᴴ * (sq2 • b) - (1 + (a + b)ᴴ * (a + b)) =
        ((2 : ℂ) • (aᴴ * a) + (2 : ℂ) • (bᴴ * b)) - (a + b)ᴴ * (a + b) := by
      rw [sq2_gram, sq2_gram]; abel
    rw [e]
    exact le_iff.1 (gram_add_le_two a b)
  exact h1.trans (det_add_conjTranspose_mul_self_le
    (one_le_one_add_conjTranspose_mul_self _) _)

lemma det_one_add_gram_nonneg (a : Matrix m k ℂ) : 0 ≤ (1 + aᴴ * a).det :=
  (PosSemidef.one.add (posSemidef_conjTranspose_mul_self a)).det_nonneg

/-- One-dimensional inner index: `det(1 + XᴴX) ≤ 1 + ‖X‖²`. -/
lemma det_one_add_gram_unit_le (X : Matrix m Unit ℂ) :
    (1 + Xᴴ * X).det ≤ (((1 + ‖X‖ ^ 2 : ℝ)) : ℂ) := by
  simpa using det_one_add_gram_le_norm X

end Gram

section Incl

variable (r : ℕ)

lemma submatrix_castSucc_eq_mul {p : Type} (M : Matrix p (Fin (r + 1)) ℂ) :
    M.submatrix id castSucc = M * inclMatrix ℂ (castSucc : Fin r → Fin (r + 1)) := by
  ext i a
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]

lemma inclCastSucc_gram :
    (inclMatrix ℂ (castSucc : Fin r → Fin (r + 1)))ᴴ *
      inclMatrix ℂ (castSucc : Fin r → Fin (r + 1)) = 1 := by
  ext a b
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply]

lemma det_one_add_one : (1 + 1 : Matrix (Fin r) (Fin r) ℂ).det = 2 ^ r := by
  rw [← two_smul ℂ (1 : Matrix (Fin r) (Fin r) ℂ), det_smul, det_one, mul_one, Fintype.card_fin]

end Incl

/-! ### Dual-frame bound, volume form -/

section Slice

variable {𝔰 : Shape}
local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-- The column factor `c = ½ ũ` of the corner `K_Z = c·r`. -/
def cornerCol (Z : 𝔰.FrameMatrix) : Matrix (Fin 𝔰.ϱ) Unit ℂ :=
  Matrix.of fun i _ ↦ 2⁻¹ * Z⁻¹ i.castSucc (.last 𝔰.ϱ)

/-- The row factor `r = ũᴴ` of the corner `K_Z = c·r`. -/
def cornerRow (Z : 𝔰.FrameMatrix) : Matrix Unit (Fin 𝔰.ϱ) ℂ :=
  Matrix.of fun _ a ↦ Zᴴ⁻¹ (.last 𝔰.ϱ) a.castSucc

lemma cornerK_eq (Z : 𝔰.FrameMatrix) : cornerK Z = cornerCol Z * cornerRow Z := by
  ext i a
  simp [cornerK, cornerCol, cornerRow, Matrix.mul_apply, mul_assoc]

/-- The moved frame `Φ = (wγ_Z x)⁻¹ F`. -/
def slicePhi (Z : 𝔰.FrameMatrix) (w x : 𝔰.G₁) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ :=
  (((w * (gramSection Z * x))⁻¹ : 𝔰.G₁) : 𝕄) * 𝔰.frameCols

lemma det_realFrameGram_mul_gramSection {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {w : 𝔰.G₁}
    (hw : w ∈ besselU) : (realFrameGram (w * gramSection Z)).det = Z.det := by
  have h := congrArg Matrix.det (realFrameGram_eq_frameMatrix_mul (gramSection Z) hw)
  rw [realFrameGram_gramSection hZ, det_mul, det_conjTranspose, det_frameMatrix hw, star_one,
    one_mul] at h
  exact h.symm

/-- **Dual-frame determinant bound** (volume form, explicit). -/
theorem det_dualGram_le_slice_explicit {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {w : 𝔰.G₁}
    (hw : w ∈ besselU) (x : 𝔰.G₁) :
    (dualGram x).det.re ≤ 2 ^ 𝔰.ϱ *
      ((‖(realFrameGram (w * gramSection Z))ᴴ‖ ^ 2 + ‖sq2 • slicePhi Z w x‖ ^ 2) ^ (𝔰.ϱ + 1) /
        ‖Z.det‖ ^ 2) *
      ((1 + ‖(sq2 • movedE x) * cornerCol Z‖ ^ 2) * (1 + ‖(cornerRow Z)ᴴ‖ ^ 2)) := by
  set Z' := realFrameGram (w * gramSection Z)
  set Φ := slicePhi Z w x
  set ι := inclMatrix ℂ (castSucc : Fin 𝔰.ϱ → Fin (𝔰.ϱ + 1))
  have hdZ : Z'.det = Z.det := det_realFrameGram_mul_gramSection hZ hw
  have hd0 : Z.det ≠ 0 := det_ne_zero_of_mem_openCell hZ
  have hu : IsUnit Z'.det := isUnit_iff_ne_zero.2 (hdZ ▸ hd0)
  have huH : IsUnit Z'ᴴ.det := by rw [det_conjTranspose]; exact hu.star
  -- the split `Γ*(x) = a + b`
  have hsplit : dualFrame x = Φ * (Z'ᴴ⁻¹ * ι) + movedE x * (cornerCol Z * cornerRow Z) := by
    have h := inv_mul_dualCols_eq hZ hw x
    rw [dualCoeff, submatrix_castSucc_eq_mul, cornerK_eq] at h
    simp only [dualFrame, slicePhi, movedE, Φ, Z', Matrix.mul_assoc] at h ⊢
    exact h
  have hP : dualGram x = 1 + (Φ * (Z'ᴴ⁻¹ * ι) + movedE x * (cornerCol Z * cornerRow Z))ᴴ *
      (Φ * (Z'ᴴ⁻¹ * ι) + movedE x * (cornerCol Z * cornerRow Z)) := by
    rw [dualGram, hsplit]
  have h0 := det_one_add_gram_add_le (Φ * (Z'ᴴ⁻¹ * ι)) (movedE x * (cornerCol Z * cornerRow Z))
  rw [← hP] at h0
  -- the frame factor
  set G := (sq2 • Φ) * Z'ᴴ⁻¹
  have hA : sq2 • (Φ * (Z'ᴴ⁻¹ * ι)) = G * ι := by
    simp only [G, Matrix.smul_mul, Matrix.mul_assoc]
  have hA1 := det_one_add_gram_mul_le G ι
  rw [← hA, inclCastSucc_gram, det_one_add_one] at hA1
  -- `Z' (1 + GᴴG) Z'ᴴ = Z'Z'ᴴ + (√2Φ)ᴴ(√2Φ)`
  set M := Z'ᴴᴴ * Z'ᴴ + (sq2 • Φ)ᴴ * (sq2 • Φ)
  have hkey : Z' * (1 + Gᴴ * G) * Z'ᴴ = M := by
    have e1 : Z' * Z'⁻¹ = 1 := mul_nonsing_inv _ hu
    have e2 : Z'ᴴ⁻¹ * Z'ᴴ = 1 := nonsing_inv_mul _ huH
    simp only [G, M, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [show Z' * (Z'⁻¹ * (sq2 • Φ)ᴴ * ((sq2 • Φ) * Z'ᴴ⁻¹)) * Z'ᴴ =
        (Z' * Z'⁻¹) * (sq2 • Φ)ᴴ * (sq2 • Φ) * (Z'ᴴ⁻¹ * Z'ᴴ) by
          simp only [Matrix.mul_assoc], e1, e2]
    simp only [Matrix.one_mul, Matrix.mul_one]
  have hdet : ((‖Z.det‖ ^ 2 : ℝ) : ℂ) * (1 + Gᴴ * G).det = M.det := by
    have := congrArg Matrix.det hkey
    rw [det_mul, det_mul, det_conjTranspose, hdZ] at this
    rw [← this, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [Complex.star_def]
    ring
  set c : ℝ := ‖Z'ᴴ‖ ^ 2 + ‖sq2 • Φ‖ ^ 2
  have hM : M.det ≤ ((c ^ (𝔰.ϱ + 1) : ℝ) : ℂ) := by
    have hle : M ≤ ((c : ℝ) : ℂ) • (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) := by
      have h1 := conjTranspose_mul_self_le Z'ᴴ
      have h2 := conjTranspose_mul_self_le (sq2 • Φ)
      calc M ≤ ((‖Z'ᴴ‖ ^ 2 : ℝ) : ℂ) • 1 + ((‖sq2 • Φ‖ ^ 2 : ℝ) : ℂ) • 1 := add_le_add h1 h2
        _ = _ := by rw [← add_smul, ← Complex.ofReal_add]
    have := PosSemidef.det_le_det ((posSemidef_conjTranspose_mul_self _).add
      (posSemidef_conjTranspose_mul_self _)) hle
    rw [det_smul, det_one, mul_one, Fintype.card_fin, ← Complex.ofReal_pow] at this
    exact this
  have hdpos : (0 : ℝ) < ‖Z.det‖ ^ 2 := by positivity
  have hG : (1 + Gᴴ * G).det ≤ ((c ^ (𝔰.ϱ + 1) / ‖Z.det‖ ^ 2 : ℝ) : ℂ) := by
    have e : (1 + Gᴴ * G).det = ((‖Z.det‖ ^ 2 : ℝ) : ℂ)⁻¹ * M.det := by
      rw [← hdet, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hdpos.ne'), one_mul]
    rw [e, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    refine mul_le_mul_of_nonneg_left hM ?_
    rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.2 (inv_nonneg.2 hdpos.le)
  -- the corner factor
  have hB : sq2 • (movedE x * (cornerCol Z * cornerRow Z)) =
      ((sq2 • movedE x) * cornerCol Z) * cornerRow Z := by
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hB1 := det_one_add_gram_mul_le ((sq2 • movedE x) * cornerCol Z) (cornerRow Z)
  rw [← hB] at hB1
  have hR : (1 + (cornerRow Z)ᴴ * cornerRow Z).det ≤ ((1 + ‖(cornerRow Z)ᴴ‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_one_add_mul_comm]
    simpa using det_one_add_gram_unit_le (cornerRow Z)ᴴ
  have hX := det_one_add_gram_unit_le ((sq2 • movedE x) * cornerCol Z)
  -- assemble
  have hfin : (dualGram x).det ≤
      ((2 ^ 𝔰.ϱ * (c ^ (𝔰.ϱ + 1) / ‖Z.det‖ ^ 2) *
        ((1 + ‖(sq2 • movedE x) * cornerCol Z‖ ^ 2) * (1 + ‖(cornerRow Z)ᴴ‖ ^ 2)) : ℝ) : ℂ) := by
    refine h0.trans ?_
    have hD1 : (1 + (sq2 • (Φ * (Z'ᴴ⁻¹ * ι)))ᴴ * (sq2 • (Φ * (Z'ᴴ⁻¹ * ι)))).det ≤
        ((2 ^ 𝔰.ϱ * (c ^ (𝔰.ϱ + 1) / ‖Z.det‖ ^ 2) : ℝ) : ℂ) := by
      refine hA1.trans ?_
      rw [mul_comm (2 ^ 𝔰.ϱ : ℝ), Complex.ofReal_mul]
      refine mul_le_mul hG (by simp) (by positivity) ?_
      exact (Complex.zero_le_real.2 (by positivity))
    have hD2 : (1 + (sq2 • (movedE x * (cornerCol Z * cornerRow Z)))ᴴ *
        (sq2 • (movedE x * (cornerCol Z * cornerRow Z)))).det ≤
        (((1 + ‖(sq2 • movedE x) * cornerCol Z‖ ^ 2) * (1 + ‖(cornerRow Z)ᴴ‖ ^ 2) : ℝ) : ℂ) := by
      refine hB1.trans ?_
      rw [Complex.ofReal_mul]
      exact mul_le_mul hX hR (det_one_add_gram_nonneg _) (Complex.zero_le_real.2 (by positivity))
    rw [Complex.ofReal_mul]
    exact mul_le_mul hD1 hD2 (det_one_add_gram_nonneg _) (Complex.zero_le_real.2 (by positivity))
  exact (Complex.le_def.1 hfin).1.trans_eq (Complex.ofReal_re _)

/-! ### Entry and norm bounds on a slice point -/

lemma opNorm_sq_le_of_entry {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (X : Matrix ι κ ℂ) {e : ℝ} (h : ∀ i j, ‖X i j‖ ≤ e) :
    ‖X‖ ^ 2 ≤ Fintype.card ι * Fintype.card κ * e ^ 2 := by
  have h1 := New.BallVolume.opNorm_le_sqrt_sum X
  have h2 : ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ ∑ _i : ι, ∑ _j : κ, e ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  calc ‖X‖ ^ 2 ≤ (√(∑ i, ∑ j, ‖X i j‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ∑ i, ∑ j, ‖X i j‖ ^ 2 := Real.sq_sqrt (by positivity)
    _ ≤ _ := by linarith [h2]

lemma frameMatrix_inv_last {u : 𝔰.G₁} (hu : u ∈ besselU) (k : Fin (𝔰.ϱ + 1)) :
    (frameMatrix u)⁻¹ (.last 𝔰.ϱ) k = (1 : 𝔰.FrameMatrix) (.last 𝔰.ϱ) k := by
  have hrow : ∀ j, frameMatrix u (.last 𝔰.ϱ) j = (1 : 𝔰.FrameMatrix) (.last 𝔰.ϱ) j := by
    intro j
    rcases (Fin.le_last j).lt_or_eq with h | h
    · rw [frameMatrix_lower hu h, Matrix.one_apply_ne h.ne']
    · rw [h, frameMatrix_diag hu, Matrix.one_apply_eq]
  have hU : IsUnit (frameMatrix u).det := by rw [det_frameMatrix hu]; exact isUnit_one
  have h1 : (frameMatrix u * (frameMatrix u)⁻¹) (.last 𝔰.ϱ) k = (1 : 𝔰.FrameMatrix) (.last 𝔰.ϱ) k := by
    rw [mul_nonsing_inv _ hU]
  rw [← h1, Matrix.mul_apply]
  simp_rw [hrow]
  simp [Matrix.one_apply]

/-- The last column of `Z⁻¹` is the last column of `Z'⁻¹`, `Z' = Z(wγ_Z)`. -/
lemma inv_apply_last_eq {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {w : 𝔰.G₁} (hw : w ∈ besselU)
    (i : Fin (𝔰.ϱ + 1)) :
    Z⁻¹ i (.last 𝔰.ϱ) = (realFrameGram (w * gramSection Z))⁻¹ i (.last 𝔰.ϱ) := by
  have h := realFrameGram_eq_frameMatrix_mul (gramSection Z) hw
  rw [realFrameGram_gramSection hZ] at h
  conv_lhs => rw [h]
  rw [Matrix.mul_inv_rev, Matrix.mul_apply, ← conjTranspose_nonsing_inv]
  simp only [conjTranspose_apply, frameMatrix_inv_last hw, Matrix.one_apply]
  simp

/-- Entries of `M⁻¹` from entries of `M` (adjugate). -/
lemma norm_inv_entry_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) {e : ℝ} (he : 1 ≤ e)
    (h : ∀ i j, ‖M i j‖ ≤ e) (i j : Fin m) :
    ‖M⁻¹ i j‖ ≤ m.factorial * e ^ m * ‖M.det‖⁻¹ := by
  have hadj : ‖M.adjugate i j‖ ≤ m.factorial * e ^ m := by
    rw [Matrix.adjugate_apply]
    refine norm_det_le_of_entry _ (by linarith) fun a b => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · by_cases hb : b = i
      · subst hb; simp; linarith
      · simp [hb]; linarith
    · exact h a b
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, norm_mul, norm_inv,
    mul_comm]
  exact mul_le_mul_of_nonneg_right hadj (inv_nonneg.2 (norm_nonneg _))

/-- The pure numerics. -/
lemma slice_numeric {ϱ : ℕ} {ρ T q A1 A2 X R F : ℝ} (hρ : 3 * ((ϱ : ℝ) + 1) ^ 2 ≤ ρ)
    (hT : 1 ≤ T) (hq0 : 0 ≤ q) (hq : q ≤ T) (hA10 : 0 ≤ A1) (hA20 : 0 ≤ A2)
    (hA1 : A1 ≤ ((ϱ : ℝ) + 1) ^ 2 * ρ ^ 4) (hA2 : A2 ≤ 2 * ((ϱ : ℝ) + 1) ^ 2 * ρ ^ 2)
    (hF0 : 0 ≤ F) (hF : F ≤ ((ϱ + 1).factorial : ℝ) * (ρ ^ 2) ^ (ϱ + 1))
    (hX0 : 0 ≤ X) (hX : X ≤ 2 * (ϱ : ℝ) ^ 2 * ρ ^ 2 * (ϱ * (F ^ 2 * q)))
    (hR0 : 0 ≤ R) (hR : R ≤ ϱ * (F ^ 2 * q)) :
    2 ^ ϱ * ((A1 + A2) ^ (ϱ + 1) * q) * ((1 + X) * (1 + R)) ≤
      T ^ 3 * ρ ^ (18 * (ϱ + 1) + 7) := by
  set N : ℝ := (ϱ : ℝ) + 1
  have hN1 : 1 ≤ N := by simp [N]
  have hNρ : N ≤ ρ := by nlinarith
  have hρ3 : 3 ≤ ρ := by nlinarith
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hϱN : (ϱ : ℝ) ≤ N := by simp [N]
  have hϱ0 : (0 : ℝ) ≤ ϱ := Nat.cast_nonneg _
  -- `2^ϱ ≤ ρ^{n}`
  have h2 : (2 : ℝ) ^ ϱ ≤ ρ ^ (ϱ + 1) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) ϱ).trans (pow_le_pow_right₀ hρ1 (by omega))
  -- `(A1 + A2)^n ≤ ρ^{5n}`
  have hA : A1 + A2 ≤ ρ ^ 5 := by
    have : 2 * N ^ 2 * ρ ^ 2 ≤ 2 * N ^ 2 * ρ ^ 4 := by
      have : ρ ^ 2 ≤ ρ ^ 4 := pow_le_pow_right₀ hρ1 (by norm_num)
      nlinarith
    have : 3 * N ^ 2 * ρ ^ 4 ≤ ρ * ρ ^ 4 := mul_le_mul_of_nonneg_right hρ (by positivity)
    calc A1 + A2 ≤ 3 * N ^ 2 * ρ ^ 4 := by linarith
      _ ≤ ρ ^ 5 := by linarith [show ρ * ρ ^ 4 = ρ ^ 5 by ring]
  have hAn : (A1 + A2) ^ (ϱ + 1) ≤ ρ ^ (5 * (ϱ + 1)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hA _
  -- `F² ≤ ρ^{6n}`
  have hfac : ((ϱ + 1).factorial : ℝ) ≤ ρ ^ (ϱ + 1) := by
    have := Nat.factorial_le_pow (ϱ + 1)
    calc ((ϱ + 1).factorial : ℝ) ≤ ((ϱ + 1 : ℕ) : ℝ) ^ (ϱ + 1) := by exact_mod_cast this
      _ ≤ ρ ^ (ϱ + 1) := pow_le_pow_left₀ (by positivity) (by push_cast; exact hNρ) _
  have hF2 : F ^ 2 ≤ ρ ^ (6 * (ϱ + 1)) := by
    have : F ≤ ρ ^ (3 * (ϱ + 1)) := by
      refine hF.trans ?_
      calc ((ϱ + 1).factorial : ℝ) * (ρ ^ 2) ^ (ϱ + 1) ≤ ρ ^ (ϱ + 1) * (ρ ^ 2) ^ (ϱ + 1) := by
            gcongr
        _ = ρ ^ (3 * (ϱ + 1)) := by ring
    calc F ^ 2 ≤ (ρ ^ (3 * (ϱ + 1))) ^ 2 := pow_le_pow_left₀ hF0 this 2
      _ = ρ ^ (6 * (ϱ + 1)) := by ring
  have hFq : F ^ 2 * q ≤ ρ ^ (6 * (ϱ + 1)) * T := mul_le_mul hF2 hq hq0 (by positivity)
  have hP : 0 ≤ ρ ^ (6 * (ϱ + 1)) * T := by positivity
  -- `1 + X ≤ ρ^{6n+5} T`
  have h1X : 1 + X ≤ ρ ^ (6 * (ϱ + 1) + 5) * T := by
    have hc : 2 * (ϱ : ℝ) ^ 2 * ρ ^ 2 * ϱ ≤ ρ ^ 4 := by
      have : 2 * (ϱ : ℝ) ^ 2 * ϱ ≤ ρ ^ 2 := by nlinarith
      nlinarith
    have hX' : X ≤ ρ ^ 4 * (ρ ^ (6 * (ϱ + 1)) * T) := by
      refine hX.trans ?_
      calc 2 * (ϱ : ℝ) ^ 2 * ρ ^ 2 * (ϱ * (F ^ 2 * q))
          = (2 * (ϱ : ℝ) ^ 2 * ρ ^ 2 * ϱ) * (F ^ 2 * q) := by ring
        _ ≤ ρ ^ 4 * (ρ ^ (6 * (ϱ + 1)) * T) := mul_le_mul hc hFq (by positivity) (by positivity)
    have hone : 1 ≤ ρ ^ 4 * (ρ ^ (6 * (ϱ + 1)) * T) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hρ1)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hρ1) hT)
    calc 1 + X ≤ 2 * (ρ ^ 4 * (ρ ^ (6 * (ϱ + 1)) * T)) := by linarith
      _ ≤ ρ * (ρ ^ 4 * (ρ ^ (6 * (ϱ + 1)) * T)) := by gcongr; linarith
      _ = ρ ^ (6 * (ϱ + 1) + 5) * T := by ring
  have h1R : 1 + R ≤ ρ ^ (6 * (ϱ + 1) + 2) * T := by
    have hR' : R ≤ ρ * (ρ ^ (6 * (ϱ + 1)) * T) :=
      hR.trans (mul_le_mul (by linarith) hFq (by positivity) hρ0)
    have hone : 1 ≤ ρ * (ρ ^ (6 * (ϱ + 1)) * T) :=
      one_le_mul_of_one_le_of_one_le hρ1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hρ1) hT)
    calc 1 + R ≤ 2 * (ρ * (ρ ^ (6 * (ϱ + 1)) * T)) := by linarith
      _ ≤ ρ * (ρ * (ρ ^ (6 * (ϱ + 1)) * T)) := by gcongr; linarith
      _ = ρ ^ (6 * (ϱ + 1) + 2) * T := by ring
  calc 2 ^ ϱ * ((A1 + A2) ^ (ϱ + 1) * q) * ((1 + X) * (1 + R))
      ≤ ρ ^ (ϱ + 1) * (ρ ^ (5 * (ϱ + 1)) * T) *
          ((ρ ^ (6 * (ϱ + 1) + 5) * T) * (ρ ^ (6 * (ϱ + 1) + 2) * T)) := by
        gcongr
    _ = T ^ 3 * ρ ^ (18 * (ϱ + 1) + 7) := by ring

/-- **Dual-frame determinant bound** on a slice point: `x ∈ frameBox ρ`, `besselLength (γ_Z x) ≤ ρ`,
`|det Z|⁻² ≤ T`, `T ≥ 1`, `ρ ≥ 3n²`: `det P(x) ≤ T³ ρ^{18n+7}`. -/
theorem det_dualGram_le_slice {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {ρ T : ℝ}
    (hρ : 3 * ((𝔰.ϱ : ℝ) + 1) ^ 2 ≤ ρ) (hT : 1 ≤ T) (hdet : ‖Z.det‖⁻¹ ^ 2 ≤ T) {x : 𝔰.G₁}
    (hx : x ∈ frameBox ρ) (hlen : besselLength (gramSection Z * x) ≤ ρ) :
    (dualGram x).det.re ≤ T ^ 3 * ρ ^ (18 * (𝔰.ϱ + 1) + 7) := by
  have hρ1 : 1 ≤ ρ := by nlinarith [(Nat.cast_nonneg 𝔰.ϱ : (0 : ℝ) ≤ 𝔰.ϱ)]
  have hρ0 : 0 ≤ ρ := by linarith
  obtain ⟨w, hw, hw_le⟩ := exists_norm_le_of_besselLength_le hlen
  have hy : ∀ a, ‖frameVector (w * (gramSection Z * x)) a‖ ≤ ρ := fun a =>
    (norm_frameVector_le a).trans hw_le
  set Z' := realFrameGram (w * gramSection Z)
  have hdZ : Z'.det = Z.det := det_realFrameGram_mul_gramSection hZ hw
  have hA := det_dualGram_le_slice_explicit hZ hw x
  -- entries of `Z'`
  have hZ'e : ∀ a b, ‖Z' a b‖ ≤ ρ ^ 2 := by
    intro a b
    have hz_eq : (w * gramSection Z)⁻¹ * (w * (gramSection Z * x)) = x := by
      rw [← mul_assoc w, inv_mul_cancel_left]
    refine (norm_realFrameGram_le_mul (w * gramSection Z) (w * (gramSection Z * x)) a b).trans ?_
    rw [hz_eq, sq]
    exact mul_le_mul (hy a) (hx b) (norm_nonneg _) hρ0
  have hA1 : ‖Z'ᴴ‖ ^ 2 ≤ ((𝔰.ϱ : ℝ) + 1) ^ 2 * ρ ^ 4 := by
    have := opNorm_sq_le_of_entry Z'ᴴ (e := ρ ^ 2) fun a b => by
      rw [conjTranspose_apply, norm_star]; exact hZ'e b a
    simpa [Fintype.card_fin, sq, pow_succ, mul_assoc] using this
  -- `‖Φ‖ ≤ nρ`
  have hΦ : ‖slicePhi Z w x‖ ≤ ((𝔰.ϱ : ℝ) + 1) * ρ := by
    refine (l2_opNorm_le_sum_col _).trans ?_
    calc ∑ a : Fin (𝔰.ϱ + 1), ‖(WithLp.toLp 2 (fun i ↦ slicePhi Z w x i a) : EuclideanSpace ℂ _)‖
        = ∑ a : Fin (𝔰.ϱ + 1), ‖frameVector (w * (gramSection Z * x)) a‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 2
          ext i
          simp [slicePhi, inclMatrix, Matrix.mul_apply, Matrix.one_apply, frameVector]
      _ ≤ ∑ _a : Fin (𝔰.ϱ + 1), ρ := Finset.sum_le_sum fun a _ ↦ hy a
      _ = ((𝔰.ϱ : ℝ) + 1) * ρ := by simp
  have hsq2 : ‖sq2‖ = √2 := by simp [sq2]
  have hA2 : ‖sq2 • slicePhi Z w x‖ ^ 2 ≤ 2 * ((𝔰.ϱ : ℝ) + 1) ^ 2 * ρ ^ 2 := by
    rw [norm_smul, hsq2, mul_pow, Real.sq_sqrt (by norm_num)]
    have := pow_le_pow_left₀ (norm_nonneg _) hΦ 2
    nlinarith
  -- the corner entries
  set F : ℝ := ((𝔰.ϱ + 1).factorial : ℝ) * (ρ ^ 2) ^ (𝔰.ϱ + 1)
  have hinv : ∀ i, ‖Z⁻¹ i (.last 𝔰.ϱ)‖ ≤ F * ‖Z.det‖⁻¹ := by
    intro i
    rw [inv_apply_last_eq hZ hw, ← hdZ]
    exact norm_inv_entry_le Z' (one_le_pow₀ hρ1) hZ'e i _
  have hE0 : 0 ≤ F * ‖Z.det‖⁻¹ := by positivity
  have hcol : ‖cornerCol Z‖ ^ 2 ≤ 𝔰.ϱ * (F ^ 2 * ‖Z.det‖⁻¹ ^ 2) := by
    have := opNorm_sq_le_of_entry (cornerCol Z) (e := F * ‖Z.det‖⁻¹) fun i _ => by
      simp only [cornerCol, Matrix.of_apply, norm_mul, norm_inv]
      have := hinv i.castSucc
      have h2 : ‖(2 : ℂ)‖⁻¹ ≤ 1 := by norm_num
      nlinarith [norm_nonneg (Z⁻¹ i.castSucc (.last 𝔰.ϱ))]
    simpa [Fintype.card_fin, mul_pow] using this
  have hrow : ‖(cornerRow Z)ᴴ‖ ^ 2 ≤ 𝔰.ϱ * (F ^ 2 * ‖Z.det‖⁻¹ ^ 2) := by
    have := opNorm_sq_le_of_entry (cornerRow Z)ᴴ (e := F * ‖Z.det‖⁻¹) fun a _ => by
      simp only [conjTranspose_apply, cornerRow, Matrix.of_apply, norm_star]
      rw [← conjTranspose_nonsing_inv, conjTranspose_apply, norm_star]
      exact hinv a.castSucc
    simpa [Fintype.card_fin, mul_pow] using this
  have hX : ‖(sq2 • movedE x) * cornerCol Z‖ ^ 2 ≤
      2 * (𝔰.ϱ : ℝ) ^ 2 * ρ ^ 2 * (𝔰.ϱ * (F ^ 2 * ‖Z.det‖⁻¹ ^ 2)) := by
    have h1 : ‖(sq2 • movedE x) * cornerCol Z‖ ≤ √2 * (𝔰.ϱ * ρ) * ‖cornerCol Z‖ := by
      refine (l2_opNorm_mul _ _).trans ?_
      rw [norm_smul, hsq2]
      gcongr
      exact norm_movedE_le hx
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h2
    refine h2.trans ?_
    have : 0 ≤ 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2 := by positivity
    calc 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2 * ‖cornerCol Z‖ ^ 2
        ≤ 2 * ((𝔰.ϱ : ℝ) * ρ) ^ 2 * (𝔰.ϱ * (F ^ 2 * ‖Z.det‖⁻¹ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcol this
      _ = _ := by ring
  have hq : ‖Z.det‖⁻¹ ^ 2 = 1 / ‖Z.det‖ ^ 2 := by rw [inv_pow, one_div]
  refine hA.trans ?_
  rw [div_eq_mul_one_div, ← hq]
  exact slice_numeric hρ hT (by positivity) hdet (by positivity) (by positivity) hA1 hA2
    (by positivity) le_rfl (by positivity) hX (by positivity) hrow

/-! ### The Levi factor -/

lemma leviMatrix_mul_dualCols_gen (α : GL (Fin 𝔰.ϱ) ℂ) :
    leviMatrix α * 𝔰.dualCols =
      𝔰.dualCols * ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ := by
  rw [leviMatrix]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, isotropicCols_dualCols,
    dualCols_gram, Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.mul_sub]
  abel

end Slice

/-! ### The Löwner count -/

section Count

end Count

/-! ### The class tube: (MB) with the slice factor, the Levi factor and the Löwner count -/

section ClassSlice

variable {P : Parameters} {D : Data P}

lemma b_le_ρ_slice : D.filling.b ≤ ρ D := by
  have h1 : 1 ≤ D.filling.b := by
    have := n_add_one_le_b D; have : (0 : ℝ) ≤ n D := Nat.cast_nonneg _; linarith
  exact le_self_pow₀ h1 (by have := one_le_n D; simp only [n] at this; omega)

lemma n_sq_le_ρ : 1000 * (n D : ℝ) ^ 2 ≤ ρ D := by
  have h := kappa_le_b D
  have h6 : 1 ≤ (Nhat D + 1) ^ 6 := one_le_pow₀ (by linarith [Nhat_nonneg D])
  have : 1000 * (n D : ℝ) ^ 2 ≤ 1000 * (n D : ℝ) ^ 2 * (Nhat D + 1) ^ 6 :=
    le_mul_of_one_le_right (by positivity) h6
  linarith [b_le_ρ_slice (D := D)]

end ClassSlice

end New.Strip34.Cover
