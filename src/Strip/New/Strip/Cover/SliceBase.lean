module

public import Strip.New.Strip.Cover.Interface
public import Strip.New.Strip.FrameRows

set_option autoImplicit false

/-! # Cover (part 1): F-rows on `G₁`, `gramSection` blocks, the base point

* `fRows g = Fᴴ J₁ g` (all `n` rows of the frame, `𝔉(g)`) and its basic rules:
  Lemma 1.1 (`fRows_mul_of_mul_frameCols`, `fRows_fixer_mul`), Lemma 1.3 (`fRows_mul_J_mul_conjTranspose`),
  `fRows γ F = Z(γ)` (`fRows_mul_frameCols`).
* **Lemma 2.3** (`gramSection` blocks, checked against the actual `sectionMatrix`):
  `fRows_gramSection_definiteCols` (𝔎̂ = ν 𝔷̂ e₀ᵀ), `fRows_gramSection_dualCols`
  (𝔈̂ = −½ (e_n + ξ 𝔷̂) ηᴴ), `skew_eHat_mul_conjTranspose` (skew(𝔈̂ Z_Eᴴ) = −½(ξ 𝔷̂ e_nᴴ − ξ̄ e_n 𝔷̂ᴴ)).
* **The base point**: `exists_sliceBase` (`γ = s₀ γ_Z k₀`, `|det Z|⁻² ≤ T γ`) for every `γ` with `𝗀 > 0`.
* **General-γ transport**: `sliceBase_slice_iff`, `SliceBase.fRows_mul`,
  `SliceBase.mul_eq`.
-/

@[expose] public section

noncomputable section
open Matrix Fin

namespace New.Strip34.Cover
open New.RealPlace Shape

variable {𝔰 : Shape}

/-! ### F-rows on `G₁` -/

/-- `𝔉(g) = Fᴴ J₁ g ∈ ℂ^{n × r}`: rows `1 … ϱ` are the `e*`-rows of `g`, row `n` is minus the
`z`-row. -/
def fRows (g : 𝔰.G₁) : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.BesselIndex ℂ := 𝔰.frameColsᴴ * 𝔰.J₁ * g.val.val

lemma fRows_eq_frameRows (g : 𝔰.G₁) :
    fRows g = FrameRows.frameRows 𝔰.frameCols 𝔰.J₁ g.val.val := rfl

lemma fRows_mul (g z : 𝔰.G₁) : fRows (g * z) = fRows g * z.val.val := by
  simp [fRows, Matrix.mul_assoc]

/-- `𝔉(γ) F = Z(γ)`. -/
lemma fRows_mul_frameCols (γ : 𝔰.G₁) : fRows γ * 𝔰.frameCols = realFrameGram γ := by
  rw [realFrameGram_eq_conjTranspose_mul]; simp [fRows, Matrix.mul_assoc]

lemma isometry_G₁ (g : 𝔰.G₁) : g.val.valᴴ * 𝔰.J₁ * g.val.val = 𝔰.J₁ :=
  mem_unitaryGroupOf_iff.1 g.property

/-- **Lemma 1.1** (xi): if `w F = F M` with `M` invertible then `𝔉(w g) = M^{−ᴴ} 𝔉(g)`. -/
theorem fRows_mul_of_mul_frameCols {w : 𝔰.G₁} {M : 𝔰.FrameMatrix}
    (hw : w.val.val * 𝔰.frameCols = 𝔰.frameCols * M) (hM : IsUnit M.det) (g : 𝔰.G₁) :
    fRows (w * g) = (Mᴴ)⁻¹ * fRows g := by
  simpa [fRows_eq_frameRows] using FrameRows.frameRows_mul (isometry_G₁ w) hw hM g.val.val

/-- **Lemma 1.1** for the fixer: `𝔉(s g) = 𝔉(g)`. -/
theorem fRows_fixer_mul {s : 𝔰.G₁} (hs : s ∈ besselFixer) (g : 𝔰.G₁) :
    fRows (s * g) = fRows g := by
  have := fRows_mul_of_mul_frameCols (M := 1)
    (by rw [Matrix.mul_one]; exact mul_frameCols_of_mem_besselFixer hs) (by simp) g
  simpa using this

lemma J₁_mul_self : 𝔰.J₁ * 𝔰.J₁ = 1 := IsHermitianInvolution.mul_self

lemma J₁_conjTranspose : 𝔰.J₁ᴴ = 𝔰.J₁ := IsHermitianInvolution.isHermitian

/-- `γ J γᴴ = J` for `γ ∈ G₁`. -/
lemma mul_J₁_mul_conjTranspose (g : 𝔰.G₁) : g.val.val * 𝔰.J₁ * g.val.valᴴ = 𝔰.J₁ := by
  have h := U.coe_inv J₁_mul_self g
  have hinv : (g⁻¹).val.val * g.val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
  have hinv' : g.val.val * (g⁻¹).val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
  have h2 : (g⁻¹).val.val = 𝔰.J₁ * g.val.valᴴ * 𝔰.J₁ := h
  calc g.val.val * 𝔰.J₁ * g.val.valᴴ = g.val.val * (𝔰.J₁ * g.val.valᴴ * 𝔰.J₁) * 𝔰.J₁ := by
        simp only [Matrix.mul_assoc, J₁_mul_self, Matrix.mul_one]
    _ = 𝔰.J₁ := by rw [← h2, hinv', Matrix.one_mul]

/-! ### Lemma 2.3: the `gramSection` blocks -/

/-- The matrix `X = (d₀ − 1) W⁻¹ − Z c'` (`W = Zᴴ`, `c' = sectionCoeff W Z`), column `last`. -/
lemma secX_last {Z : 𝔰.FrameMatrix} (hdet : Z.det ≠ 0) (i : Fin (𝔰.ϱ + 1)) :
    (((diagLast (𝔰 := 𝔰) 0 - 1) * Zᴴ⁻¹ - Z * sectionCoeff Zᴴ Z : 𝔰.FrameMatrix)) i (last 𝔰.ϱ) =
      (1 - invCorner Z * star (invCorner Z)) * Z i (last 𝔰.ϱ) := by
  have hZY : Z * Z⁻¹ = 1 := mul_nonsing_inv Z (isUnit_iff_ne_zero.2 hdet)
  have hrow := congrFun (congrFun hZY i) (last 𝔰.ϱ)
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at hrow
  simp [sectionCoeff, diagLast, Matrix.mul_apply, Fin.sum_univ_castSucc, ← conjTranspose_nonsing_inv,
    diagonal_apply, Matrix.one_apply, Matrix.sub_apply, invCorner, (castSucc_ne_last _).symm,
    ] at hrow ⊢
  cases i using lastCases <;>
    simp [(castSucc_ne_last _).symm, castSucc_ne_last] at hrow ⊢
  all_goals
    rw [show ∀ (f g : Fin 𝔰.ϱ → ℂ) (c : ℂ), ∑ x, f x * (g x * (1 - 2⁻¹) * c * 2) =
        (∑ x, f x * g x) * c from fun f g c => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    linear_combination (starRingEnd ℂ (Z⁻¹ (last 𝔰.ϱ) (last 𝔰.ϱ))) * hrow

lemma secX_cast {Z : 𝔰.FrameMatrix} (hdet : Z.det ≠ 0) (i : Fin (𝔰.ϱ + 1)) (a : Fin 𝔰.ϱ) :
    (((diagLast (𝔰 := 𝔰) 0 - 1) * Zᴴ⁻¹ - Z * sectionCoeff Zᴴ Z : 𝔰.FrameMatrix)) i a.castSucc =
      -(2⁻¹ * star (Z⁻¹ a.castSucc (last 𝔰.ϱ))) *
        ((if i = last 𝔰.ϱ then 1 else 0) + invCorner Z * Z i (last 𝔰.ϱ)) := by
  have hZY : Z * Z⁻¹ = 1 := mul_nonsing_inv Z (isUnit_iff_ne_zero.2 hdet)
  have hrow := congrFun (congrFun hZY i) (last 𝔰.ϱ)
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at hrow
  simp [sectionCoeff, diagLast, Matrix.mul_apply, Fin.sum_univ_castSucc, ← conjTranspose_nonsing_inv,
    diagonal_apply, Matrix.one_apply, Matrix.sub_apply, invCorner, (castSucc_ne_last _).symm] at hrow ⊢
  cases i using lastCases <;>
    simp [(castSucc_ne_last _).symm, castSucc_ne_last] at hrow ⊢
  all_goals
    rw [show ∀ (f g : Fin 𝔰.ϱ → ℂ) (c : ℂ), ∑ x, f x * (g x * (1 - 2⁻¹) * c) =
        (∑ x, f x * g x) * (2⁻¹ * c) from fun f g c => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
    linear_combination (2⁻¹ * starRingEnd ℂ (Z⁻¹ a.castSucc (last 𝔰.ϱ))) * hrow

lemma sectionMatrix_mul_dualFrameCols (Z : 𝔰.FrameMatrix) :
    sectionMatrix Z Zᴴ * 𝔰.dualFrameCols =
      (𝔰.frameCols * Zᴴ⁻¹ - sectionFrame Z Zᴴ * sectionCoeff Zᴴ Z) *
        diagLast (𝔰 := 𝔰) (1 - invCorner Z * invCorner Zᴴ).sqrt⁻¹ := by
  have hFF : 𝔰.frameColsᴴ * 𝔰.dualFrameCols = 0 := by
    ext i j; cases i using lastCases <;> cases j using lastCases <;>
      simp [inclMatrix, Matrix.mul_apply, Shape.besselFrame]
  have hDD : 𝔰.dualFrameColsᴴ * 𝔰.dualFrameCols = 1 := by
    ext i j; cases i using lastCases <;> cases j using lastCases <;>
      simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  simp only [sectionMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hFF, hDD,
    Matrix.mul_zero, Matrix.mul_one, add_zero]
  abel

lemma mul_diagLast_apply (M : 𝔰.FrameMatrix) (c : ℂ) (i j : Fin (𝔰.ϱ + 1)) :
    (M * diagLast (𝔰 := 𝔰) c) i j = M i j * snoc (α := fun _ ↦ ℂ) 1 c j := by
  simp [diagLast, Matrix.mul_diagonal]

/-- `𝔉(γ_Z) F' = ((d₀ − 1) W⁻¹ − Z c') diag(1, …, 1, ν⁻¹)`. -/
theorem fRows_gramSection_mul_dualFrameCols {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) :
    fRows (gramSection Z) * 𝔰.dualFrameCols =
      ((diagLast (𝔰 := 𝔰) 0 - 1) * Zᴴ⁻¹ - Z * sectionCoeff Zᴴ Z) *
        diagLast (𝔰 := 𝔰) ((√(oneSubNormSqInvCorner Z) : ℂ)⁻¹) := by
  have hS : 𝔰.frameColsᴴ * 𝔰.J₁ * sectionFrame Z Zᴴ = Z := by
    rw [← sectionMatrix_mul_frameCols]; exact frameCols_gram_sectionMatrix
  rw [fRows, coe_gramSection hZ, Matrix.mul_assoc, sectionMatrix_mul_dualFrameCols,
    sqrt_eq_sqrt_oneSubNormSqInvCorner hZ]
  simp only [Matrix.mul_sub, ← Matrix.mul_assoc]
  rw [frameCols_gram_frameCols, hS, Matrix.sub_mul]

lemma one_sub_invCorner_mul_star {Z : 𝔰.FrameMatrix} :
    1 - invCorner Z * star (invCorner Z) = ((oneSubNormSqInvCorner Z : ℝ) : ℂ) := by
  simp [oneSubNormSqInvCorner, Complex.mul_conj', ← Complex.ofReal_pow]

/-- **Lemma 2.3 (1)** (xi), the column `x_{k₀}`: `𝔎̂ e₀ = ν 𝔷̂`. -/
theorem fRows_gramSection_xk₀ {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) (i : Fin (𝔰.ϱ + 1)) :
    fRows (gramSection Z) i (𝔰.indexX₀ 𝔰.k₀) =
      (√(oneSubNormSqInvCorner Z) : ℂ) * Z i (last 𝔰.ϱ) := by
  have h := congrFun (congrFun (fRows_gramSection_mul_dualFrameCols hZ) i) (last 𝔰.ϱ)
  have hν := oneSubNormSqInvCorner_pos hZ
  have hν' : (√(oneSubNormSqInvCorner Z) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hν).ne'
  rw [mul_diagLast_apply, secX_last (mem_openCell.1 hZ).1, one_sub_invCorner_mul_star] at h
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply] at h
  rw [show ((oneSubNormSqInvCorner Z : ℝ) : ℂ) = (√(oneSubNormSqInvCorner Z) : ℂ) ^ 2 by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hν.le]] at h
  rw [h]; field_simp

/-- **Lemma 2.3 (2)** (xi): `𝔈̂ = −½ (e_n + ξ 𝔷̂) ηᴴ`, `η = (Z⁻¹)_{<n, n}`. -/
theorem fRows_gramSection_eStar {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) (i : Fin (𝔰.ϱ + 1))
    (a : Fin 𝔰.ϱ) :
    fRows (gramSection Z) i (eStar a) =
      -(2⁻¹ * starRingEnd ℂ (Z⁻¹ a.castSucc (last 𝔰.ϱ))) *
        ((if i = last 𝔰.ϱ then 1 else 0) + invCorner Z * Z i (last 𝔰.ϱ)) := by
  have h := congrFun (congrFun (fRows_gramSection_mul_dualFrameCols hZ) i) a.castSucc
  rw [mul_diagLast_apply, secX_cast (mem_openCell.1 hZ).1] at h
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply] at h
  rw [h]; ring

/-- **Lemma 2.3 (1)**, the other columns: `γ_Z` fixes `x_j` for `j ≠ k₀`, and `𝔉(γ_Z) x_j = 0`. -/
theorem fRows_gramSection_x_ne {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) {j : 𝔰.κ} (hj : j ≠ 𝔰.k₀)
    (i : Fin (𝔰.ϱ + 1)) : fRows (gramSection Z) i (𝔰.indexX₀ j) = 0 := by
  have h1 : ∀ b, 𝔰.frameCols (𝔰.indexX₀ j) b = 0 := by
    intro b; cases b using lastCases <;> simp [inclMatrix, Shape.besselFrame]
  have h2 : ∀ b, 𝔰.dualFrameCols (𝔰.indexX₀ j) b = 0 := by
    intro b; cases b using lastCases <;> simp [inclMatrix, hj]
  have hcol : ∀ c, sectionMatrix Z Zᴴ c (𝔰.indexX₀ j) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) c (𝔰.indexX₀ j) := by
    intro c; simp [sectionMatrix, Matrix.mul_apply, h1, h2]
  have hJ : ∀ d, 𝔰.J₁ d (𝔰.indexX₀ j) = if d = 𝔰.indexX₀ j then 1 else 0 := by
    intro d
    rcases d with a | (k | u) | a <;>
      simp [splitGram, middleGram, Floors.hyperbolicGram, Matrix.one_apply, fromBlocks]
    done
  rw [fRows, coe_gramSection hZ, Matrix.mul_apply]
  simp only [hcol, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
     Matrix.mul_apply, hJ]
  simp [conjTranspose_apply, h1]

/-- Row sums of `𝔈̂ Z_Eᴴ`: with `S_j = (Z Z⁻¹)_{j n} − Z_{jn} ξ`. -/
lemma eHat_mul_ZE_apply {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) (i j : Fin (𝔰.ϱ + 1)) :
    ∑ a : Fin 𝔰.ϱ, fRows (gramSection Z) i (eStar a) * starRingEnd ℂ (Z j a.castSucc) =
      -(2⁻¹ * ((if i = last 𝔰.ϱ then 1 else 0) + invCorner Z * Z i (last 𝔰.ϱ))) *
        starRingEnd ℂ ((if j = last 𝔰.ϱ then 1 else 0) - invCorner Z * Z j (last 𝔰.ϱ)) := by
  have hZY : Z * Z⁻¹ = 1 := mul_nonsing_inv Z (isUnit_iff_ne_zero.2 (mem_openCell.1 hZ).1)
  have hrow := congrFun (congrFun hZY j) (last 𝔰.ϱ)
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at hrow
  have hS : ((if j = last 𝔰.ϱ then 1 else 0) - invCorner Z * Z j (last 𝔰.ϱ)) =
      ∑ a : Fin 𝔰.ϱ, Z j a.castSucc * Z⁻¹ a.castSucc (last 𝔰.ϱ) := by
    rw [← hrow, invCorner]; ring
  rw [hS, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fRows_gramSection_eStar hZ, map_mul]; ring

/-- **Lemma 2.3 (3)** (xi): `𝔈̂ Z_Eᴴ − (𝔈̂ Z_Eᴴ)ᴴ = −(ξ 𝔷̂ e_nᴴ − ξ̄ e_n 𝔷̂ᴴ)`, i.e.
`skew(𝔈̂ Z_Eᴴ) = −½(ξ 𝔷̂ e_nᴴ − ξ̄ e_n 𝔷̂ᴴ)`; its top-left `ϱ × ϱ` block vanishes. -/
theorem skew_eHat_mul_ZE {Z : 𝔰.FrameMatrix} (hZ : Z ∈ 𝔰.openCell) (i j : Fin (𝔰.ϱ + 1)) :
    ∑ a : Fin 𝔰.ϱ, fRows (gramSection Z) i (eStar a) * starRingEnd ℂ (Z j a.castSucc) -
        starRingEnd ℂ (∑ a : Fin 𝔰.ϱ, fRows (gramSection Z) j (eStar a) *
          starRingEnd ℂ (Z i a.castSucc)) =
      -(invCorner Z * Z i (last 𝔰.ϱ) * (if j = last 𝔰.ϱ then 1 else 0) -
        starRingEnd ℂ (invCorner Z) * (if i = last 𝔰.ϱ then 1 else 0) *
          starRingEnd ℂ (Z j (last 𝔰.ϱ))) := by
  rw [eHat_mul_ZE_apply hZ, eHat_mul_ZE_apply hZ]
  split_ifs <;> simp only [map_mul, map_neg, map_add, map_sub, map_one, map_zero, map_inv₀,
    Complex.conj_conj, map_ofNat] <;> ring

/-! ### The base point `γ = s₀ γ_Z k₀` -/

/-- `|det Z|⁻² ≤ ρ^{12n}/𝗀`, since `𝗀 = |det Z|² ν² ≤ |det Z|²` and `ρ ≥ 1`. -/
lemma inv_norm_det_sq_le_T {P : Parameters} (D : Data P) (γ : D.shape.G₁)
    (hγ : 0 < gramDiscReal (realFrameGram γ)) : ‖(realFrameGram γ).det‖⁻¹ ^ 2 ≤ T D γ := by
  set Z := realFrameGram γ
  have hZ : Z ∈ D.shape.openCell := mem_openCell_iff.2 hγ
  have hdet := (mem_openCell.1 hZ).1
  have hg := gramDiscReal_eq_norm_det_sq_mul hdet
  have hν1 : oneSubNormSqInvCorner Z ≤ 1 := by
    unfold oneSubNormSqInvCorner; nlinarith [norm_nonneg (invCorner Z)]
  have hd : 0 < ‖Z.det‖ ^ 2 := by positivity
  have hle : gramDiscReal Z ≤ ‖Z.det‖ ^ 2 := by
    rw [hg]; exact mul_le_of_le_one_right hd.le hν1
  have hρ : 1 ≤ ρ D ^ (12 * n D) := one_le_pow₀ (one_le_pow₀ D.filling.one_le_b)
  unfold T
  rw [inv_pow, ← one_div]
  calc 1 / ‖Z.det‖ ^ 2 ≤ 1 / gramDiscReal Z := one_div_le_one_div_of_le hγ hle
    _ ≤ ρ D ^ (12 * n D) / gramDiscReal Z := div_le_div_of_nonneg_right hρ hγ.le

/-- `𝗀 ≤ ρ^{12n}` gives `1 ≤ T`. -/
lemma one_le_T_of {P : Parameters} (D : Data P) (γ : D.shape.G₁)
    (hγ : 0 < gramDiscReal (realFrameGram γ))
    (hg : gramDiscReal (realFrameGram γ) ≤ ρ D ^ (12 * n D)) : 1 ≤ T D γ := by
  unfold T; rw [le_div_iff₀ hγ, one_mul]; exact hg

/-! ### General-γ transport -/

/-- The slice of `γ = s₀ γ_Z k₀` is `k₀⁻¹ ·` (the slice of `γ_Z`). -/
theorem SliceBase.slice_iff {P : Parameters} {D : Data P} {γ : D.shape.G₁} (B : SliceBase D γ)
    (ρ' : ℝ) (z : D.shape.G₁) :
    (z ∈ frameBox ρ' ∧ besselLength (γ * z) ≤ ρ') ↔
      (B.k₀ * z ∈ frameBox ρ' ∧ besselLength (gramSection B.Z * (B.k₀ * z)) ≤ ρ') := by
  have h1 : frameVector (B.k₀ * z) = frameVector z := frameVector_mul_of_mem_besselFixer B.hk₀
  have h2 : besselLength (γ * z) = besselLength (gramSection B.Z * (B.k₀ * z)) := by
    conv_lhs => rw [B.eq]
    rw [show B.s₀ * gramSection B.Z * B.k₀ * z = B.s₀ * (gramSection B.Z * (B.k₀ * z)) by
      group, besselLength_besselS_mul B.hs₀]
  simp only [frameBox, Set.mem_ofPred_eq, h1, h2]

/-- The base point built by `exists_sliceBase` has `s₀` in the fixer, so `Z(γ) = Z`. -/
theorem exists_sliceBase_fixer {P : Parameters} (D : Data P) (γ : D.shape.G₁)
    (hγ : 0 < gramDiscReal (realFrameGram γ)) (hT : 1 ≤ T D γ) :
    ∃ B : SliceBase D γ, B.s₀ ∈ besselFixer ∧ B.Z = realFrameGram γ := by
  have hZ : realFrameGram γ ∈ D.shape.openCell := mem_openCell_iff.2 hγ
  obtain ⟨q, k, r, l, h⟩ := exists_eq_mul_gramSection_mul hZ rfl
  exact ⟨SliceBase.mk (realFrameGram γ) hZ (unipotentOf q * embedH k) (unipotentOf r * embedH l)⁻¹
    (mem_besselS_of_mem_besselFixer (mul_embedH_mem_besselFixer (unipotentOf_mem_besselU0 q) k))
    (inv_mem (mul_embedH_mem_besselFixer (unipotentOf_mem_besselU0 r) l))
    h (inv_norm_det_sq_le_T D γ hγ) hT,
    mul_embedH_mem_besselFixer (unipotentOf_mem_besselU0 q) k, rfl⟩

end New.Strip34.Cover
