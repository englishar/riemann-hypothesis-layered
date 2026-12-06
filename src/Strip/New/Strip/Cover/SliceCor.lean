module

import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic.Monotonicity.Lemmas
import Strip.Lib.DiscreteSeries.Bruhat.ComplexPlace
public import Strip.New.Strip.Cover.SliceBase
public import Strip.New.Strip.Cover.SliceN
public import Strip.New.Strip.ShearHaar
public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

set_option autoImplicit false

/-! # Cover (part 3): Corollary 2.4 pieces and `one_le_T` on a nonempty slice

Cor 2.4.

* `exists_besselS_norm_lt` (R1, strict): `besselLength y ≤ ρ` gives `s ∈ besselS` with `‖s y‖ < ρ`;
  `exists_besselU_mul_norm_lt` (R2): `s = u h`, `u ∈ besselU`, `h ∈ besselH`.
* `mul_frameCols_of_mem_besselU`: `w F = F · frameMatrix w`; `frameMatrix w` is upper unitriangular
  (`frameMatrix_lower`, `frameMatrix_diag`, `det_frameMatrix`), so `L_w = (frameMatrix w)^{−ᴴ}` is
  lower unitriangular with inverse `(frameMatrix w)ᴴ`.
* `fRows_besselU_mul_H`: `𝔉(u h g) = L_u 𝔉(g)`.
* `rowGS_mul_of_lowerUnitri` (row Gram–Schmidt lengths are `N⁻`-invariant) and `rowGS_le_norm_row`.
* **Cor 2.4, last claim**: `rowGS_frameGram_le_of_slice` (`π̂_a ≤ √n ρ²`),
  `norm_det_frameGram_le_of_slice` (`|det Z| ≤ n! ρ^{2n}`).
* **`one_le_T_of_slice`**, and the base point from a nonempty slice: `exists_sliceBase_of_slice`,
  `exists_sliceBase_fixer_of_slice` (no `hT` hypothesis).
-/

@[expose] public section

noncomputable section
open Matrix Fin Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar InnerProductSpace

variable {𝔰 : Shape}

/-! ### The infimum defining `besselLength` (R1, R2) -/

/-- **R1**: `besselLength y ≤ ρ` gives some `s ∈ besselS` with `‖s y‖ < ρ` (strict). -/
theorem exists_besselS_norm_lt {y : 𝔰.G₁} {ρ' : ℝ} (h : besselLength y ≤ ρ') :
    ∃ s ∈ besselS, ‖(s * y).val.val‖ < ρ' := by
  have hlt : (⨅ s : (besselS : Subgroup 𝔰.G₁), (‖(s.val * y).val.val‖ + 1)) < ρ' + 1 := by
    have : besselLength y < ρ' + 1 := by linarith
    simpa [besselLength] using this
  obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨s.val, s.property, by linarith⟩

/-- **R2**: the minimiser can be taken as `u h` with `u ∈ besselU`, `h ∈ besselH`. -/
theorem exists_besselU_mul_norm_lt {y : 𝔰.G₁} {ρ' : ℝ} (h : besselLength y ≤ ρ') :
    ∃ u ∈ besselU, ∃ k ∈ besselH, ‖(u * k * y).val.val‖ < ρ' := by
  obtain ⟨s, hs, hlt⟩ := exists_besselS_norm_lt h
  obtain ⟨u, hu, k, hk, rfl⟩ := New.mem_besselS.1 hs
  exact ⟨u, hu, k, hk, hlt⟩

/-! ### `w F = F · frameMatrix w` for `w ∈ besselU` -/

lemma frameMatrix_lower {u : 𝔰.G₁} (hu : u ∈ besselU) {a b : Fin (𝔰.ϱ + 1)} (h : b < a) :
    frameMatrix u a b = 0 := by
  rw [frameMatrix_unitriangular hu a b h.le, Matrix.one_apply_ne h.ne']

lemma frameMatrix_diag {u : 𝔰.G₁} (hu : u ∈ besselU) (a : Fin (𝔰.ϱ + 1)) :
    frameMatrix u a a = 1 := by
  rw [frameMatrix_unitriangular hu a a le_rfl, Matrix.one_apply_eq]

lemma det_frameMatrix {u : 𝔰.G₁} (hu : u ∈ besselU) : (frameMatrix u).det = 1 := by
  refine (Matrix.det_of_upperTriangular (M := frameMatrix u) (fun i j h => frameMatrix_lower hu h)).trans ?_
  simp [frameMatrix_diag hu]

lemma mul_frameCols_eq_submatrix (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :
    M * 𝔰.frameCols = M.submatrix id 𝔰.besselFrame := by
  ext i j
  simp only [inclMatrix, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `w F = F · frameMatrix w` for `w ∈ besselU`. -/
theorem mul_frameCols_of_mem_besselU {u : 𝔰.G₁} (hu : u ∈ besselU) :
    u.val.val * 𝔰.frameCols = 𝔰.frameCols * frameMatrix u := by
  have h := submatrix_mul_besselFrame hu (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) id
  have h1 := mul_frameCols_eq_submatrix (𝔰 := 𝔰) 1
  rw [Matrix.one_mul] at h1 h
  rw [mul_frameCols_eq_submatrix, h, ← h1]

/-- `L_w⁻¹ = (frameMatrix w)ᴴ` is lower unitriangular. -/
lemma conjTranspose_frameMatrix_upper {u : 𝔰.G₁} (hu : u ∈ besselU) {a b : Fin (𝔰.ϱ + 1)}
    (h : a < b) : (frameMatrix u)ᴴ a b = 0 := by
  simp [conjTranspose_apply, frameMatrix_lower hu h]

lemma conjTranspose_frameMatrix_diag {u : 𝔰.G₁} (hu : u ∈ besselU) (a : Fin (𝔰.ϱ + 1)) :
    (frameMatrix u)ᴴ a a = 1 := by
  simp [conjTranspose_apply, frameMatrix_diag hu]

/-- **Lemma 1.1 for `besselS`** (R2): `𝔉(u h g) = L_u 𝔉(g)`, `L_u = (frameMatrix u)^{−ᴴ}`. -/
theorem fRows_besselU_mul_H {u k : 𝔰.G₁} (hu : u ∈ besselU) (hk : k ∈ besselH) (g : 𝔰.G₁) :
    fRows (u * k * g) = ((frameMatrix u)ᴴ)⁻¹ * fRows g := by
  rw [mul_assoc, fRows_mul_of_mul_frameCols (mul_frameCols_of_mem_besselU hu)
    (by rw [det_frameMatrix hu]; exact isUnit_one), fRows_fixer_mul (mem_besselFixer_of_mem_besselH hk)]

/-! ### Row Gram–Schmidt lengths -/

/-- Row Gram–Schmidt lengths are invariant under left multiplication by `N⁻`. -/
theorem rowGS_mul_of_lowerUnitri {m p : ℕ} {L : Matrix (Fin m) (Fin m) ℂ}
    (hL : ∀ a b, a < b → L a b = 0) (hd : ∀ a, L a a = 1) (A : Matrix (Fin m) (Fin p) ℂ) :
    rowGS (L * A) = rowGS A := by
  have hgs : gramSchmidt ℂ (rowVec (L * A)) = gramSchmidt ℂ (rowVec A) := by
    apply New.gramSchmidt_eq_of_sub_mem_span
    intro b
    have hsum : rowVec (L * A) b - rowVec A b = ∑ a ∈ Finset.Iio b, L b a • rowVec A a := by
      have hrow : ∀ j, (L * A) b j - A b j = ∑ a ∈ Finset.Iio b, L b a * A a j := by
        intro j
        rw [Matrix.mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ b), hd, one_mul,
          add_sub_cancel_right]
        refine (Finset.sum_subset (fun a ha => ?_) (fun a ha hna => ?_)).symm
        · exact Finset.mem_erase.2 ⟨(Finset.mem_Iio.1 ha).ne, Finset.mem_univ _⟩
        · have hne : a ≠ b := (Finset.mem_erase.1 ha).1
          have : b < a := lt_of_le_of_ne (not_lt.1 (by simpa using hna)) hne.symm
          rw [hL b a this, zero_mul]
      ext j
      simp only [rowVec, PiLp.sub_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hrow j
    rw [hsum]
    exact Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, Finset.mem_Iio.1 ha, rfl⟩)
  funext a; simp only [rowGS, gsRow, hgs]

/-- A row Gram–Schmidt length is at most the row norm. -/
theorem rowGS_le_norm_row {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℂ) (a : Fin m) :
    rowGS A a ≤ ‖rowVec A a‖ := by
  have h := inner_gramSchmidt_eq_norm_sq (𝕜 := ℂ) (rowVec A) a
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (gramSchmidt ℂ (rowVec A) a) (rowVec A a)
  rw [h] at h2
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at h2
  unfold rowGS gsRow
  nlinarith [norm_nonneg (gramSchmidt ℂ (rowVec A) a), norm_nonneg (rowVec A a)]

/-! ### Cor 2.4: the pivots of `Z` on a nonempty slice -/

/-- On a slice point the frame Gram matrix is `Mᴴ Z'` with `M` upper unitriangular and every entry of
`Z'` at most `ρ²`. -/
theorem exists_frameGram_eq_of_slice {γ z : 𝔰.G₁} {ρ' : ℝ} (hz : z ∈ frameBox ρ')
    (hlen : besselLength (γ * z) ≤ ρ') :
    ∃ u : 𝔰.G₁, u ∈ besselU ∧ ∃ Z' : 𝔰.FrameMatrix, realFrameGram γ = (frameMatrix u)ᴴ * Z' ∧
      ∀ a b, ‖Z' a b‖ ≤ ρ' ^ 2 := by
  obtain ⟨u, hu, k, hk, hlt⟩ := exists_besselU_mul_norm_lt hlen
  set γ' := u * k * γ
  refine ⟨u, hu, realFrameGram γ', ?_, fun a b => ?_⟩
  · rw [← (realFrameGram_mul_of_mem_besselFixer (γ := γ) (mem_besselFixer_of_mem_besselH hk)).1,
      realFrameGram_eq_frameMatrix_mul (k * γ) hu]
    simp only [γ', mul_assoc]
  · have h := norm_realFrameGram_le_mul (γ := γ') (y := γ' * z) a b
    rw [inv_mul_cancel_left] at h
    have h1 : ‖frameVector (γ' * z) a‖ ≤ ρ' :=
      (norm_frameVector_le a).trans (by simpa [γ', mul_assoc] using hlt.le)
    have h2 : ‖frameVector z b‖ ≤ ρ' := hz b
    have h0 : 0 ≤ ‖frameVector (γ' * z) a‖ := norm_nonneg _
    calc _ ≤ _ := h
      _ ≤ ρ' * ρ' := mul_le_mul h1 h2 (norm_nonneg _) (h0.trans h1)
      _ = ρ' ^ 2 := by ring

/-- **Cor 2.4** (xi), last claim: `π̂_a = d_a(Z) ≤ √n ρ²` whenever the slice is nonempty. -/
theorem rowGS_frameGram_le_of_slice {γ z : 𝔰.G₁} {ρ' : ℝ} (hz : z ∈ frameBox ρ')
    (hlen : besselLength (γ * z) ≤ ρ') (a : Fin (𝔰.ϱ + 1)) :
    rowGS (realFrameGram γ) a ≤ √((𝔰.ϱ + 1 : ℕ) : ℝ) * ρ' ^ 2 := by
  obtain ⟨u, hu, Z', hZ, hb⟩ := exists_frameGram_eq_of_slice hz hlen
  rw [hZ, rowGS_mul_of_lowerUnitri (fun a b h => conjTranspose_frameMatrix_upper hu h)
    (conjTranspose_frameMatrix_diag hu)]
  refine (rowGS_le_norm_row Z' a).trans ?_
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (by positivity : 0 ≤ ρ' ^ 2), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j, ‖(rowVec Z' a).ofLp j‖ ^ 2 ≤ ∑ _j : Fin (𝔰.ϱ + 1), (ρ' ^ 2) ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (by simpa [rowVec] using hb a j) 2
    _ = _ := by simp

/-- `|det Z| ≤ n! ρ^{2n}` whenever the slice is nonempty. -/
theorem norm_det_frameGram_le_of_slice {γ z : 𝔰.G₁} {ρ' : ℝ} (hz : z ∈ frameBox ρ')
    (hlen : besselLength (γ * z) ≤ ρ') :
    ‖(realFrameGram γ).det‖ ≤ ((𝔰.ϱ + 1).factorial : ℝ) * (ρ' ^ 2) ^ (𝔰.ϱ + 1) := by
  obtain ⟨u, hu, Z', hZ, hb⟩ := exists_frameGram_eq_of_slice hz hlen
  have hdet : ((frameMatrix u)ᴴ).det = 1 := by rw [det_conjTranspose, det_frameMatrix hu, star_one]
  rw [hZ, det_mul, hdet, one_mul]
  have := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (‖·‖ : ℂ → ℝ)) (A := Z') hb
  simpa [nsmul_eq_mul] using this

/-- **`one_le_T` on a nonempty slice**: `𝗀 ≤ |det Z|² ≤ (n! ρ^{2n})² ≤ ρ^{6n} ≤ ρ^{12n}`. -/
theorem one_le_T_of_slice {P : Parameters} (D : Data P) (γ : D.shape.G₁)
    (hγ : 0 < gramDiscReal (realFrameGram γ)) {z : D.shape.G₁} (hz : z ∈ frameBox (ρ D))
    (hlen : besselLength (γ * z) ≤ ρ D) : 1 ≤ T D γ := by
  have hZ : realFrameGram γ ∈ D.shape.openCell := mem_openCell_iff.2 hγ
  have hρ1 : 1 ≤ ρ D := one_le_pow₀ D.filling.one_le_b
  have hb : (D.shape.ϱ + 1 : ℕ) ≤ D.filling.b := D.filling.succ_le_b
  have hnρ : ((D.shape.ϱ + 1 : ℕ) : ℝ) ≤ ρ D :=
    hb.trans (le_self_pow₀ D.filling.one_le_b (by simp [n]))
  have hdet := norm_det_frameGram_le_of_slice hz hlen
  set m := D.shape.ϱ + 1
  have hfac : ((m.factorial : ℕ) : ℝ) ≤ ρ D ^ m := by
    calc ((m.factorial : ℕ) : ℝ) ≤ ((m ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow m
      _ = ((m : ℕ) : ℝ) ^ m := by push_cast; ring
      _ ≤ ρ D ^ m := pow_le_pow_left₀ (by positivity) hnρ m
  have hdet' : ‖(realFrameGram γ).det‖ ≤ ρ D ^ (3 * m) := by
    calc _ ≤ _ := hdet
      _ ≤ ρ D ^ m * (ρ D ^ 2) ^ m := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ρ D ^ (3 * m) := by ring
  have hnm : n D = m := rfl
  refine one_le_T_of D γ hγ ?_
  rw [gramDiscReal_eq_norm_det_sq_mul (mem_openCell.1 hZ).1]
  have hν : oneSubNormSqInvCorner (realFrameGram γ) ≤ 1 := by
    unfold oneSubNormSqInvCorner; nlinarith [norm_nonneg (invCorner (realFrameGram γ))]
  calc ‖(realFrameGram γ).det‖ ^ 2 * oneSubNormSqInvCorner (realFrameGram γ)
      ≤ ‖(realFrameGram γ).det‖ ^ 2 := mul_le_of_le_one_right (by positivity) hν
    _ ≤ (ρ D ^ (3 * m)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdet' 2
    _ = ρ D ^ (6 * m) := by ring
    _ ≤ ρ D ^ (12 * n D) := pow_le_pow_right₀ hρ1 (by rw [hnm]; omega)

theorem exists_sliceBase_fixer_of_slice {P : Parameters} (D : Data P) (γ : D.shape.G₁)
    (hγ : 0 < gramDiscReal (realFrameGram γ))
    (hslice : ∃ z ∈ frameBox (ρ D), besselLength (γ * z) ≤ ρ D) :
    ∃ B : SliceBase D γ, B.s₀ ∈ besselFixer ∧ B.Z = realFrameGram γ := by
  obtain ⟨z, hz, hlen⟩ := hslice
  exact exists_sliceBase_fixer D γ hγ (one_le_T_of_slice D γ hγ hz hlen)

end New.Strip34.Cover
