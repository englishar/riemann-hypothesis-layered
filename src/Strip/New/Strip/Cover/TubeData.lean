module

public import Strip.New.Strip.Cover.LiftNet
public import Strip.New.Strip.Cover.SliceCor

set_option autoImplicit false

/-! # The tube data of a class lift (route A)

* `exists_besselU_gs`: some `u ∈ besselU` makes the frame Gram of `u γ` the Gram–Schmidt rows
  `G` of `Z = realFrameGram γ` (`Z = L_Z G`, `frameMatrix u = L_Zᴴ`).
* `exists_shift_gs`: the shift data `γ t_x = s γ_G k_x` at the base `Z₀ = G`.
-/

@[expose] public section

noncomputable section

open Matrix Fin Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

/-- The Gram–Schmidt rows of `Z` as a matrix. -/
def gsMat (Z : 𝔰.FrameMatrix) : 𝔰.FrameMatrix := Matrix.of fun a j ↦ (gsRow Z a).ofLp j

lemma eq_gsL_mul_gsMat (Z : 𝔰.FrameMatrix) : Z = gsL Z * gsMat Z := by
  ext b j
  rw [A_eq_mul Z b j, Matrix.mul_apply]; rfl

lemma gsL_lower (Z : 𝔰.FrameMatrix) {a b : Fin (𝔰.ϱ + 1)} (h : a < b) : gsL Z a b = 0 := by
  simp [gsL, not_lt.2 h.le, h.ne']

lemma gsL_diag (Z : 𝔰.FrameMatrix) (a : Fin (𝔰.ϱ + 1)) : gsL Z a a = 1 := by
  simp [gsL]

lemma det_gsL (Z : 𝔰.FrameMatrix) : (gsL Z).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (fun i j h ↦ gsL_lower Z h)]
  simp [gsL_diag]

/-- **Row Gram–Schmidt by `besselU`**: `realFrameGram (u γ) = gsMat (realFrameGram γ)`, and the open
cell is preserved. -/
theorem exists_besselU_gs (γ : 𝔰.G₁) (hγ : realFrameGram γ ∈ 𝔰.openCell) :
    ∃ u ∈ besselU, realFrameGram (u * γ) = gsMat (realFrameGram γ) ∧
      gsMat (realFrameGram γ) ∈ 𝔰.openCell := by
  set Z := realFrameGram γ
  obtain ⟨u, hu, hM⟩ : ∃ u ∈ besselU, frameMatrix u = (gsL Z)ᴴ :=
    exists_mem_besselU_frameMatrix_eq (N := 1) fun a b hba ↦ by
      rw [conjTranspose_apply]
      rcases hba.lt_or_eq with h | rfl
      · rw [gsL_lower Z h, Matrix.one_apply_ne h.ne']; simp
      · rw [gsL_diag, Matrix.one_apply_eq]; simp
  have h1 := realFrameGram_eq_frameMatrix_mul γ hu
  rw [hM, conjTranspose_conjTranspose] at h1
  have hL : IsUnit (gsL Z) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_gsL]; exact isUnit_one)
  have hG : realFrameGram (u * γ) = gsMat Z := by
    have h2 := eq_gsL_mul_gsMat Z
    exact hL.mul_left_cancel (h1.symm.trans h2)
  refine ⟨u, hu, hG, ?_⟩
  rw [← hG, mem_openCell_iff]
  have hd := Filling.frameDisc_frameGram_inv_mul_mul_of_mem_besselU (γ := u * γ) hu (one_mem _) 1
  rw [inv_mul_cancel_left, mul_one] at hd
  change frameDisc 1 (realFrameGram γ) = frameDisc 1 (realFrameGram (u * γ)) at hd
  have := (mem_openCell_iff.1 hγ)
  unfold gramDiscReal at this ⊢
  rwa [← hd]

end New.Strip34.Cover
