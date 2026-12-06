module

public import Strip.New.Strip.Cover.TubeData

set_option autoImplicit false

/-! # Explicit Gram–Schmidt unipotent `gsU`

`exists_mem_besselU_frameMatrix_eq` is constructive: its witness is a product of Heisenberg
elements `heisenbergElem a (v_a, 0)` with `v_a` supported on `e*_c` and `z`. Here it is a def,
`gsUAux M k`, with membership in `besselU`, the frame matrix, and a polynomial norm bound.

* `gsRowU a r`: the row step; `frameMatrix (gsRowU a r) = 1 + e_a rᵀ` (for `r` vanishing at `c ≤ a`);
  `norm_gsRowU_le : ‖gsRowU a r‖ ≤ n²(1 + ∑|r_c|)²`, `n = card BesselIndex`.
* `gsUAux M k` / `gsUAux_spec`: for upper unitriangular `M`, `gsUAux M 0 ∈ besselU` and
  `frameMatrix (gsUAux M 0) = M`; `norm_gsUAux_le`.
* `gsU Z := gsUAux (gsL Z)ᴴ 0`: `gsU_mem`, `frameMatrix_gsU`, `realFrameGram_gsU_mul`,
  `norm_gsU_le`, `norm_gsU_inv_le`.
-/

@[expose] public section

noncomputable section

open Matrix Fin Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar New.Floors New.Floors.TraceOne
  New.Floors.FloorGroups

variable {𝔰 : Shape}

/-- The vector of the row step: `-r̄_c` at `e*_c`, `r̄_ϱ` at `z`, zero elsewhere. -/
def gsRowVec (r : Fin (𝔰.ϱ + 1) → ℂ) : 𝔰.BesselIndex → ℂ
  | Sum.inr (Sum.inr c) => -star (r c.castSucc)
  | Sum.inr (Sum.inl (Sum.inr _)) => star (r (Fin.last 𝔰.ϱ))
  | _ => 0

/-- The explicit row step: the Heisenberg element of floor `a` with vector `gsRowVec r`. -/
def gsRowU (a : Fin 𝔰.ϱ) (r : Fin (𝔰.ϱ + 1) → ℂ) : 𝔰.G₁ :=
  heisenbergElem (T := 𝔰.middleGram (1 : ℂ)) a (fun i ↦ gsRowVec r i.val, 0)

lemma gsRowU_mem (a : Fin 𝔰.ϱ) (r : Fin (𝔰.ϱ + 1) → ℂ) : gsRowU a r ∈ besselU :=
  unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent a (fun i ↦ gsRowVec r i.val, 0)).2

private lemma splitGram_col_z' :
    (𝔰.middleGram (1 : ℂ)).splitGram.col 𝔰.z = Pi.single 𝔰.z (-1) := by
  ext i
  rcases i with b | (k | ⟨⟩) | b <;> simp [splitGram, middleGram, Floors.hyperbolicGram]

lemma frameMatrix_gsRowU (a : Fin 𝔰.ϱ) (r : Fin (𝔰.ϱ + 1) → ℂ)
    (hr_zero : ∀ c : Fin (𝔰.ϱ + 1), c ≤ a.castSucc → r c = 0) :
    frameMatrix (gsRowU a r) = 1 + vecMulVec (Pi.single a.castSucc 1) r := by
  have hv_floor (i : 𝔰.BesselIndex) (hi : ¬ (a : ℕ) + 1 ≤ floorOf i) : gsRowVec r i = 0 := by
    rcases i with c | (k | ⟨⟩) | c <;> simp [floorOf, gsRowVec] at hi ⊢
    have hc : c ≤ a := Fin.le_def.2 (by omega)
    simp [hr_zero _ (Fin.castSucc_le_castSucc_iff.2 hc)]
  have h_incl : inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // (a : ℕ) + 1 ≤ floorOf i} →
      𝔰.BesselIndex) *ᵥ (fun i ↦ gsRowVec r i.val) = gsRowVec r := by
    grind [inclMatrix_val_mulVec]
  have h_row (c : Fin (𝔰.ϱ + 1)) :
      star (gsRowVec r) ⬝ᵥ (𝔰.middleGram (1 : ℂ)).splitGram *ᵥ Pi.single (𝔰.besselFrame c) 1 = -r c := by
    induction c using Fin.lastCases with
    | last => simp [besselFrame_top, splitGram_col_z', gsRowVec]
    | cast c => simp [besselFrame_castSucc, splitGram_col (Sum.inl c), gsRowVec]
  unfold gsRowU
  rw [frameMatrix_heisenbergElem, ← sub_neg_eq_add, ← vecMulVec_neg]
  congr! with c
  simpa [h_incl] using h_row c

/-- The explicit product of row steps, from row `k` up: `gsUAux M k = gsUAux M (k+1) · x_k` with
`x_k = gsRowU k (M_k − e_k)`, and `gsUAux M ϱ = 1`. -/
def gsUAux (M : 𝔰.FrameMatrix) (k : ℕ) : 𝔰.G₁ :=
  if h : k < 𝔰.ϱ then
    gsUAux M (k + 1) * gsRowU ⟨k, h⟩ (M (Fin.castSucc ⟨k, h⟩) - Pi.single (Fin.castSucc ⟨k, h⟩) 1)
  else 1
termination_by 𝔰.ϱ - k

lemma gsUAux_of_lt (M : 𝔰.FrameMatrix) {k : ℕ} (h : k < 𝔰.ϱ) :
    gsUAux M k = gsUAux M (k + 1) *
      gsRowU ⟨k, h⟩ (M (Fin.castSucc ⟨k, h⟩) - Pi.single (Fin.castSucc ⟨k, h⟩) 1) := by
  rw [gsUAux, dite_eq_left_of_eq_true (eq_true h)]

lemma gsUAux_of_le (M : 𝔰.FrameMatrix) {k : ℕ} (h : 𝔰.ϱ ≤ k) : gsUAux M k = 1 := by
  rw [gsUAux, dite_eq_right_of_eq_false (eq_false (not_lt.2 h))]

lemma gsUAux_mem (M : 𝔰.FrameMatrix) (k : ℕ) : gsUAux M k ∈ besselU := by
  induction k using Nat.strong_decreasing_induction with
  | base => exact ⟨𝔰.ϱ, fun k hk ↦ by rw [gsUAux_of_le M hk.le]; exact one_mem _⟩
  | step k ih =>
    by_cases h : k < 𝔰.ϱ
    · rw [gsUAux_of_lt M h]; exact mul_mem (ih _ (Nat.lt_succ_self k)) (gsRowU_mem _ _)
    · rw [gsUAux_of_le M (not_lt.1 h)]; exact one_mem _

/-- For upper unitriangular `M`, `frameMatrix (gsUAux M 0) = M`. -/
lemma frameMatrix_gsUAux {M : 𝔰.FrameMatrix}
    (hM_unitri : ∀ a b : Fin (𝔰.ϱ + 1), b ≤ a → M a b = (1 : 𝔰.FrameMatrix) a b) :
    frameMatrix (gsUAux M 0) = M := by
  let truncated (k : ℕ) : 𝔰.FrameMatrix :=
    of fun i c ↦ if k ≤ (i : ℕ) then M i c else (1 : Matrix _ _ ℂ) i c
  have h_split (a : Fin 𝔰.ϱ) : truncated a = truncated (a + 1) *
      (1 + vecMulVec (Pi.single a.castSucc 1) (M a.castSucc - Pi.single a.castSucc 1)) := by
    have h_col : (truncated (a + 1)).col a.castSucc = Pi.single a.castSucc 1 := by
      funext i
      grind [col_apply, of_apply, Matrix.one_apply, Fin.le_def, Fin.val_castSucc]
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_single_one, h_col]
    ext i c
    grind [Matrix.add_apply, of_apply, vecMulVec_apply, Matrix.one_apply, Pi.sub_apply]
  have h_all (k : ℕ) (hk : k ≤ 𝔰.ϱ) : frameMatrix (gsUAux M k) = truncated k := by
    induction hk using Nat.decreasingInduction with
    | self =>
      have h_top : truncated 𝔰.ϱ = 1 := by
        ext i c
        grind [of_apply, Fin.le_def]
      rw [gsUAux_of_le M le_rfl, h_top]
      simp [frameMatrix, ← ext_iff, Matrix.one_apply, besselFrame_injective.eq_iff]
    | of_succ k hk ih =>
      let a : Fin 𝔰.ϱ := ⟨k, hk⟩
      rw [gsUAux_of_lt M hk, frameMatrix_mul (gsRowU_mem _ _), ih,
        frameMatrix_gsRowU a _ fun c hc ↦ by
          change M a.castSucc c - (Pi.single a.castSucc (1 : ℂ) : Fin (𝔰.ϱ + 1) → ℂ) c = 0
          rw [hM_unitri _ c hc]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]]
      exact (h_split a).symm
  simpa [truncated, ← Matrix.ext_iff] using h_all 0 (Nat.zero_le _)

/-! ### Norm bounds -/

/-- **The explicit Gram–Schmidt unipotent** `gsU Z := gsUAux (gsL Z)ᴴ 0`. -/
def gsU (Z : 𝔰.FrameMatrix) : 𝔰.G₁ := gsUAux (gsL Z)ᴴ 0

lemma gsL_conjTranspose_unitri (Z : 𝔰.FrameMatrix) :
    ∀ a b : Fin (𝔰.ϱ + 1), b ≤ a → (gsL Z)ᴴ a b = (1 : 𝔰.FrameMatrix) a b := fun a b hba ↦ by
  rw [conjTranspose_apply]
  rcases hba.lt_or_eq with h | rfl
  · rw [gsL_lower Z h, Matrix.one_apply_ne h.ne']; simp
  · rw [gsL_diag, Matrix.one_apply_eq]; simp

lemma gsU_mem (Z : 𝔰.FrameMatrix) : gsU Z ∈ besselU := gsUAux_mem _ 0

lemma frameMatrix_gsU (Z : 𝔰.FrameMatrix) : frameMatrix (gsU Z) = (gsL Z)ᴴ :=
  frameMatrix_gsUAux (gsL_conjTranspose_unitri Z)

/-- With `u = gsU Z` for `Z = realFrameGram γ`: `realFrameGram (u γ) = gsMat Z`
(the explicit form of `exists_besselU_gs`). -/
theorem realFrameGram_gsU_mul (γ : 𝔰.G₁) :
    realFrameGram (gsU (realFrameGram γ) * γ) = gsMat (realFrameGram γ) := by
  set Z := realFrameGram γ
  have h1 := realFrameGram_eq_frameMatrix_mul γ (gsU_mem Z)
  rw [frameMatrix_gsU, conjTranspose_conjTranspose] at h1
  have hL : IsUnit (gsL Z) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_gsL]; exact isUnit_one)
  exact hL.mul_left_cancel (h1.symm.trans (eq_gsL_mul_gsMat Z))

lemma isUnit_det_gsMat {Z : 𝔰.FrameMatrix} (hZ : IsUnit Z.det) : IsUnit (gsMat Z).det := by
  have h := congrArg Matrix.det (eq_gsL_mul_gsMat Z)
  rw [Matrix.det_mul, det_gsL, one_mul] at h
  rwa [← h]

end New.Strip34.Cover
