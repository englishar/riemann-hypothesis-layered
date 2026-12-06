module

public import Strip.New.Strip.Cover.SepGram

set_option autoImplicit false

/-! # `J` is invariant under unit lower-triangular row operations

* `leadGram_LU_mul`: for `L` lower unitriangular, the leading Gram minors of `L M` and `M` agree
  (`(LMMᴴLᴴ)_{<b} = L_{<b}(MMᴴ)_{<b}L_{<b}ᴴ`, `det L_{<b} = 1`).
* **`shearJ_LU_mul`**, **`shearJ_lam_inv_mul`**: `J(L M) = J(M)`, in particular `J(Λ⁻¹M) = J(M)`.
  So `J(𝒜̂) = J(Λ⁻¹𝒜̂)`, and the finite-rank expansion may be taken at the normalised point
  (`tdC1`/`tdC2`).
-/

@[expose] public section

noncomputable section
open Matrix

namespace New.Strip34.Cover
open New.ShearHaar

variable {ϱ : ℕ}

lemma sum_fin_lt {β : Type*} [AddCommMonoid β] (b : Fin ϱ) (f : Fin ϱ → β)
    (hf : ∀ c, ¬ c < b → f c = 0) : ∑ c, f c = ∑ c : {c : Fin ϱ // c < b}, f c := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· < b)) (by simp) f]
  exact (Finset.sum_subset (Finset.filter_subset _ _)
    (fun c _ hc ↦ hf c (by simpa using hc))).symm

lemma IsLU.eq_zero_of_lt {L : Mat ϱ} (hL : IsLU L) {i c : Fin ϱ} (h : i < c) : L i c = 0 := by
  have := hL i c (not_lt.2 h.le)
  simpa [Matrix.sub_apply, Matrix.one_apply, h.ne] using this

lemma IsLU.diag {L : Mat ϱ} (hL : IsLU L) (i : Fin ϱ) : L i i = 1 := by
  have := hL i i (lt_irrefl i)
  simpa [Matrix.sub_apply, sub_eq_zero] using this

theorem leadGram_LU_mul {p : ℕ} {L : Mat ϱ} (hL : IsLU L) (M : Matrix (Fin ϱ) (Fin p) ℂ)
    (b : Fin ϱ) : leadGram (L * M) b = leadGram M b := by
  unfold leadGram
  set e : {a : Fin ϱ // a < b} → Fin ϱ := Subtype.val
  set Lb := L.submatrix e e
  have hsub : ((L * M) * (L * M)ᴴ).submatrix e e = Lb * (M * Mᴴ).submatrix e e * Lbᴴ := by
    have hassoc : (L * M) * (L * M)ᴴ = L * (M * Mᴴ) * Lᴴ := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc]
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, conjTranspose_apply, Lb, e]
    rw [sum_fin_lt b _ (fun d hd ↦ by
      rw [IsLU.eq_zero_of_lt hL (lt_of_lt_of_le j.2 (not_lt.1 hd)), star_zero, mul_zero])]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    rw [sum_fin_lt b _ (fun c hc ↦ by
      rw [IsLU.eq_zero_of_lt hL (lt_of_lt_of_le i.2 (not_lt.1 hc)), zero_mul])]
  have hdet : Lb.det = 1 := by
    have hT : Lb.BlockTriangular OrderDual.toDual := fun i j hij ↦
      IsLU.eq_zero_of_lt hL (show i.1 < j.1 from by simpa using hij)
    rw [det_of_lowerTriangular Lb hT]
    exact Finset.prod_eq_one fun i _ ↦ IsLU.diag hL i.1
  rw [hsub, det_mul, det_mul, det_conjTranspose, hdet, star_one, one_mul, mul_one]

/-- **`J(L M) = J(M)`** for lower unitriangular `L`. -/
theorem shearJ_LU_mul {p : ℕ} {L : Mat ϱ} (hL : IsLU L) (M : Matrix (Fin ϱ) (Fin p) ℂ) :
    shearJ (L * M) = shearJ M := by
  have h := shearJ_eq_prod_leadGram (L * M)
  rw [Finset.prod_congr rfl fun b _ ↦ leadGram_LU_mul hL M b, ← shearJ_eq_prod_leadGram] at h
  exact_mod_cast h

/-- **`J(Λ⁻¹ M) = J(M)`.** -/
theorem shearJ_lam_inv_mul {p : ℕ} (x : Coord ϱ) (M : Matrix (Fin ϱ) (Fin p) ℂ) :
    shearJ ((lam x)⁻¹ * M) = shearJ M :=
  shearJ_LU_mul (isLU_lam x).inv M

end New.Strip34.Cover
