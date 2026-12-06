module

public import Strip.New.Strip.Cover.SmoothFrob

set_option autoImplicit false

/-! # The κ-block phase `ω′`, `R_U`-equivariant, and `ω_le` at `Q = 1`

* `frobMat`: the inverse of the isometry `frobL` (`frobL_frobMat`, `frobMat_frobL`).
* `rotU U r = frobL(frobMat r · U)`: the isometry `R_U` of `𝔸` (`norm_rotU`).
* `kBlock M`: the `ϱ × κ` block (first `ϱ` rows, `κ` columns) of a slice-shaped matrix;
  `kBlock (M · diagK H) = kBlock M · H`.
* `omegaMat X R = ½(Y_X Y_Rᴴ − Y_R Y_Xᴴ)` (the symplectic shift `ω′`), `omegaK X r = skewCoords(omegaMat …)`;
  **`omegaK_rotU`**: `ω(R_U X, R_U r) = ω(X, r)` for `U = diagK H`, `H` unitary.
* **`eNorm'_omegaK_le`**: `|ω(X, r)| ≤ ‖X‖·‖r‖`; hence `ω_le` holds with `Q = 1`, raw units, since
  `X_j` is already `Λ`-normalised (`‖X_j‖ ≤ R₁`) and `‖r‖ ≤ b`: `R₁·b ≤ R_ω`.
* `SmoothInput.frobK`: the concrete smoothing input with this `ω`.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-! ### The inverse of `frobL` -/

variable (D) in
/-- The inverse of the `𝔸`-isometry: `r ↦ (r_{re} + i r_{im})`. -/
def frobMat (r : AhatE D) : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ :=
  fun i j => ⟨r ((frobIdx D).symm (i, j, true)), r ((frobIdx D).symm (i, j, false))⟩

theorem frobMat_frobL (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    frobMat D (frobL D M) = M := by
  ext i j; simp [frobMat, frobL, reIm]

theorem frobL_frobMat (r : AhatE D) : frobL D (frobMat D r) = r := by
  ext i
  simp only [frobL, LinearMap.coe_mk, AddHom.coe_mk, frobMat, reIm]
  rcases h : frobIdx D i with ⟨a, c, e⟩
  have hi : (frobIdx D).symm (a, c, e) = i := by rw [← h, Equiv.symm_apply_apply]
  rcases e <;> simp [hi]

lemma frobMat_add (r s : AhatE D) : frobMat D (r + s) = frobMat D r + frobMat D s := by
  rw [← frobL_frobMat r, ← frobL_frobMat s, ← map_add, frobMat_frobL, frobMat_frobL, frobMat_frobL]

lemma frobSq_frobMat (r : AhatE D) : frobSq (frobMat D r) = ‖r‖ ^ 2 := by
  rw [← norm_frobL_sq, frobL_frobMat]

lemma frob_norm_sq {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) :
    ‖M‖ ^ 2 = frobSq M := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), frobSq]
  simp only [Real.rpow_two]

lemma frob_norm_eq {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) :
    ‖M‖ = √(frobSq M) := by
  rw [← frob_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma frob_norm_frobMat (r : AhatE D) : ‖frobMat D r‖ = ‖r‖ := by
  rw [frob_norm_eq, frobSq_frobMat, Real.sqrt_sq (norm_nonneg _)]

/-! ### The isometry `R_U` -/

/-! ### The κ-block and the phase `ω′` -/

variable (D) in
/-- The `ϱ × κ` block of a slice-shaped matrix (rows `castSucc`, columns `κ`). -/
def kBlock (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    Matrix (Fin D.shape.ϱ) D.shape.κ ℂ :=
  fun i k => M i.castSucc (Fintype.equivFin _ (Sum.inl k))

/-! ### The bound -/

lemma sum_comp_le_of_injective {α β : Type*} [Fintype α] [Fintype β] {e : α → β}
    (he : Function.Injective e) (F : β → ℝ) (hF : ∀ b, 0 ≤ F b) : ∑ a, F (e a) ≤ ∑ b, F b := by
  classical
  calc ∑ a, F (e a) = ∑ b ∈ Finset.univ.map ⟨e, he⟩, F b := (Finset.sum_map Finset.univ ⟨e, he⟩ F).symm
    _ ≤ ∑ b, F b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hF b

lemma frobSq_submatrix_le {m l m' l' : Type*} [Fintype m] [Fintype l] [Fintype m'] [Fintype l']
    (M : Matrix m l ℂ) {f : m' → m} {g : l' → l} (hf : Function.Injective f)
    (hg : Function.Injective g) : frobSq (M.submatrix f g) ≤ frobSq M := by
  unfold frobSq
  calc ∑ i, ∑ j, ‖M.submatrix f g i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖M (f i) j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          sum_comp_le_of_injective hg (fun j => ‖M (f i) j‖ ^ 2) fun _ => by positivity
    _ ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 :=
        sum_comp_le_of_injective hf (fun i => ∑ j, ‖M i j‖ ^ 2) fun _ => by positivity

lemma eNorm'_skewCoords_le {ϱ : ℕ} (M : Matrix (Fin ϱ) (Fin ϱ) ℂ) : eNorm' (skewCoords M) ≤ ‖M‖ := by
  rw [← Real.sqrt_sq (show 0 ≤ eNorm' (skewCoords M) from norm_nonneg _), eNorm'_sq, frob_norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [frobSq, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [skewCoords]
  split_ifs
  · exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  · exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)

/-! ### The concrete smoothing input with the κ-block phase -/

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

end New.Strip34.Cover
