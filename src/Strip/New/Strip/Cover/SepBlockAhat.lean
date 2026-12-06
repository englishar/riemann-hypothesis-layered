module

public import Strip.New.Strip.Cover.SepBlock
public import Strip.New.Strip.Cover.SmoothFrob

set_option autoImplicit false

/-! # The blocks of `𝔸` at `Λ`, and their dimensions

For `C` of size `n × ϱ` with `CᴴC` invertible (`isUnit_CEk`):

* `colK`: `M ↦ (M | 0)` (the `κ` columns of `𝔸 = ℂ^{n×(κ+n)}`), `mulC C : M ↦ C M`;
* **`EV C = frobL(colK(C·ℂ^{ϱ×κ}))`** (`E_V`), `RK = frobL(colK(ℂ^{n×κ}))`, `EV ≤ RK`;
* **`EP C = RK ∩ EVᗮ`**, as a submodule of `EVᗮ` (`E_P`); its complement in `EVᗮ` is `E_W`;
* **`finrank_blocks`**: `dim E_V = 2ϱκ`, `dim E_P = 2κ`, `dim E_W = 2n²`.

`blockIso (EV C) (EP C)` (`SepBlock`) is then the measure-preserving block isometry with
`d_V = 2ϱκ`, `d_W = 2n²`.
-/

@[expose] public section

noncomputable section
open Matrix Module

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

variable (D) in
/-- `M ↦ (M | 0)`. -/
def colK : Matrix (Fin (n D)) D.shape.κ ℂ →ₗ[ℝ] Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ where
  toFun M := (fromCols M (0 : Matrix (Fin (n D)) (Fin (n D)) ℂ)).submatrix id
    (Fintype.equivFin _).symm
  map_add' M N := by
    ext i j
    simp only [submatrix_apply, Matrix.add_apply, id]
    rcases (Fintype.equivFin _).symm j with k | a <;> simp
  map_smul' c M := by
    ext i j
    simp only [submatrix_apply, Matrix.smul_apply, id, RingHom.id_apply]
    rcases (Fintype.equivFin _).symm j with k | a <;> simp

/-- `M ↦ C M`. -/
def mulC (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) :
    Matrix (Fin D.shape.ϱ) D.shape.κ ℂ →ₗ[ℝ] Matrix (Fin (n D)) D.shape.κ ℂ where
  toFun M := C * M
  map_add' M N := Matrix.mul_add _ _ _
  map_smul' c M := by rw [RingHom.id_apply, Matrix.mul_smul]

variable (D) in
lemma frobL_injective : Function.Injective (frobL D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  have h := norm_frobL_sq M
  rw [hM, norm_zero] at h
  ext i j
  have hle : ‖M i j‖ ^ 2 ≤ frobSq M := by
    unfold frobSq
    exact (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖M i j‖ ^ 2) (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans' <|
      Finset.single_le_sum (f := fun j ↦ ‖M i j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have : ‖M i j‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  simpa using this

variable (D) in
lemma colK_injective : Function.Injective (colK D) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  ext i k
  have := congrFun (congrFun hM i) (Fintype.equivFin _ (Sum.inl k))
  simpa [colK] using this

lemma mulC_injective {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det) :
    Function.Injective (mulC (D := D) C) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  have h : (Cᴴ * C)⁻¹ * (Cᴴ * (C * M)) = M := by
    rw [show (Cᴴ * C)⁻¹ * (Cᴴ * (C * M)) = ((Cᴴ * C)⁻¹ * (Cᴴ * C)) * M by
      simp only [Matrix.mul_assoc], nonsing_inv_mul _ hC, Matrix.one_mul]
  change C * M = 0 at hM
  rw [hM, Matrix.mul_zero, Matrix.mul_zero] at h
  exact h.symm

/-- `E_V`. -/
def EV (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) : Submodule ℝ (AhatE D) :=
  LinearMap.range (frobL D ∘ₗ colK D ∘ₗ mulC C)

variable (D) in
/-- The `κ`-column block `frobL(ℂ^{n×κ} | 0)`. -/
def RK : Submodule ℝ (AhatE D) := LinearMap.range (frobL D ∘ₗ colK D)

lemma EV_le_RK (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) : EV C ≤ RK D := by
  rintro _ ⟨M, rfl⟩
  exact ⟨C * M, rfl⟩

/-- `E_P = RK ∩ E_Vᗮ`, inside `E_Vᗮ`. -/
def EP (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) : Submodule ℝ (EV C)ᗮ :=
  Submodule.comap (EV C)ᗮ.subtype (RK D)

lemma finrank_matrix_complex (m l : Type) [Fintype m] [Fintype l] :
    finrank ℝ (Matrix m l ℂ) = 2 * (Fintype.card m * Fintype.card l) := by
  change finrank ℝ (m → l → ℂ) = _
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **The block dimensions.** -/
theorem finrank_blocks {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det) :
    finrank ℝ (EV C) = 2 * (D.shape.ϱ * Fintype.card D.shape.κ) ∧
      finrank ℝ (EP C) = 2 * Fintype.card D.shape.κ ∧
      finrank ℝ (EP C)ᗮ = 2 * n D ^ 2 := by
  have hV : finrank ℝ (EV C) = 2 * (D.shape.ϱ * Fintype.card D.shape.κ) := by
    rw [EV, LinearMap.finrank_range_of_inj (by
      intro a b h; exact (mulC_injective hC) ((colK_injective D) ((frobL_injective D) h))),
      finrank_matrix_complex, Fintype.card_fin]
  have hR : finrank ℝ (RK D) = 2 * (n D * Fintype.card D.shape.κ) := by
    rw [RK, LinearMap.finrank_range_of_inj (by
      intro a b h; exact (colK_injective D) ((frobL_injective D) h)),
      finrank_matrix_complex, Fintype.card_fin]
  have hP' : finrank ℝ (EV C) + finrank ℝ ((EV C)ᗮ ⊓ RK D : Submodule ℝ (AhatE D)) =
      finrank ℝ (RK D) := Submodule.finrank_add_inf_finrank_orthogonal (EV_le_RK C)
  have hcomap : EP C = Submodule.comap (EV C)ᗮ.subtype ((EV C)ᗮ ⊓ RK D) := by
    ext x; simp [EP, x.2]
  have hP : finrank ℝ (EP C) = finrank ℝ ((EV C)ᗮ ⊓ RK D : Submodule ℝ (AhatE D)) := by
    rw [hcomap]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hn : n D = D.shape.ϱ + 1 := rfl
  have hPv : finrank ℝ (EP C) = 2 * Fintype.card D.shape.κ := by
    rw [hP]
    have := hP'
    rw [hV, hR, hn] at this
    rw [hn] at *
    nlinarith
  have hE : finrank ℝ (AhatE D) = NhatN D := finrank_euclideanSpace_fin
  have hperp : finrank ℝ (EV C) + finrank ℝ (EV C)ᗮ = NhatN D := by
    rw [Submodule.finrank_add_finrank_orthogonal]; exact hE
  have hW : finrank ℝ (EP C) + finrank ℝ (EP C)ᗮ = finrank ℝ (EV C)ᗮ :=
    Submodule.finrank_add_finrank_orthogonal _
  refine ⟨hV, hPv, ?_⟩
  have hN : NhatN D = 2 * n D * (Fintype.card D.shape.κ + n D) := rfl
  have e1 := hperp.trans hN
  rw [hV] at e1
  rw [hPv] at hW
  generalize finrank ℝ (EV C)ᗮ = x at e1 hW
  generalize finrank ℝ (EP C)ᗮ = y at hW ⊢
  generalize Fintype.card D.shape.κ = k at e1 hW ⊢
  have hn' : n D = D.shape.ϱ + 1 := rfl
  generalize n D = m at e1 ⊢ hn'
  subst hn'
  nlinarith

end New.Strip34.Cover
