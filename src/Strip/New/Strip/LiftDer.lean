module

public import Strip.New.Strip.LiftCover
import Mathlib.Analysis.Calculus.Deriv.Star

set_option autoImplicit false

/-!
# (H-der) for the reordered lift (stage 1 of the 3/4 port)

Along a coordinate
the reordered lift `Σ = γ_{Y⊥} n(β) k_ω ℓ(α)` has logarithmic derivative
`A_d = Ad((n k ℓ)⁻¹) X_⊥ + Ad((k ℓ)⁻¹) (n⁻¹ ∂n) + ℓ⁻¹ ∂ℓ`, with `X_⊥` from L3b, `ℓ⁻¹∂ℓ` the Levi Lie
element of `α⁻¹ ∂α`, and `n⁻¹ ∂n = ν(∂β) + ½ X (∂β βᴴ − β ∂βᴴ) Dᴴ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Fintype Set Function Norms.L2Operator Fin

namespace New.RealPlace

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-! ## Logarithmic derivatives of curves in `G₁` -/

section LogDeriv

lemma val_mul_val_inv (g : 𝔰.G₁) : ((g : 𝔰.G₁) : 𝕄) * ((g⁻¹ : 𝔰.G₁) : 𝕄) = 1 := by
  have := congrArg (fun x : 𝔰.G₁ ↦ ((x : 𝔰.G₁) : 𝕄)) (mul_inv_cancel g)
  simpa only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_one, Units.val_one] using this

lemma val_inv_mul_val (g : 𝔰.G₁) : ((g⁻¹ : 𝔰.G₁) : 𝕄) * ((g : 𝔰.G₁) : 𝕄) = 1 := by
  have := congrArg (fun x : 𝔰.G₁ ↦ ((x : 𝔰.G₁) : 𝕄)) (inv_mul_cancel g)
  simpa only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_one, Units.val_one] using this

/-- `f` has logarithmic derivative `A` at `t`: `f′(t) = f(t) A`. -/
def HasLogDerivAt (f : ℝ → 𝔰.G₁) (A : 𝕄) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ ((f s : 𝔰.G₁) : 𝕄)) (((f t : 𝔰.G₁) : 𝕄) * A) t

lemma HasLogDerivAt.mul {f h : ℝ → 𝔰.G₁} {A B : 𝕄} {t : ℝ} (hf : HasLogDerivAt f A t)
    (hh : HasLogDerivAt h B t) :
    HasLogDerivAt (fun s ↦ f s * h s) (((h t)⁻¹ : 𝔰.G₁) * A * (h t : 𝕄) + B) t := by
  unfold HasLogDerivAt at *
  have := hf.mul hh
  simp only [Subgroup.coe_mul, Units.val_mul]
  convert this using 1
  have e : ((h t : 𝔰.G₁) : 𝕄) * (((h t)⁻¹ : 𝔰.G₁) * A * (h t : 𝕄)) = A * (h t : 𝕄) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h t : 𝕄), val_mul_val_inv, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.mul_assoc (f t : 𝕄), e]
  simp only [Matrix.mul_assoc]

lemma hasLogDerivAt_const (g : 𝔰.G₁) (t : ℝ) : HasLogDerivAt (fun _ ↦ g) 0 t := by
  unfold HasLogDerivAt; simpa using hasDerivAt_const t ((g : 𝔰.G₁) : 𝕄)

lemma HasLogDerivAt.const_mul {f : ℝ → 𝔰.G₁} {A : 𝕄} {t : ℝ} (g : 𝔰.G₁)
    (hf : HasLogDerivAt f A t) : HasLogDerivAt (fun s ↦ g * f s) A t := by
  simpa using (hasLogDerivAt_const g t).mul hf

lemma HasLogDerivAt.mul_const {f : ℝ → 𝔰.G₁} {A : 𝕄} {t : ℝ} (g : 𝔰.G₁)
    (hf : HasLogDerivAt f A t) :
    HasLogDerivAt (fun s ↦ f s * g) (((g⁻¹ : 𝔰.G₁) : 𝕄) * A * (g : 𝕄)) t := by
  simpa using hf.mul (hasLogDerivAt_const g t)

end LogDeriv

/-! ## The Levi factor -/

section Levi

/-- `M ↦ P M Q` as a continuous `ℝ`-linear map. -/
def conjCLM {k l m n : Type} [Fintype k] [Fintype l] [Fintype m] [Fintype n] [DecidableEq k]
    [DecidableEq l] [DecidableEq m] [DecidableEq n] (P : Matrix m k ℂ) (Q : Matrix l n ℂ) :
    Matrix k l ℂ →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ P * M * Q
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        rw [Matrix.mul_smul, Matrix.smul_mul] }

@[simp] lemma conjCLM_apply {k l m n : Type} [Fintype k] [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq k] [DecidableEq l] [DecidableEq m] [DecidableEq n] (P : Matrix m k ℂ)
    (Q : Matrix l n ℂ) (M : Matrix k l ℂ) : conjCLM P Q M = P * M * Q := rfl

lemma HasDerivAt.conj_matrix {k l m n : Type} [Fintype k] [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq k] [DecidableEq l] [DecidableEq m] [DecidableEq n] {f : ℝ → Matrix k l ℂ}
    {f' : Matrix k l ℂ} {t : ℝ} (hf : HasDerivAt f f' t) (P : Matrix m k ℂ) (Q : Matrix l n ℂ) :
    HasDerivAt (fun s ↦ P * f s * Q) (P * f' * Q) t :=
  (conjCLM P Q).hasFDerivAt.comp_hasDerivAt t hf

/-- The Levi Lie element `ξ(A)`: `e ↦ e A`, `e* ↦ -e* Aᴴ`. -/
def leviLie (A : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : 𝕄 :=
  𝔰.isotropicCols * A * 𝔰.isotropicColsᴴ - 𝔰.dualCols * Aᴴ * 𝔰.dualColsᴴ

lemma isotropicCols_gram : 𝔰.isotropicColsᴴ * 𝔰.isotropicCols = 1 :=
  inclMatrix_gram_eq_one fun _ _ h ↦ Sum.inl_injective h

lemma dualCols_gram : 𝔰.dualColsᴴ * 𝔰.dualCols = 1 :=
  inclMatrix_gram_eq_one fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)

lemma dualCols_isotropicCols : 𝔰.dualColsᴴ * 𝔰.isotropicCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ Sum.inr_ne_inl h

lemma isotropicCols_dualCols : 𝔰.isotropicColsᴴ * 𝔰.dualCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ Sum.inl_ne_inr h

lemma leviMatrix_mul_leviLie (α : GL (Fin 𝔰.ϱ) ℂ) (A : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    leviMatrix α * leviLie A =
      𝔰.isotropicCols * ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * A) * 𝔰.isotropicColsᴴ -
        𝔰.dualCols * (A * ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))ᴴ *
          𝔰.dualColsᴴ := by
  have h1 {k : Type} (M : Matrix (Fin 𝔰.ϱ) k ℂ) :
      𝔰.isotropicColsᴴ * (𝔰.isotropicCols * M) = M := by
    rw [← Matrix.mul_assoc, isotropicCols_gram, Matrix.one_mul]
  have h2 {k : Type} (M : Matrix (Fin 𝔰.ϱ) k ℂ) : 𝔰.dualColsᴴ * (𝔰.dualCols * M) = M := by
    rw [← Matrix.mul_assoc, dualCols_gram, Matrix.one_mul]
  have h3 {k : Type} (M : Matrix (Fin 𝔰.ϱ) k ℂ) : 𝔰.dualColsᴴ * (𝔰.isotropicCols * M) = 0 := by
    rw [← Matrix.mul_assoc, dualCols_isotropicCols, Matrix.zero_mul]
  have h4 {k : Type} (M : Matrix (Fin 𝔰.ϱ) k ℂ) : 𝔰.isotropicColsᴴ * (𝔰.dualCols * M) = 0 := by
    rw [← Matrix.mul_assoc, isotropicCols_dualCols, Matrix.zero_mul]
  simp only [leviMatrix, leviLie, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1, h2, h3,
    h4, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_sub]
  abel

/-- **`ℓ⁻¹ ∂ℓ`**: along a curve `α s` with derivative `α′`, `ℓ(α)` has logarithmic derivative
`ξ(α⁻¹ α′)`. -/
lemma hasLogDerivAt_leviElement {α : ℝ → GL (Fin 𝔰.ϱ) ℂ} {α' : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}
    {t : ℝ} (hα : HasDerivAt (fun s ↦ (α s : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)) α' t) :
    HasLogDerivAt (fun s ↦ leviElement (α s))
      (leviLie (((α t)⁻¹).val * α')) t := by
  unfold HasLogDerivAt
  let ai : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ := ((α t)⁻¹).val
  have hinv : HasDerivAt (fun s ↦ (((α s)⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ))
      (-(ai * α' * ai)) t := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (α t)).comp_hasDerivAt t hα
    have he : (fun s ↦ (((α s)⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)) =
        Ring.inverse ∘ fun s ↦ (α s : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) := by
      funext s; simp [Ring.inverse_unit]
    rw [he]
    convert h using 1
    simp [ai]
  have hstar := hinv.star
  have hL : HasDerivAt (fun s ↦ leviMatrix (α s))
      (𝔰.isotropicCols * α' * 𝔰.isotropicColsᴴ +
        𝔰.dualCols * star (-(ai * α' * ai)) * 𝔰.dualColsᴴ) t := by
    have h1 := HasDerivAt.conj_matrix (hα.sub_const 1) 𝔰.isotropicCols 𝔰.isotropicColsᴴ
    have h2 := HasDerivAt.conj_matrix (hstar.sub_const 1) 𝔰.dualCols 𝔰.dualColsᴴ
    have := (h1.const_add 1).add h2
    convert this using 1
    funext s
    simp only [leviMatrix, Matrix.star_eq_conjTranspose, Pi.add_apply]
  convert hL using 1
  · funext s; rfl
  · rw [val_leviElement, leviMatrix_mul_leviLie]
    simp only [star_neg, Matrix.star_eq_conjTranspose, conjTranspose_mul, ai]
    rw [← Matrix.mul_assoc (Units.val (α t)), ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
    simp only [Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg, Matrix.mul_assoc]

end Levi

/-! ## The column factor `n(β)` -/

section Column

/-- `β` as a column. -/
def colVec (β : Fin 𝔰.ϱ → ℂ) : Matrix (Fin 𝔰.ϱ) Unit ℂ := Matrix.of fun i _ ↦ β i

/-- `P(β) = X β zᴴ` (`z ↦ e β`). -/
def colP (β : Fin 𝔰.ϱ → ℂ) : 𝕄 := 𝔰.isotropicCols * colVec β * 𝔰.zColᴴ

/-- `Q(β) = D β zᴴ`, so `Q(β)ᴴ = z βᴴ Dᴴ` (`e* ↦ z βᴴ`). -/
def colQ (β : Fin 𝔰.ϱ → ℂ) : 𝕄 := 𝔰.dualCols * colVec β * 𝔰.zColᴴ

/-- The matrix of `n(β)`: `1 + P + Qᴴ + ½ P Qᴴ`. -/
def colN (β : Fin 𝔰.ϱ → ℂ) : 𝕄 := 1 + colP β + (colQ β)ᴴ + (2⁻¹ : ℂ) • (colP β * (colQ β)ᴴ)

lemma zCol_gram : 𝔰.zColᴴ * 𝔰.zCol = 1 := inclMatrix_gram_eq_one fun _ _ _ ↦ rfl
lemma zCol_isotropicCols : 𝔰.zColᴴ * 𝔰.isotropicCols = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.z] at h
lemma dualCols_zCol : 𝔰.dualColsᴴ * 𝔰.zCol = 0 :=
  inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.z, eStar] at h

lemma colP_mul_colP (β β' : Fin 𝔰.ϱ → ℂ) : colP β * colP β' = 0 := by
  simp only [colP, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc 𝔰.zColᴴ, zCol_isotropicCols]; simp

lemma colQ_conj_mul_colP (β β' : Fin 𝔰.ϱ → ℂ) : (colQ β)ᴴ * colP β' = 0 := by
  simp only [colP, colQ, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc 𝔰.dualColsᴴ, dualCols_isotropicCols]; simp

lemma colQ_conj_mul_colQ_conj (β β' : Fin 𝔰.ϱ → ℂ) : (colQ β)ᴴ * (colQ β')ᴴ = 0 := by
  simp only [colQ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc 𝔰.dualColsᴴ 𝔰.zCol, dualCols_zCol]; simp

/-- The relations `P P′ = 0`, `Qᴴ P′ = 0`, `Qᴴ Q′ᴴ = 0`, right-associated. -/
lemma colP_mul_colP' (β β' : Fin 𝔰.ϱ → ℂ) (M : 𝕄) : colP β * (colP β' * M) = 0 := by
  rw [← Matrix.mul_assoc, colP_mul_colP, Matrix.zero_mul]
lemma colQ_conj_mul_colP' (β β' : Fin 𝔰.ϱ → ℂ) (M : 𝕄) : (colQ β)ᴴ * (colP β' * M) = 0 := by
  rw [← Matrix.mul_assoc, colQ_conj_mul_colP, Matrix.zero_mul]
lemma colQ_conj_mul_colQ_conj' (β β' : Fin 𝔰.ϱ → ℂ) (M : 𝕄) :
    (colQ β)ᴴ * ((colQ β')ᴴ * M) = 0 := by
  rw [← Matrix.mul_assoc, colQ_conj_mul_colQ_conj, Matrix.zero_mul]

/-- The log-derivative of `n(β)`: `ν(β′) + ½ (P(β′) Q(β)ᴴ − P(β) Q(β′)ᴴ)`. -/
def colLie (β β' : Fin 𝔰.ϱ → ℂ) : 𝕄 :=
  colP β' + (colQ β')ᴴ + (2⁻¹ : ℂ) • (colP β' * (colQ β)ᴴ - colP β * (colQ β')ᴴ)

lemma colN_mul_colLie (β β' : Fin 𝔰.ϱ → ℂ) :
    colN β * colLie β β' =
      colP β' + (colQ β')ᴴ + (2⁻¹ : ℂ) • (colP β' * (colQ β)ᴴ + colP β * (colQ β')ᴴ) := by
  simp only [colN, colLie, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, colP_mul_colP,
    colQ_conj_mul_colP, colQ_conj_mul_colQ_conj, colP_mul_colP', colQ_conj_mul_colP',
    colQ_conj_mul_colQ_conj', smul_zero, add_zero, zero_add, sub_zero, zero_sub, Matrix.mul_zero,
    Matrix.zero_mul]
  module

lemma cols_resolution :
    𝔰.definiteCols * 𝔰.definiteColsᴴ + 𝔰.zCol * 𝔰.zColᴴ + 𝔰.isotropicCols * 𝔰.isotropicColsᴴ +
      𝔰.dualCols * 𝔰.dualColsᴴ = 1 := by
  ext (a | (k | ⟨⟩) | a) (b | (l | ⟨⟩) | b) <;>
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.z, eStar]

lemma val_liftColumn (β : Fin 𝔰.ϱ → ℂ) : ((liftColumn β : 𝔰.G₁) : 𝕄) = colN β := by
  have hv : (unitriangularMatrix (colEntries β)).submatrix castSucc (fun _ : Unit ↦ 𝔰.top) =
      colVec β := by
    ext i u
    simp [unitriangularMatrix, colEntries, colVec, Shape.top, castSucc_lt_last]
  have ha : (unitriangularMatrix (colEntries β)).submatrix castSucc castSucc = 1 := by
    ext i j
    simp only [unitriangularMatrix, colEntries, submatrix_apply, of_apply, Matrix.one_apply,
      castSucc_inj, castSucc_lt_castSucc_iff]
    split_ifs <;> first | rfl | simp_all [castSucc_ne_last]
  have h0 : (liftUnitriangular (colEntries β)).val.val =
      𝔰.definiteCols * 𝔰.definiteColsᴴ + 𝔰.zCol * 𝔰.zColᴴ +
        𝔰.isotropicCols *
          ((unitriangularMatrix (colEntries β)).submatrix castSucc castSucc * 𝔰.isotropicColsᴴ +
            (unitriangularMatrix (colEntries β)).submatrix castSucc (fun _ : Unit ↦ 𝔰.top) *
              𝔰.zColᴴ) +
        (𝔰.dualCols +
            𝔰.zCol * ((unitriangularMatrix (colEntries β)).submatrix castSucc
              (fun _ : Unit ↦ 𝔰.top))ᴴ +
            (2⁻¹ : ℂ) • (𝔰.isotropicCols *
              (unitriangularMatrix (colEntries β)).submatrix castSucc (fun _ : Unit ↦ 𝔰.top) *
              ((unitriangularMatrix (colEntries β)).submatrix castSucc
                (fun _ : Unit ↦ 𝔰.top))ᴴ)) *
          ((unitriangularMatrix (colEntries β)).submatrix castSucc castSucc).adjugateᴴ *
          𝔰.dualColsᴴ := by
    rw [val_liftUnitriangular_coe]
  show (liftUnitriangular (colEntries β)).val.val = colN β
  rw [h0, hv, ha, adjugate_one, conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  have hz : 𝔰.zColᴴ * 𝔰.zCol = 1 := zCol_gram
  simp only [colN, colP, colQ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc 𝔰.zColᴴ 𝔰.zCol, hz, Matrix.one_mul, ← cols_resolution]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_assoc]
  abel

/-- `β ↦ colVec β` as a continuous `ℝ`-linear map. -/
def colVecCLM : (Fin 𝔰.ϱ → ℂ) →L[ℝ] Matrix (Fin 𝔰.ϱ) Unit ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := colVec
      map_add' := fun _ _ ↦ by ext; simp [colVec]
      map_smul' := fun _ _ ↦ by ext; simp [colVec] }

lemma hasDerivAt_colP {β : ℝ → Fin 𝔰.ϱ → ℂ} {β' : Fin 𝔰.ϱ → ℂ} {t : ℝ}
    (hβ : HasDerivAt β β' t) : HasDerivAt (fun s ↦ colP (β s)) (colP β') t :=
  HasDerivAt.conj_matrix (colVecCLM.hasFDerivAt.comp_hasDerivAt t hβ) _ _

lemma hasDerivAt_colQ {β : ℝ → Fin 𝔰.ϱ → ℂ} {β' : Fin 𝔰.ϱ → ℂ} {t : ℝ}
    (hβ : HasDerivAt β β' t) : HasDerivAt (fun s ↦ colQ (β s)) (colQ β') t :=
  HasDerivAt.conj_matrix (colVecCLM.hasFDerivAt.comp_hasDerivAt t hβ) _ _

/-- **`n⁻¹ ∂n`**: along a curve `β s` with derivative `β′`, `n(β)` has logarithmic derivative
`colLie β β′`. -/
lemma hasLogDerivAt_liftColumn {β : ℝ → Fin 𝔰.ϱ → ℂ} {β' : Fin 𝔰.ϱ → ℂ} {t : ℝ}
    (hβ : HasDerivAt β β' t) :
    HasLogDerivAt (fun s ↦ liftColumn (β s)) (colLie (β t) β') t := by
  unfold HasLogDerivAt
  simp only [val_liftColumn, colN_mul_colLie]
  have hP := hasDerivAt_colP hβ
  have hQ := (hasDerivAt_colQ hβ).star
  have := (((hP.const_add 1).add hQ).add ((hP.mul hQ).const_smul (2⁻¹ : ℂ)))
  convert this using 1
  funext s; simp [colN, Matrix.star_eq_conjTranspose]

end Column

/-! ## Norms of the parabolic letters -/

section Norms

lemma norm_isotropicCols_le : ‖𝔰.isotropicCols‖ ≤ 1 := norm_inclMatrix_le_one Sum.inl_injective
lemma norm_dualCols_le : ‖𝔰.dualCols‖ ≤ 1 :=
  norm_inclMatrix_le_one fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h)
lemma norm_zCol_le : ‖𝔰.zCol‖ ≤ 1 := norm_inclMatrix_le_one fun _ _ _ ↦ rfl

lemma norm_conj_le {k l : Type} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]
    {P : Matrix 𝔰.BesselIndex k ℂ} {Q : Matrix l 𝔰.BesselIndex ℂ} (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (M : Matrix k l ℂ) : ‖P * M * Q‖ ≤ ‖M‖ := by
  grw [l2_opNorm_mul, l2_opNorm_mul, hP, hQ, one_mul, mul_one]

/-- `‖ξ(A)‖ ≤ 2‖A‖`. -/
lemma norm_leviLie_le (A : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : ‖leviLie A‖ ≤ 2 * ‖A‖ := by
  unfold leviLie
  grw [norm_sub_le, norm_conj_le norm_isotropicCols_le
      (by rw [l2_opNorm_conjTranspose]; exact norm_isotropicCols_le),
    norm_conj_le norm_dualCols_le (by rw [l2_opNorm_conjTranspose]; exact norm_dualCols_le),
    l2_opNorm_conjTranspose]
  ring_nf; rfl

lemma norm_colP_le (β : Fin 𝔰.ϱ → ℂ) : ‖colP β‖ ≤ ‖colVec β‖ :=
  norm_conj_le norm_isotropicCols_le (by rw [l2_opNorm_conjTranspose]; exact norm_zCol_le) _

lemma norm_colQ_le (β : Fin 𝔰.ϱ → ℂ) : ‖colQ β‖ ≤ ‖colVec β‖ :=
  norm_conj_le norm_dualCols_le (by rw [l2_opNorm_conjTranspose]; exact norm_zCol_le) _

end Norms

/-! ## The chart factor `γ_{Y⊥}`, `Y⊥ = Z (1 + E) M⁻¹` -/

section Perp

/-- The top `ϱ` rows of `E` (the last row set to zero). -/
def topPart (E : 𝔰.FrameMatrix) : 𝔰.FrameMatrix :=
  Matrix.of fun i j ↦ if i = last 𝔰.ϱ then 0 else E i j

/-- `topPart` as a continuous `ℝ`-linear map. -/
def topPartCLM : 𝔰.FrameMatrix →L[ℝ] 𝔰.FrameMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := topPart
      map_add' := fun E F ↦ by ext i j; by_cases h : i = last 𝔰.ϱ <;> simp [topPart, h]
      map_smul' := fun c E ↦ by ext i j; by_cases h : i = last 𝔰.ϱ <;> simp [topPart, h] }

@[simp] lemma topPartCLM_apply (E : 𝔰.FrameMatrix) : topPartCLM E = topPart E := rfl

lemma unitriangular_colEntries_castSucc (β : Fin 𝔰.ϱ → ℂ) (i k : Fin 𝔰.ϱ) :
    unitriangularMatrix (colEntries β) (castSucc i) (castSucc k) = if i = k then 1 else 0 := by
  simp only [unitriangularMatrix, colEntries, of_apply, castSucc_inj, castSucc_lt_castSucc_iff]
  split_ifs <;> first | rfl | simp_all [castSucc_ne_last]

/-- **The block LU** `1 + E = (1 + E⊥) M`: with `α`, `β` the top-left block and the top of the last
column of `1 + E`, `M = [[α, β], [0, 1]] = 1 + topPart E`. -/
lemma parabFrame_eq_one_add_topPart {E : 𝔰.FrameMatrix} {α : GL (Fin 𝔰.ϱ) ℂ}
    {β : Fin 𝔰.ϱ → ℂ}
    (hα : (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = (1 + E).submatrix castSucc castSucc)
    (hβ : β = fun i ↦ E (castSucc i) (last 𝔰.ϱ)) : parabFrame α β = 1 + topPart E := by
  have hαij (i j : Fin 𝔰.ϱ) : (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) i j =
      (1 + E) (castSucc i) (castSucc j) := by rw [hα]; rfl
  ext i j
  induction i using lastCases with
  | last =>
    rw [parabFrame_last]
    simp [topPart, Matrix.one_apply, eq_comm]
  | cast i =>
    induction j using lastCases with
    | last =>
      simp [parabFrame, leviFrame, unitriangularMatrix, Matrix.mul_apply, Fin.sum_univ_castSucc,
        inclMatrix, Matrix.one_apply, colEntries, castSucc_lt_last, topPart, hβ,
        (castSucc_ne_last _).symm, castSucc_ne_last]
    | cast j =>
      simp only [parabFrame, Matrix.mul_apply, Fin.sum_univ_castSucc,
        unitriangular_colEntries_castSucc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      have hne (k : Fin 𝔰.ϱ) : (last 𝔰.ϱ = castSucc k) ↔ False :=
        ⟨fun h ↦ castSucc_ne_last k h.symm, False.elim⟩
      have hl : leviFrame α (last 𝔰.ϱ) (castSucc j) = 0 := by
        simp [leviFrame, inclMatrix, Matrix.mul_apply, Matrix.one_apply, castSucc_ne_last, hne]
      have hc : leviFrame α (castSucc i) (castSucc j) = (1 + E) (castSucc i) (castSucc j) := by
        rw [← hαij]
        simp [leviFrame, inclMatrix, Matrix.mul_apply, Matrix.one_apply, Matrix.sub_apply]
      rw [hl, mul_zero, add_zero, hc]
      simp [topPart, castSucc_ne_last]

/-- The derivative of `s ↦ Z (1 + F s) (1 + T s)⁻¹`. -/
lemma hasDerivAt_perpChart (Z : 𝔰.FrameMatrix) {F T : ℝ → 𝔰.FrameMatrix}
    {F' T' : 𝔰.FrameMatrix} {t : ℝ} (hF : HasDerivAt F F' t) (hT : HasDerivAt T T' t)
    (hu : IsUnit (1 + T t)) :
    HasDerivAt (fun s ↦ Z * (1 + F s) * (1 + T s)⁻¹)
      (Z * (F' - (1 + F t) * (1 + T t)⁻¹ * T') * (1 + T t)⁻¹) t := by
  have hinv : HasDerivAt (fun s ↦ (1 + T s)⁻¹) (-((1 + T t)⁻¹ * T' * (1 + T t)⁻¹)) t := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt t (hT.const_add 1)
    have e : (fun s ↦ (1 + T s)⁻¹) = Ring.inverse ∘ fun s ↦ 1 + T s := by
      funext s; simp [nonsing_inv_eq_ringInverse]
    have e' : ((hu.unit⁻¹ : (𝔰.FrameMatrix)ˣ) : 𝔰.FrameMatrix) = (1 + T t)⁻¹ := by
      have := Ring.inverse_unit hu.unit
      rw [IsUnit.unit_spec] at this
      rw [nonsing_inv_eq_ringInverse, this]
    rw [e]
    convert h using 1
    simp [e']
  have := ((hF.const_add 1).const_mul Z).mul hinv
  convert this using 1
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg,
    Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add]

/-- The `p′` bound for a coordinate in a top row (`T′ = F′`, `T = topPart F`):
`‖Z (F′ − (1+F)M⁻¹F′) M⁻¹‖ ≤ ‖Z‖ ‖F − T‖ ‖M⁻¹‖² ‖F′‖`. -/
lemma norm_perpDeriv_top_le (Z F T F' : 𝔰.FrameMatrix) (hu : IsUnit (1 + T)) :
    ‖Z * (F' - (1 + F) * (1 + T)⁻¹ * F') * (1 + T)⁻¹‖ ≤
      ‖Z‖ * ‖F - T‖ * ‖(1 + T)⁻¹‖ ^ 2 * ‖F'‖ := by
  have hM : (1 + T) * (1 + T)⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu)
  have e : F' - (1 + F) * (1 + T)⁻¹ * F' = -((F - T) * (1 + T)⁻¹ * F') := by
    have h1 : F' = (1 + T) * (1 + T)⁻¹ * F' := by rw [hM, Matrix.one_mul]
    calc F' - (1 + F) * (1 + T)⁻¹ * F'
        = (1 + T) * (1 + T)⁻¹ * F' - (1 + F) * (1 + T)⁻¹ * F' := by rw [← h1]
      _ = ((1 + T) - (1 + F)) * (1 + T)⁻¹ * F' := by rw [Matrix.sub_mul, Matrix.sub_mul]
      _ = -((F - T) * (1 + T)⁻¹ * F') := by
          rw [show (1 + T) - (1 + F) = -(F - T) by abel, Matrix.neg_mul, Matrix.neg_mul]
  rw [e, Matrix.mul_neg, Matrix.neg_mul, norm_neg]
  grw [norm_mul_le, norm_mul_le, norm_mul_le, norm_mul_le]
  apply le_of_eq; ring

/-- The `p′` bound for a coordinate in the last row (`T′ = 0`). -/
lemma norm_perpDeriv_last_le (Z F T F' : 𝔰.FrameMatrix) :
    ‖Z * (F' - (1 + F) * (1 + T)⁻¹ * 0) * (1 + T)⁻¹‖ ≤ ‖Z‖ * ‖F'‖ * ‖(1 + T)⁻¹‖ := by
  rw [Matrix.mul_zero, sub_zero]
  grw [norm_mul_le, norm_mul_le]

end Perp

/-! ## `n(β)` commutes with the fixer (Lemma 6.1) -/

section FixerCommute

lemma val_inv_eq_J₁ (g : 𝔰.G₁) :
    ((g⁻¹ : 𝔰.G₁) : 𝕄) = 𝔰.J₁ * ((g : 𝔰.G₁) : 𝕄)ᴴ * 𝔰.J₁ := by
  have hu : ((g : 𝔰.G₁) : 𝕄)ᴴ * 𝔰.J₁ * (g : 𝕄) = 𝔰.J₁ := mem_unitaryGroupOf_iff.1 g.prop
  have hJ : 𝔰.J₁ * 𝔰.J₁ = 1 := IsHermitianInvolution.mul_self
  calc ((g⁻¹ : 𝔰.G₁) : 𝕄) = 𝔰.J₁ * (((g : 𝔰.G₁) : 𝕄)ᴴ * 𝔰.J₁ * (g : 𝕄)) *
        ((g⁻¹ : 𝔰.G₁) : 𝕄) := by rw [hu, hJ, Matrix.one_mul]
    _ = 𝔰.J₁ * ((g : 𝔰.G₁) : 𝕄)ᴴ * 𝔰.J₁ := by
        simp only [Matrix.mul_assoc, val_mul_val_inv, Matrix.mul_one]

lemma J₁_conjTranspose : 𝔰.J₁ᴴ = 𝔰.J₁ := IsHermitianInvolution.isHermitian

lemma zCol_eq_frameCols_mul :
    𝔰.zCol = 𝔰.frameCols * inclMatrix ℂ (fun _ : Unit ↦ last 𝔰.ϱ) := by
  ext x u
  simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, Shape.besselFrame, Shape.z]

lemma conjTranspose_zCol_J₁ : 𝔰.zColᴴ * 𝔰.J₁ = -𝔰.zColᴴ := by
  rw [J₁_eq]
  simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, ← conjTranspose_mul,
    zCol_isotropicCols, inclMatrix_gram_eq_one (e := fun _ : Unit ↦ 𝔰.z) fun _ _ _ ↦ rfl]
  have h1 : 𝔰.zColᴴ * 𝔰.dualCols = 0 := by
    rw [← conjTranspose_conjTranspose (𝔰.zColᴴ * 𝔰.dualCols), conjTranspose_mul,
      conjTranspose_conjTranspose, dualCols_zCol, conjTranspose_zero]
  have h2 : 𝔰.zColᴴ * 𝔰.definiteCols = 0 :=
    inclMatrix_gram_eq_zero fun _ _ h ↦ by simp [Shape.z, Shape.indexX₀] at h
  simp [h1, h2]

lemma conjTranspose_dualCols_eq : 𝔰.dualColsᴴ = 𝔰.isotropicColsᴴ * 𝔰.J₁ := by
  rw [← conjTranspose_dualCols_J₁, Matrix.mul_assoc, IsHermitianInvolution.mul_self,
    Matrix.mul_one]

variable {S : 𝔰.G₁}

lemma fixer_mul_isotropicCols (hS : S ∈ besselFixer) :
    ((S : 𝔰.G₁) : 𝕄) * 𝔰.isotropicCols = 𝔰.isotropicCols := by
  rw [isotropicCols_eq_frameCols_mul, ← Matrix.mul_assoc]
  exact congrArg (· * _) (mul_frameCols_of_mem_besselFixer hS)

lemma fixer_mul_zCol (hS : S ∈ besselFixer) : ((S : 𝔰.G₁) : 𝕄) * 𝔰.zCol = 𝔰.zCol := by
  rw [zCol_eq_frameCols_mul, ← Matrix.mul_assoc]
  exact congrArg (· * _) (mul_frameCols_of_mem_besselFixer hS)

/-- `S⁻¹ c = c` for a column `c` gives `cᴴ J S J = cᴴ`. -/
lemma conjTranspose_J₁_mul_fixer {k : Type} [Fintype k] {c : Matrix 𝔰.BesselIndex k ℂ}
    (h : ((S⁻¹ : 𝔰.G₁) : 𝕄) * c = c) : cᴴ * 𝔰.J₁ * ((S : 𝔰.G₁) : 𝕄) = cᴴ * 𝔰.J₁ := by
  have h' := congrArg conjTranspose h
  rw [val_inv_eq_J₁, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, J₁_conjTranspose] at h'
  calc cᴴ * 𝔰.J₁ * (S : 𝕄) = cᴴ * (𝔰.J₁ * (S : 𝕄) * 𝔰.J₁) * 𝔰.J₁ := by
        simp only [Matrix.mul_assoc, IsHermitianInvolution.mul_self, Matrix.mul_one]
    _ = cᴴ * 𝔰.J₁ := by rw [Matrix.mul_assoc 𝔰.J₁, h']

lemma conjTranspose_dualCols_mul_fixer (hS : S ∈ besselFixer) :
    𝔰.dualColsᴴ * ((S : 𝔰.G₁) : 𝕄) = 𝔰.dualColsᴴ := by
  rw [conjTranspose_dualCols_eq]
  exact conjTranspose_J₁_mul_fixer (fixer_mul_isotropicCols (inv_mem hS))

lemma conjTranspose_zCol_mul_fixer (hS : S ∈ besselFixer) :
    𝔰.zColᴴ * ((S : 𝔰.G₁) : 𝕄) = 𝔰.zColᴴ := by
  have h := conjTranspose_J₁_mul_fixer (fixer_mul_zCol (inv_mem hS))
  rw [conjTranspose_zCol_J₁, Matrix.neg_mul, neg_inj] at h
  exact h

lemma fixer_mul_colP (hS : S ∈ besselFixer) (β : Fin 𝔰.ϱ → ℂ) :
    ((S : 𝔰.G₁) : 𝕄) * colP β = colP β := by
  simp only [colP, ← Matrix.mul_assoc, fixer_mul_isotropicCols hS]

lemma colP_mul_fixer (hS : S ∈ besselFixer) (β : Fin 𝔰.ϱ → ℂ) :
    colP β * ((S : 𝔰.G₁) : 𝕄) = colP β := by
  simp only [colP, Matrix.mul_assoc, conjTranspose_zCol_mul_fixer hS]

lemma fixer_mul_colQ_conj (hS : S ∈ besselFixer) (β : Fin 𝔰.ϱ → ℂ) :
    ((S : 𝔰.G₁) : 𝕄) * (colQ β)ᴴ = (colQ β)ᴴ := by
  simp only [colQ, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    fixer_mul_zCol hS]

lemma colQ_conj_mul_fixer (hS : S ∈ besselFixer) (β : Fin 𝔰.ϱ → ℂ) :
    (colQ β)ᴴ * ((S : 𝔰.G₁) : 𝕄) = (colQ β)ᴴ := by
  simp only [colQ, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    conjTranspose_dualCols_mul_fixer hS]

lemma colLie_mul_fixer (hS : S ∈ besselFixer) (β β' : Fin 𝔰.ϱ → ℂ) :
    colLie β β' * ((S : 𝔰.G₁) : 𝕄) = colLie β β' := by
  simp only [colLie, Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc,
    colP_mul_fixer hS, colQ_conj_mul_fixer hS]

lemma fixer_mul_colLie (hS : S ∈ besselFixer) (β β' : Fin 𝔰.ϱ → ℂ) :
    ((S : 𝔰.G₁) : 𝕄) * colLie β β' = colLie β β' := by
  simp only [colLie, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc,
    fixer_mul_colP hS, fixer_mul_colQ_conj hS]

/-- `Ad(S⁻¹)` fixes the column letter: `ξ_d` of a `β`-coordinate carries no `k_ω`. -/
lemma conj_colLie_of_mem_besselFixer (hS : S ∈ besselFixer) (β β' : Fin 𝔰.ϱ → ℂ) :
    ((S⁻¹ : 𝔰.G₁) : 𝕄) * colLie β β' * (S : 𝕄) = colLie β β' := by
  rw [Matrix.mul_assoc, colLie_mul_fixer hS, fixer_mul_colLie (inv_mem hS)]

/-- **`n(β)` commutes with the fixer** (Lemma 6.1). -/
lemma liftColumn_mul_of_mem_besselFixer (hS : S ∈ besselFixer) (β : Fin 𝔰.ϱ → ℂ) :
    liftColumn β * S = S * liftColumn β := by
  refine Subtype.ext (Units.ext ?_)
  change ((liftColumn β : 𝔰.G₁) : 𝕄) * (S : 𝕄) = (S : 𝕄) * ((liftColumn β : 𝔰.G₁) : 𝕄)
  rw [val_liftColumn]
  simp only [colN, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, colP_mul_fixer hS,
    colQ_conj_mul_fixer hS, ← Matrix.mul_assoc (S : 𝕄), fixer_mul_colP hS,
    fixer_mul_colQ_conj hS]

lemma fixerShift_mem_besselFixer (ω : 𝔰.FixerFactors) : 𝔰.fixerShift ω ∈ besselFixer :=
  inv_mem (mul_embedH_mem_besselFixer ω.2.2 ω.1)

end FixerCommute

/-! ## Assembly: (H-der) for the reordered lift -/

section Assembly

lemma norm_one_G₁_le : ‖((1 : 𝔰.G₁) : 𝕄)‖ ≤ 1 := by
  simp only [Subgroup.coe_one, Units.val_one]
  have h := l2_opNorm_conjTranspose_mul_self (1 : 𝕄)
  rw [conjTranspose_one, Matrix.one_mul] at h
  nlinarith [norm_nonneg (1 : 𝕄)]

/-- **The section factor** (L3b with `k = 1`): `γ_{p(s)}` has a log-derivative of norm
`≤ P⁴³ ‖p′‖`. -/
lemma exists_hasLogDerivAt_gramSection {p : ℝ → 𝔰.FrameMatrix} {p' : 𝔰.FrameMatrix} {t P : ℝ}
    (hP : 8 ≤ P) (hp : HasDerivAt p p' t) (h_cell : IsBoundedInCell (p t) P) :
    ∃ X : 𝕄, HasLogDerivAt (fun s ↦ gramSection (p s)) X t ∧ ‖X‖ ≤ P ^ 43 * ‖p'‖ := by
  obtain ⟨A, hA, hn⟩ :=
    exists_hasDerivAt_gramSection_mul_norm_le_dir hP hp h_cell (k := 1) norm_one_G₁_le
  exact ⟨A, by simpa [HasLogDerivAt] using hA, by simpa using hn⟩

lemma norm_conj_val_le (g : 𝔰.G₁) (A : 𝕄) :
    ‖((g⁻¹ : 𝔰.G₁) : 𝕄) * A * (g : 𝕄)‖ ≤ ‖((g : 𝔰.G₁) : 𝕄)‖ ^ 2 * ‖A‖ := by
  grw [norm_mul_le, norm_mul_le, norm_inv_val_le]
  apply le_of_eq; ring

end Assembly

/-! ## (H-der) for `reorderedLift` -/

section Reordered

/-- The top-left block, as a continuous `ℝ`-linear map. -/
def blockCLM : 𝔰.FrameMatrix →L[ℝ] Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.submatrix castSucc castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The top of the last column, as a continuous `ℝ`-linear map. -/
def columnCLM : 𝔰.FrameMatrix →L[ℝ] (Fin 𝔰.ϱ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M i ↦ M (castSucc i) (last 𝔰.ϱ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The chart `Y⊥(y) = Z (1 + F y) (1 + topPart (F y))⁻¹`, `F = frameCoordEquiv`. -/
def perpChart (Z : 𝔰.FrameMatrix) (y : 𝔰.FrameCoord → ℝ) : 𝔰.FrameMatrix :=
  Z * (1 + frameCoordEquiv 𝔰 y) * (1 + topPart (frameCoordEquiv 𝔰 y))⁻¹

/-- `∂_d Y⊥` at `y`. -/
def perpChartDeriv (Z : 𝔰.FrameMatrix) (y : 𝔰.FrameCoord → ℝ) (d : 𝔰.FrameCoord) :
    𝔰.FrameMatrix :=
  Z * (frameCoordEquiv 𝔰 (Pi.single d 1) -
      (1 + frameCoordEquiv 𝔰 y) * (1 + topPart (frameCoordEquiv 𝔰 y))⁻¹ *
        topPart (frameCoordEquiv 𝔰 (Pi.single d 1))) *
    (1 + topPart (frameCoordEquiv 𝔰 y))⁻¹

end Reordered

/-! ## The `E⊥` bounds per coordinate -/

section PerpBounds

lemma frameCoordEquiv_single_apply (d : 𝔰.FrameCoord) (a b : Fin (𝔰.ϱ + 1)) :
    frameCoordEquiv 𝔰 (Pi.single d 1) a b =
      if (a, b) = d.2 then (if d.1 = 0 then 1 else Complex.I) else 0 := by
  obtain ⟨e, r, c⟩ := d
  rw [frameCoordEquiv_apply]
  fin_cases e <;> by_cases h : (a, b) = (r, c) <;> simp_all [Prod.ext_iff]

lemma topPart_single_of_ne {d : 𝔰.FrameCoord} (hd : d.2.1 ≠ last 𝔰.ϱ) :
    topPart (frameCoordEquiv 𝔰 (Pi.single d 1)) = frameCoordEquiv 𝔰 (Pi.single d 1) := by
  ext a b
  by_cases ha : a = last 𝔰.ϱ
  · subst ha
    simp only [topPart, of_apply, if_true, frameCoordEquiv_single_apply]
    rw [if_neg]; rintro h; exact hd (congrArg Prod.fst h).symm
  · simp [topPart, ha]

lemma topPart_single_of_eq {d : 𝔰.FrameCoord} (hd : d.2.1 = last 𝔰.ϱ) :
    topPart (frameCoordEquiv 𝔰 (Pi.single d 1)) = 0 := by
  ext a b
  by_cases ha : a = last 𝔰.ϱ
  · simp [topPart, ha]
  · have h : (a, b) ≠ d.2 := fun h ↦ ha ((congrArg Prod.fst h).trans hd)
    simp [topPart, ha, frameCoordEquiv_single_apply, h]

lemma norm_frameCoordEquiv_single_le (d : 𝔰.FrameCoord) :
    ‖frameCoordEquiv 𝔰 (Pi.single d 1)‖ ≤ 1 := by
  grw [l2_opNorm_le_sum_norm]
  simp only [frameCoordEquiv_single_apply]
  refine le_of_eq ?_
  calc ∑ a, ∑ b, ‖if (a, b) = d.2 then (if d.1 = 0 then (1 : ℂ) else Complex.I) else 0‖
      = ∑ a, ∑ b, if (a, b) = d.2 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs <;> simp
    _ = 1 := by
        rw [← Fintype.sum_prod_type' (f := fun a b ↦ if (a, b) = d.2 then (1 : ℝ) else 0)]
        simp

/-- The last-row part `E - topPart E` is bounded by the last-row entries. -/
lemma norm_sub_topPart_le (E : 𝔰.FrameMatrix) :
    ‖E - topPart E‖ ≤ ∑ b, ‖E (last 𝔰.ϱ) b‖ := by
  grw [l2_opNorm_le_sum_norm]
  rw [Fin.sum_univ_castSucc]
  simp [topPart, castSucc_ne_last]

lemma norm_topPart_le_sum (E : 𝔰.FrameMatrix) : ‖topPart E‖ ≤ ∑ a, ∑ b, ‖E a b‖ := by
  grw [l2_opNorm_le_sum_norm]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  simp only [topPart, of_apply]; split_ifs <;> simp

/-- **`∂E⊥` for a coordinate in a top row** (the cross term
is as small as the last-row side): `‖∂_d Y⊥‖ ≤ ‖Z‖ ‖E_last‖ ‖M⁻¹‖²`. -/
lemma norm_perpChartDeriv_top_le (Z : 𝔰.FrameMatrix) (y : 𝔰.FrameCoord → ℝ)
    {d : 𝔰.FrameCoord} (hd : d.2.1 ≠ last 𝔰.ϱ) (hu : IsUnit (1 + topPart (frameCoordEquiv 𝔰 y))) :
    ‖perpChartDeriv Z y d‖ ≤ ‖Z‖ * (∑ b, ‖frameCoordEquiv 𝔰 y (last 𝔰.ϱ) b‖) *
      ‖(1 + topPart (frameCoordEquiv 𝔰 y))⁻¹‖ ^ 2 := by
  rw [perpChartDeriv, topPart_single_of_ne hd]
  grw [norm_perpDeriv_top_le _ _ _ _ hu, norm_frameCoordEquiv_single_le, norm_sub_topPart_le,
    mul_one]

/-- **`∂E⊥` for a coordinate in the last row**: `‖∂_d Y⊥‖ ≤ ‖Z‖ ‖M⁻¹‖`. -/
lemma norm_perpChartDeriv_last_le (Z : 𝔰.FrameMatrix) (y : 𝔰.FrameCoord → ℝ)
    {d : 𝔰.FrameCoord} (hd : d.2.1 = last 𝔰.ϱ) :
    ‖perpChartDeriv Z y d‖ ≤ ‖Z‖ * ‖(1 + topPart (frameCoordEquiv 𝔰 y))⁻¹‖ := by
  rw [perpChartDeriv, topPart_single_of_eq hd]
  grw [norm_perpDeriv_last_le, norm_frameCoordEquiv_single_le, mul_one]

end PerpBounds

end New.RealPlace
