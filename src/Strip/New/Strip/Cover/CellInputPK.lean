module

public import Strip.New.Strip.Cover.ClassSmoothP
public import Strip.New.Strip.Cover.SmoothFrob

set_option autoImplicit false

/-! # The concrete data for `CellInputP` / `SmoothInputP` at `sliceShearK`


* `CEk b Λ = Λ⁻¹·(𝔉(γ_Z)E)` (`lam_hatY_split` at `L = Λ⁻¹`, `γ = gramSection Z`; `𝔉E = Z_E`),
  `Kk b Λ = Λ⁻¹·(𝔉(γ_Z)X)`, `Ak b Λ = cplus (CEk b Λ) * Kk b Λ` (`Ak_eq` is `rfl`).
* `measurable_Ak` (entrywise), **`isUnit_CEk`**: `det(CEᴴCE) ≠ 0` for every `Λ` (`Λ` is unipotent and
  `Z_E` has full column rank since `Z ∈ Ω`).
* **`SmoothInputP.frob`**: `X_j(z, Λ) = x_j^{-1/2}·frobL(Λ⁻¹·AK b z)` (the same node point as
  `SmoothInput.frob`, `AK b z = (sliceShearK b _ _).A z`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- `C_E(Λ) = Λ⁻¹·𝔉(γ_Z)E`. -/
def CEk (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ :=
  (lam x)⁻¹ * (fRows (gramSection b.Z) * D.shape.isotropicCols)

/-- `K(Λ) = Λ⁻¹·𝔉(γ_Z)X`. -/
def Kk (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin (n D)) D.shape.κ ℂ :=
  (lam x)⁻¹ * (fRows (gramSection b.Z) * D.shape.definiteCols)

/-- **The recentring offset** `A_Λ = C_E(Λ)⁺·K(Λ)`. -/
def Ak (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ :=
  cplus (CEk b x) * Kk b x

lemma Ak_eq (b : SliceBase D γ) (x : Coord (n D)) : Ak b x = cplus (CEk b x) * Kk b x := rfl

lemma continuous_lam_inv_mul {m : Type*} (M : Matrix (Fin (n D)) m ℂ) :
    Continuous fun x : Coord (n D) ↦ (lam x)⁻¹ * M :=
  continuous_lam_inv.matrix_mul continuous_const

lemma measurable_CEk (b : SliceBase D γ) (a : Fin (n D)) (q : Fin D.shape.ϱ) :
    Measurable fun x ↦ CEk b x a q :=
  ((continuous_apply q).comp ((continuous_apply a).comp
    (continuous_lam_inv_mul (D := D) _))).measurable

/-- `Z_E` has full column rank, so `C_E(Λ)` does: `det(C_EᴴC_E) ≠ 0`. -/
theorem isUnit_CEk (b : SliceBase D γ) (x : Coord (n D)) :
    IsUnit ((CEk b x)ᴴ * CEk b x).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : star v ⬝ᵥ (((CEk b x)ᴴ * CEk b x) *ᵥ v) = 0 := by rw [hMv, dotProduct_zero]
  rw [dotProduct_mulVec_self, dotProduct_star_self_eq_zero] at h1
  -- `Λ⁻¹ (Z_E v) = 0`, so `Z_E v = 0`.
  have h2 : (fRows (gramSection b.Z) * D.shape.isotropicCols) *ᵥ v = 0 := by
    have e : (fRows (gramSection b.Z) * D.shape.isotropicCols) *ᵥ v = lam x *ᵥ (CEk b x *ᵥ v) := by
      rw [CEk, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        (by rw [(isLU_lam x).det]; exact isUnit_one), Matrix.one_mul]
    rw [e, h1, mulVec_zero]
  -- extend `v` by `0` in the last coordinate: `Z w = 0`.
  set w : Fin (D.shape.ϱ + 1) → ℂ := Fin.lastCases 0 v with hw
  have hZ : b.Z *ᵥ w = 0 := by
    funext i
    have := congrFun h2 i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [hw, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
    rw [← this]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fRows_mul_isotropicCols_apply, realFrameGram_gramSection b.hZ]
  have hw0 : w = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (det_ne_zero_of_mem_openCell b.hZ) hZ
  exact hv (funext fun a ↦ by
    have := congrFun hw0 a.castSucc
    simpa [hw, Fin.lastCases_castSucc] using this)

lemma measurable_Ak (b : SliceBase D γ) (a : Fin D.shape.ϱ) (q : D.shape.κ) :
    Measurable fun x ↦ Ak b x a q := by
  -- `Ak = (CᴴC)⁻¹CᴴK` with `det(CᴴC) ≠ 0` everywhere: write the inverse as `det⁻¹ • adj`.
  have e : (fun x ↦ Ak b x a q) = fun x ↦ (((CEk b x)ᴴ * CEk b x).det)⁻¹ *
      (((CEk b x)ᴴ * CEk b x).adjugate * (CEk b x)ᴴ * Kk b x) a q := by
    funext x
    rw [Ak, cplus, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
  rw [e]
  have hC : Continuous fun x : Coord (n D) ↦ CEk b x := continuous_lam_inv_mul (D := D) _
  have hK : Continuous fun x : Coord (n D) ↦ Kk b x := continuous_lam_inv_mul (D := D) _
  have hd : Continuous fun x : Coord (n D) ↦ ((CEk b x)ᴴ * CEk b x).det :=
    (hC.matrix_conjTranspose.matrix_mul hC).matrix_det
  have hr : Continuous fun x : Coord (n D) ↦
      (((CEk b x)ᴴ * CEk b x).adjugate * (CEk b x)ᴴ * Kk b x) a q :=
    (continuous_apply q).comp ((continuous_apply a).comp
      ((((hC.matrix_conjTranspose.matrix_mul hC).matrix_adjugate).matrix_mul
        hC.matrix_conjTranspose).matrix_mul hK))
  exact hd.measurable.inv.mul hr.measurable

/-! ### Item (d): `recentre_le` from the support bounds -/

section Recentre

open scoped Matrix.Norms.Frobenius

lemma frobSq_cols' {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) :
    frobSq M = ∑ j, nsq (fun i ↦ M i j) := by
  rw [frobSq, Finset.sum_comm]; rfl

lemma col_mul' {m k l : Type*} [Fintype k] (N : Matrix m k ℂ) (M : Matrix k l ℂ) (j : l) :
    (fun i ↦ (N * M) i j) = N *ᵥ (fun i ↦ M i j) := by
  funext i; simp [Matrix.mul_apply, mulVec, dotProduct]

/-- **Projection** in Frobenius form: `|C·C⁺M|² ≤ |M|²`. -/
lemma frobSq_proj_le {m r l : Type*} [Fintype m] [Fintype r] [DecidableEq r] [Fintype l]
    (C : Matrix m r ℂ) (hC : IsUnit (Cᴴ * C).det) (M : Matrix m l ℂ) :
    frobSq (C * (cplus C * M)) ≤ frobSq M := by
  rw [frobSq_cols', frobSq_cols']
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [col_mul', col_mul', cplus, ← mulVec_mulVec]
  exact nsq_proj_le C hC _

/-- **Loewner** in Frobenius form: `QᴴQ ≤ 2CᴴC` gives `|QN|² ≤ 2|CN|²`. -/
lemma frobSq_loewner_le {m r l : Type*} [Fintype m] [Fintype r] [Fintype l]
    (C : Matrix m r ℂ) (Q : Matrix r r ℂ) (hLo : ((2 : ℂ) • (Cᴴ * C) - Qᴴ * Q).PosSemidef)
    (N : Matrix r l ℂ) : frobSq (Q * N) ≤ 2 * frobSq (C * N) := by
  rw [frobSq_cols', frobSq_cols', Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [col_mul', col_mul']
  exact nsq_le_of_loewner C Q hLo _

lemma frobSq_nonneg' {m l : Type*} [Fintype m] [Fintype l] (M : Matrix m l ℂ) : 0 ≤ frobSq M := by
  unfold frobSq; positivity

/-- `q(Λ) = |Λ⁻¹Ŷ|² + |Λ⁻¹Z|²` (the two column blocks of `𝒜̂`). -/
lemma shearQ_AK_eq (b : SliceBase D γ) (z : D.shape.G₁) (x : Coord (n D)) :
    shearQ (AK b z) x = frobSq ((lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z)) +
      frobSq ((lam x)⁻¹ * realFrameGram (gramSection b.Z)) := by
  have e : ∀ i j, ((lam x)⁻¹ * AK b z) i j =
      ((lam x)⁻¹ * sliceMatN (gramSection b.Z) (b.k₀ * z)) i ((Fintype.equivFin _).symm j) :=
    fun _ _ ↦ rfl
  unfold shearQ frobSq
  simp_rw [e]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Equiv.sum_comp (Fintype.equivFin _).symm
    (fun s ↦ ‖((lam x)⁻¹ * sliceMatN (gramSection b.Z) (b.k₀ * z)) i s‖ ^ 2),
    Fintype.sum_sum_type]
  simp only [sliceMatN, Matrix.mul_fromCols, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

/-- `|K(Λ)|² ≤ |Λ⁻¹Z|²` (`𝔉X = ν·𝔷̂e₀ᵀ`, `ν ≤ 1`). -/
lemma frobSq_Kk_le (b : SliceBase D γ) (x : Coord (n D)) :
    frobSq (Kk b x) ≤ frobSq ((lam x)⁻¹ * realFrameGram (gramSection b.Z)) := by
  set ν : ℝ := √(oneSubNormSqInvCorner b.Z)
  have hν0 : 0 ≤ ν := Real.sqrt_nonneg _
  have hν1 : ν ≤ 1 := Real.sqrt_le_one.2 (by
    unfold oneSubNormSqInvCorner; nlinarith [sq_nonneg ‖invCorner b.Z‖])
  set W := (lam x)⁻¹ * realFrameGram (gramSection b.Z)
  have hK : ∀ i j, Kk b x i j = (ν : ℂ) * (W i (Fin.last D.shape.ϱ) *
      (if j = D.shape.k₀ then 1 else 0)) := by
    intro i j
    have h1 : Kk b x = (ν : ℂ) • (((lam x)⁻¹ * (fRows (gramSection b.Z) * D.shape.zCol)) *
        e0Row D.shape) := by
      rw [Kk, fRows_gramSection_definite b.hZ, Matrix.mul_smul, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.mul_assoc]
    have h2 : ∀ i', ((lam x)⁻¹ * (fRows (gramSection b.Z) * D.shape.zCol)) i' () =
        W i' (Fin.last D.shape.ϱ) := by
      intro i'
      simp only [W, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← fRows_mul_zCol_apply]; simp [Matrix.mul_apply]
    have h3 : ∀ (M : Matrix (Fin (n D)) Unit ℂ) i' j', (M * e0Row D.shape) i' j' =
        M i' () * (if j' = D.shape.k₀ then 1 else 0) := by
      intro M i' j'
      by_cases h : j' = D.shape.k₀ <;>
        simp [Matrix.mul_apply, e0Row, inclMatrix, Matrix.one_apply, h, eq_comm]
    rw [h1, Matrix.smul_apply, smul_eq_mul, h3, h2]
  unfold frobSq
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [hK]
  calc ∑ j : D.shape.κ, ‖(ν : ℂ) * (W i (Fin.last D.shape.ϱ) * if j = D.shape.k₀ then 1 else 0)‖ ^ 2
      = ν ^ 2 * ‖W i (Fin.last D.shape.ϱ)‖ ^ 2 := by
        simp only [norm_mul, mul_ite, mul_one, mul_zero, apply_ite, norm_zero]
        rw [Finset.sum_eq_single D.shape.k₀ (fun j _ hj ↦ by simp [hj]) (by simp)]
        simp [Complex.norm_real, abs_of_nonneg hν0]; ring
    _ ≤ 1 * ‖W i (Fin.last D.shape.ϱ)‖ ^ 2 := by
        gcongr; nlinarith
    _ ≤ ∑ a, ‖W i a‖ ^ 2 := by
        rw [one_mul]
        exact Finset.single_le_sum (f := fun a ↦ ‖W i a‖ ^ 2) (fun _ _ ↦ by positivity)
          (Finset.mem_univ _)

/-- `C_g` of the recentring element is Hermitian (`−½AAᴴ`), so its chart shift vanishes. -/
lemma fixerChartShift_recentreU (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (A : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) :
    fixerChartShift D Q (fcC (recentreU A)) = 0 := by
  have hC : fcC (recentreU A) = -((2⁻¹ : ℂ) • (A * Aᴴ)) := by
    have hED : D.shape.isotropicColsᴴ * D.shape.dualCols = 0 := ED
    have hEX : D.shape.isotropicColsᴴ * D.shape.definiteCols = 0 := EX
    have hEE : D.shape.isotropicColsᴴ * D.shape.isotropicCols = 1 := EE
    rw [fcC, recentreU, Matrix.mul_assoc, unipotentOf_mul_dualCols]
    simp only [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, hED, hEX, hEE, Matrix.zero_mul,
      Matrix.one_mul, map_zero, zero_sub, sub_zero, zero_add, conjTranspose_neg, neg_mul_neg,
      sub_neg_eq_add]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hs : skewM (fcC (recentreU A)) = 0 := by
    rw [hC, skewM, conjTranspose_neg, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    simp
  rw [fixerChartShift, hs, Matrix.mul_zero, Matrix.zero_mul]
  funext q; simp [skewCoords]

/-- `|β_Q(Y, Aᴴ)| ≤ |QY||QA|`. -/
lemma eNorm'_chartBilin_le (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (Y A : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) :
    eNorm' (chartBilin D Q Y Aᴴ) ≤ ‖Q * Y‖ * ‖Q * A‖ := by
  refine (eNorm'_skewCoords_le _).trans ?_
  have e : Q * skewM (Y * Aᴴ) * Qᴴ =
      (2⁻¹ : ℂ) • ((Q * Y) * (Q * A)ᴴ - (Q * A) * (Q * Y)ᴴ) := by
    rw [skewM, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
      conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [e, norm_smul]
  have h1 : ‖(Q * Y) * (Q * A)ᴴ‖ ≤ ‖Q * Y‖ * ‖Q * A‖ :=
    (Matrix.frobenius_norm_mul _ _).trans (by rw [Matrix.frobenius_norm_conjTranspose])
  have h2 : ‖(Q * A) * (Q * Y)ᴴ‖ ≤ ‖Q * Y‖ * ‖Q * A‖ :=
    (Matrix.frobenius_norm_mul _ _).trans (by rw [Matrix.frobenius_norm_conjTranspose, mul_comm])
  have h3 := norm_sub_le ((Q * Y) * (Q * A)ᴴ) ((Q * A) * (Q * Y)ᴴ)
  have : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
  rw [this]; linarith

/-- **`recentre_le` at `sliceShearK`**, proved: on the support
`|Λ⁻¹𝒜̂(z)|² ≤ R₁²` and with the Loewner bound `QᴴQ ≤ 2C_E(Λ)ᴴC_E(Λ)`,
`|chartS Q (g_Λ⁻¹k₀z) − chartS Q (k₀z)| = |β_Q(𝒴, A_Λᴴ)| ≤ |Q𝒴||QA| ≤ 4R₁² ≤ R_c`
(`S′_g = 0`; `|Q(𝒴 + A)|² ≤ 2|C(𝒴 + A)|² ≤ 2|Λ⁻¹Ŷ|²`, `|QA|² ≤ 2|CA|² ≤ 2|K|² ≤ 2|Λ⁻¹Z|²`). -/
theorem recentre_le_k (b : SliceBase D γ) (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (x : Coord (n D)) (hLo : ((2 : ℂ) • ((CEk b x)ᴴ * CEk b x) - Qᴴ * Q).PosSemidef)
    (z : D.shape.G₁) (hq : shearQ (AK b z) x ≤ R1 D ^ 2) :
    eNorm' (chartS D Q ((recentreU (Ak b x))⁻¹ * (b.k₀ * z)) - chartS D Q (b.k₀ * z)) ≤ Rc D := by
  have hC := isUnit_CEk b x
  have hLY : (lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z) =
      CEk b x * canonY (b.k₀ * z) + Kk b x := by
    rw [hatY, Matrix.mul_add, CEk, Kk]; simp only [Matrix.mul_assoc]
  set C := CEk b x
  set Y := canonY (b.k₀ * z)
  set A := Ak b x
  have e1 : chartS D Q ((recentreU A)⁻¹ * (b.k₀ * z)) - chartS D Q (b.k₀ * z) =
      -chartBilin D Q Y Aᴴ := by
    rw [chartS_recentre, fixerChartShift_recentreU]; abel
  rw [e1, ← eNorm'_neg, neg_neg]
  -- the support bounds
  have hsplit := shearQ_AK_eq b z x
  have hH0 := frobSq_nonneg' ((lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z))
  have hZ0 := frobSq_nonneg' ((lam x)⁻¹ * realFrameGram (gramSection b.Z))
  have hcc : cplus C * C = 1 := by
    rw [cplus, Matrix.mul_assoc, nonsing_inv_mul _ hC]
  have hYA : cplus C * ((lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z)) = Y + A := by
    rw [hLY, Matrix.mul_add, ← Matrix.mul_assoc, hcc, Matrix.one_mul]
    exact congrArg (Y + ·) (Ak_eq b x).symm
  have b1 : frobSq (Q * (Y + A)) ≤ 2 * R1 D ^ 2 := by
    have := frobSq_loewner_le C Q hLo (Y + A)
    have h2 := frobSq_proj_le C hC ((lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z))
    rw [hYA] at h2
    linarith
  have b2 : frobSq (Q * A) ≤ 2 * R1 D ^ 2 := by
    have := frobSq_loewner_le C Q hLo A
    have h2 := frobSq_proj_le C hC (Kk b x)
    have h3 := frobSq_Kk_le b x
    rw [← Ak_eq] at h2
    linarith
  have hR := R1_nonneg D
  set u := ‖Q * (Y + A)‖
  set v := ‖Q * A‖
  have hu : u ^ 2 ≤ 2 * R1 D ^ 2 := by rw [frob_norm_sq]; exact b1
  have hv : v ^ 2 ≤ 2 * R1 D ^ 2 := by rw [frob_norm_sq]; exact b2
  have hQY : ‖Q * Y‖ ≤ u + v := by
    have : Q * Y = Q * (Y + A) - Q * A := by rw [Matrix.mul_add]; abel
    rw [this]; exact norm_sub_le _ _
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  refine (eNorm'_chartBilin_le Q Y A).trans ?_
  calc ‖Q * Y‖ * v ≤ (u + v) * v := mul_le_mul_of_nonneg_right hQY hv0
    _ ≤ Rc D := by unfold Rc; nlinarith [sq_nonneg (u - v)]

end Recentre

variable {ρ' : ℝ} {b : SliceBase D γ} {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- **The concrete piece smoothing input** (item (e)): `X_j(z, Λ) = x_j^{-1/2}·frobL(Λ⁻¹·AK b z)`
— the node point of `SmoothInput.frob`, with `AK b z = (sliceShearK b hρ hρρ).A z`. -/
def SmoothInputP.frob (c : CellInputP (sliceShearK b hρ hρρ)) : SmoothInputP c where
  X j z x := (√(nodes (mC D) j))⁻¹ • frobL D ((lam x)⁻¹ * AK b z)
  measurable_X j :=
    (continuous_const_smul ((√(nodes (mC D) j))⁻¹ : ℝ)).measurable.comp (measurable_lam_inv_mul_A b)
  norm_X j z x := by
    show _ = shearQ (AK b z) x / _
    rw [norm_smul, mul_pow, norm_frobL_sq, Real.norm_eq_abs, abs_inv, inv_pow, sq_abs,
      Real.sq_sqrt (nodes_pos j).le, div_eq_inv_mul]
    rfl

end New.Strip34.Cover
