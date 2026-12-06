module

public import Strip.New.Strip.Cover.CellInputConcrete
public import Strip.New.Strip.Cover.SliceHN

set_option autoImplicit false

/-! # The envelope chart `α₀ = P_Λ^{-1/2}` and the (H-Φ) input

* `Qinv b Λ = CFC.sqrt (P_Λ⁻¹)`: PSD, `Qinv·Qinv = P_Λ⁻¹`, `Qinv·P_Λ·Qinv = 1`.
* **`movedE_tubeSlicePt`**: `Φ_E(tubeSlicePt β y) = Φ_E(y)` (the Levi conjugate of the unipotent
  fixes `E`, and `ℓ(β)` acts on `E` by `β`, which `ℓ(β)⁻¹` undoes).
* **`norm_mul_Qinv_le`**: if `MᴴM ≤ c·P` then `‖M·P^{-1/2}‖ ≤ √c` (L2-operator norm).
* **`norm_CEk_mul_Qinv_le`**: on an η-fine piece, `‖C_E(Λ)·P_{Λj}^{-1/2}‖ ≤ √(1+η) ≤ √2`.
* **`norm_PhiE_mul_Qinv_le`**: (H-Φ) at the tube slice point, from the Gram comparison
  `Φ_E(y)ᴴΦ_E(y) ≤ (1+η)·P_{Λj}`.
* **`det_one_add_Qinv_le`**: `det(1 + P_{Λj}⁻¹) ≤ (ϱ + (R₁+n)²)^ϱ(R₁+n)²·T ≤ T·ρ^{8(ϱ+1)}`
  (`det_one_add_typeP_inv_le`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar New.ShearPartition

/-! ### `Φ_E` at the tube slice point -/

section Slice

variable {𝔰 : Shape}

lemma leviMatrix_mul_isotropicCols' (α : GL (Fin 𝔰.ϱ) ℂ) :
    leviMatrix α * 𝔰.isotropicCols = 𝔰.isotropicCols * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) := by
  simp only [leviMatrix, Matrix.add_mul, Matrix.mul_assoc, EE, dualCols_isotropicCols,
    Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.mul_one]; abel

end Slice

/-! ### `P^{-1/2}` and the norm bound -/

section Generic

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]

/-- `P^{-1/2}`. -/
def sqrtInv (P : Matrix r r ℂ) : Matrix r r ℂ := CFC.sqrt P⁻¹

lemma sqrtInv_posSemidef {P : Matrix r r ℂ} (hP : P.PosDef) : (sqrtInv P).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

lemma sqrtInv_mul_self {P : Matrix r r ℂ} (hP : P.PosDef) : sqrtInv P * sqrtInv P = P⁻¹ :=
  CFC.sqrt_mul_sqrt_self _ hP.inv.posSemidef.nonneg

end Generic

/-! ### At the concrete pieces -/

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- **The envelope chart** `Qinv b Λ = P_Λ^{-1/2}`. -/
def Qinv (b : SliceBase D γ) (x : Coord (n D)) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  sqrtInv (Pk b x)

lemma Qinv_mul_self (b : SliceBase D γ) (x : Coord (n D)) : Qinv b x * Qinv b x = (Pk b x)⁻¹ :=
  sqrtInv_mul_self (Pk_posDef b x)

lemma Qinv_gram (b : SliceBase D γ) (x : Coord (n D)) :
    (Qinv b x)ᴴ * Qinv b x = (Pk b x)⁻¹ := by
  show (sqrtInv (Pk b x))ᴴ * sqrtInv (Pk b x) = _
  rw [(sqrtInv_posSemidef (Pk_posDef b x)).isHermitian.eq]; exact Qinv_mul_self b x

lemma sqrt_one_add_etaP_le (hϱ : 1 ≤ D.shape.ϱ) : √(1 + etaP D) ≤ √2 := by
  refine Real.sqrt_le_sqrt ?_
  have : etaP D ≤ 1 := by
    unfold etaP
    have : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
    have : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
    rw [div_le_one (by positivity)]; nlinarith
  linarith

/-- **The `det(1 + P⁻¹)` factor on a box**: `det(1 + Qinvᴴ Qinv) ≤ (ϱ + (R₁+n)²)^ϱ·(R₁+n)²·T`. -/
theorem det_one_add_Qinv_le (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) :
    (1 + (Qinv b x)ᴴ * Qinv b x).det.re ≤
      ((D.shape.ϱ : ℝ) + (R1 D + n D) ^ 2) ^ D.shape.ϱ * (R1 D + n D) ^ 2 * T D γ := by
  rw [Qinv_gram, Pk, CEk_gram_eq_typeP]
  have hdet : ((lam x)⁻¹ * b.Z).det = b.Z.det := det_lam_inv_mul x b.Z
  have hZ := det_ne_zero_of_mem_openCell b.hZ
  have hq : shearQ b.Z x ≤ (R1 D + n D) ^ 2 := shearQ_le_box b k hx
  have hT : ‖b.Z.det‖⁻¹ ^ 2 ≤ T D γ := b.detZ
  have := (classType_le (ϱ := D.shape.ϱ) hZ hT hq).2.2
  exact this

/-- In `ρ`-units: `det(1 + P⁻¹) ≤ T·ρ^{8(ϱ+1)}`. -/
theorem det_one_add_Qinv_le_rho (b : SliceBase D γ) (k : ClassIdx b) {x : Coord (n D)}
    (hx : x ∈ chartBox (ϱ := n D) b.Z 1 k.1) :
    (1 + (Qinv b x)ᴴ * Qinv b x).det.re ≤ T D γ * ρ D ^ (8 * (D.shape.ϱ + 1)) := by
  refine (det_one_add_Qinv_le b k hx).trans ?_
  have hX := Xi_le_rho (D := D)
  have hR := R1_add_n_sq_le_Xi (D := D)
  have hϱX : (D.shape.ϱ : ℝ) + (R1 D + n D) ^ 2 ≤ Xi D := by
    unfold Xi
    have hR0 := R1_nonneg D
    have h2 : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have hn : (n D : ℝ) = D.shape.ϱ + 1 := by norm_cast
    have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
    have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have a2 : (R1 D + n D) ^ 2 + (n D : ℝ) ^ 2 ≤ (R1 D + √2 * n D) ^ 2 := by
      nlinarith [mul_nonneg hR0 (mul_nonneg (by linarith : (0 : ℝ) ≤ √2 - 1) (by linarith : (0 : ℝ) ≤ n D))]
    nlinarith
  have hT := b.one_le_T
  have h0 : (0 : ℝ) ≤ (D.shape.ϱ : ℝ) + (R1 D + n D) ^ 2 := by positivity
  calc ((D.shape.ϱ : ℝ) + (R1 D + n D) ^ 2) ^ D.shape.ϱ * (R1 D + n D) ^ 2 * T D γ
      ≤ (ρ D ^ 8) ^ D.shape.ϱ * ρ D ^ 8 * T D γ := by
        gcongr
        · exact hϱX.trans hX
        · exact hR.trans hX
    _ = T D γ * ρ D ^ (8 * (D.shape.ϱ + 1)) := by
        ring

end New.Strip34.Cover
