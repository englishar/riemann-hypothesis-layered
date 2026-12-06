module

public import Strip.New.Strip.Cover.SmoothOmega
public import Strip.New.Strip.Cover.FixerChart

set_option autoImplicit false

/-! # The cross term of `ω′` against the fixer phase `β`

* `omegaK_add_right`, `omegaK_self` (`ω′(X, X) = 0`), and **`omegaK_add_add`**:
  `ω′(u + v, r + v) = ω′(u, r) + ω′(u, v) + ω′(v, r)`.
* **`omegaK_eq_chartBilin`**: if `kBlock X = M·𝒴` and `kBlock V = −M·W`, then
  `ω′(X, V) = chartBilin M 𝒴 (−Wᴴ)`. With `X = X_j(z, Λ)`, `V = ρ̂(Λ⁻¹O_t)/√x_j`,
  `M = (Λ⁻¹Z)_{ϱϱ}/√x_j` and `W = Y H⁻¹ = −Bᴴ`, the `z × t` cross term of `ω′` is
  `chartBilin M (𝒴(k₀z)) B`: the row weights `M` (depending on `Λ`, `x_j`) do not cancel against
  the fixer's `chartBilin 1 (𝒴(k₀z)) B`, and no single class chart `Q` can absorb them.
-/

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

/-! ### The weighted phase `ω_G(X, r) = skew(G Y_X (G Y_r)ᴴ)`

With `G = √x_j·Z_ϱ⁻¹Λ_ϱ` (left multiplication only, so `R_U`-invariance is kept), the `z × t`
cross term is exactly `chartBilin 1 𝒴 (−Wᴴ)`: `G·M = 1` absorbs the row weights
`M = Λ_ϱ⁻¹Z_ϱ/√x_j`. With `W = −Bᴴ` it is `chartBilin 1 𝒴 B`, which cancels the fixer's `−β`.
-/

variable (D) in
/-- The weighted `ω`-matrix `½(G Y_X (G Y_R)ᴴ − G Y_R (G Y_X)ᴴ)`. -/
def omegaMatW (G : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (X R : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
  (1 / 2 : ℂ) • (G * kBlock D X * (G * kBlock D R)ᴴ - G * kBlock D R * (G * kBlock D X)ᴴ)

/-! ### The `n`-row weight `G_Λ = √x_j P_Λ^{−1/2}V_Λᴴ`

`kCols M` is the full `n × κ` block, so `G : ϱ × n` may annihilate the component `p_Λ ⊥ range C_E`.
If `G·C = 1` and `G` kills the remainders, the `z × t` term is exactly `chartBilin 1 𝒴 B` (no `e₀`
remainder: `N = 0` after recentring by `u_a`).
-/

variable (D) in
/-- The `n × κ` block (all rows, the `κ` columns) of a slice-shaped matrix. -/
def kCols (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) : Matrix (Fin (n D)) D.shape.κ ℂ :=
  fun i k => M i (Fintype.equivFin _ (Sum.inl k))

lemma kCols_mul_diagK (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ)
    (H : Matrix D.shape.κ D.shape.κ ℂ) : kCols D (M * diagK H) = kCols D M * H := by
  ext i k
  simp only [kCols, diagK, Matrix.mul_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← (Fintype.equivFin (D.shape.κ ⊕ Fin (D.shape.ϱ + 1))).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

lemma norm_kCols_le (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    ‖kCols D M‖ ≤ ‖M‖ := by
  rw [frob_norm_eq, frob_norm_eq]
  refine Real.sqrt_le_sqrt ?_
  exact frobSq_submatrix_le M (f := id) (g := fun k => Fintype.equivFin _ (Sum.inl k))
    Function.injective_id ((Fintype.equivFin _).injective.comp Sum.inl_injective)

variable (D) in
/-- `½(Y_X Y_Rᴴ − Y_R Y_Xᴴ)` on the full `n × κ` blocks. -/
def omegaMatFull (X R : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    Matrix (Fin (n D)) (Fin (n D)) ℂ :=
  (1 / 2 : ℂ) • (kCols D X * (kCols D R)ᴴ - kCols D R * (kCols D X)ᴴ)

variable (D) in
/-- The `n`-row weighted phase `ω_G(X, r) = skewCoords(G·ω_full·Gᴴ)`, `G : ϱ × n`. -/
def omegaKN (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (X r : AhatE D) : CellIdx D → ℝ :=
  skewCoords (G * omegaMatFull D (frobMat D X) (frobMat D r) * Gᴴ)

lemma omegaKN_add_left (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (X X' r : AhatE D) :
    omegaKN D G (X + X') r = omegaKN D G X r + omegaKN D G X' r := by
  have hk : ∀ M N : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ,
      kCols D (M + N) = kCols D M + kCols D N := fun _ _ => rfl
  rw [omegaKN, omegaKN, omegaKN, frobMat_add, omegaMatFull, omegaMatFull, omegaMatFull, hk,
    ← skewCoords_add]
  congr 1
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma omegaKN_add_right (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (X r r' : AhatE D) :
    omegaKN D G X (r + r') = omegaKN D G X r + omegaKN D G X r' := by
  have hk : ∀ M N : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ,
      kCols D (M + N) = kCols D M + kCols D N := fun _ _ => rfl
  rw [omegaKN, omegaKN, omegaKN, frobMat_add, omegaMatFull, omegaMatFull, omegaMatFull, hk,
    ← skewCoords_add]
  congr 1
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, smul_add, smul_sub,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

lemma omegaKN_self (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (X : AhatE D) :
    omegaKN D G X X = 0 := by
  rw [omegaKN, omegaMatFull, sub_self, smul_zero, Matrix.mul_zero, Matrix.zero_mul]
  funext p; simp [skewCoords]

/-- `ω_G(u + v, r + v) = ω_G(u, r) + ω_G(u, v) + ω_G(v, r)` (`n`-row weight). -/
theorem omegaKN_add_add (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (u v r : AhatE D) :
    omegaKN D G (u + v) (r + v) = omegaKN D G u r + omegaKN D G u v + omegaKN D G v r := by
  rw [omegaKN_add_left, omegaKN_add_right, omegaKN_add_right, omegaKN_self, add_zero]

/-- **Constant-weight form**: with a constant `G` and `G·C = Q` (no exact left
inverse), `ω_G(X, V) = chartBilin Q 𝒴 B`; the mismatch to the class chart is carried by `Q`. -/
theorem omegaKN_eq_chartBilin (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ)
    (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (hGC : G * C = Q) (X V : AhatE D)
    (Yc : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (B : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ)
    (pX pV : Matrix (Fin (n D)) D.shape.κ ℂ) (hpX : G * pX = 0) (hpV : G * pV = 0)
    (hX : kCols D (frobMat D X) = C * Yc + pX) (hV : kCols D (frobMat D V) = C * Bᴴ + pV) :
    omegaKN D G X V = skewCoords ((2⁻¹ : ℂ) • (Q * Yc * (Q * Bᴴ)ᴴ - Q * Bᴴ * (Q * Yc)ᴴ)) := by
  have h1 : G * kCols D (frobMat D X) = Q * Yc := by
    rw [hX, Matrix.mul_add, hpX, add_zero, ← Matrix.mul_assoc, hGC]
  have h2 : G * kCols D (frobMat D V) = Q * Bᴴ := by
    rw [hV, Matrix.mul_add, hpV, add_zero, ← Matrix.mul_assoc, hGC]
  have e : G * omegaMatFull D (frobMat D X) (frobMat D V) * Gᴴ =
      (1 / 2 : ℂ) • ((G * kCols D (frobMat D X)) * (G * kCols D (frobMat D V))ᴴ -
        (G * kCols D (frobMat D V)) * (G * kCols D (frobMat D X))ᴴ) := by
    simp only [omegaMatFull, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [omegaKN, e, h1, h2, show (1 / 2 : ℂ) = 2⁻¹ by norm_num]

/-- The constant-weight phase is `chartBilin Q 𝒴 B` (`= skewCoords(Q skew(𝒴B) Qᴴ)`). -/
theorem omegaKN_eq_chartBilin' (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ)
    (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (hGC : G * C = Q) (X V : AhatE D)
    (Yc : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (B : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ)
    (pX pV : Matrix (Fin (n D)) D.shape.κ ℂ) (hpX : G * pX = 0) (hpV : G * pV = 0)
    (hX : kCols D (frobMat D X) = C * Yc + pX) (hV : kCols D (frobMat D V) = C * Bᴴ + pV) :
    omegaKN D G X V = chartBilin D Q Yc B := by
  rw [omegaKN_eq_chartBilin G C Q hGC X V Yc B pX pV hpX hpV hX hV, chartBilin, skewM]
  congr 1
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ### The `Λ`-dependent piece weight `G(Λ) = √x·Q_j·C_Λ⁺` (exact `Q_j`) -/

/-- The piece weight `√x·Q_j·(CᴴC)⁻¹Cᴴ`. -/
def pieceWeight (Qj : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (x : ℝ) : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ :=
  ((Real.sqrt x : ℝ) : ℂ) • (Qj * (Cᴴ * C)⁻¹ * Cᴴ)

theorem pieceWeight_mul (Qj : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det) (x : ℝ) :
    pieceWeight Qj C x * C = ((Real.sqrt x : ℝ) : ℂ) • Qj := by
  rw [pieceWeight, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul _ hC, Matrix.mul_one]

theorem pieceWeight_mul_perp (Qj : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ) (x : ℝ) {p : Matrix (Fin (n D)) D.shape.κ ℂ}
    (hp : Cᴴ * p = 0) : pieceWeight Qj C x * p = 0 := by
  rw [pieceWeight, Matrix.smul_mul, Matrix.mul_assoc, hp, Matrix.mul_zero, smul_zero]

/-- **The piece-weight cross term is `chartBilin Q_j 𝒴 B` exactly**: no
remainder, and the `p`-parts (`⊥ range C`) are annihilated. -/
theorem omegaKN_pieceWeight_eq (Qj : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    {C : Matrix (Fin (n D)) (Fin D.shape.ϱ) ℂ} (hC : IsUnit (Cᴴ * C).det) (X V : AhatE D)
    (Yc : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (B : Matrix D.shape.κ (Fin D.shape.ϱ) ℂ)
    (pX pV : Matrix (Fin (n D)) D.shape.κ ℂ) (hpX : Cᴴ * pX = 0) (hpV : Cᴴ * pV = 0)
    (hX : kCols D (frobMat D X) = C * Yc + pX) (hV : kCols D (frobMat D V) = C * Bᴴ + pV) :
    omegaKN D (pieceWeight Qj C 1) X V = chartBilin D Qj Yc B :=
  omegaKN_eq_chartBilin' _ C Qj (by rw [pieceWeight_mul Qj hC]; simp) X V Yc B pX pV
    (pieceWeight_mul_perp Qj C 1 hpX) (pieceWeight_mul_perp Qj C 1 hpV) hX hV

end New.Strip34.Cover
