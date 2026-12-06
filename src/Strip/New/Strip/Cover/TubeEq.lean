module

public import Strip.New.Strip.Cover.SmoothSepHyp
public import Strip.New.Strip.Cover.RotUIso
public import Strip.New.Strip.Cover.SliceK

set_option autoImplicit false

/-! # The recentred chart and the node at `t z`

* **`CellInputP.S_fixer`** (hS at the recentred point): with the node fixer
  `f = k₀ t⁻¹ k₀⁻¹` and `g = recentreU A_Λ`,
  `S(tz, Λ) = S(z, Λ) + S′_{g⁻¹fg} − β_Q(𝒴(k₀z) + A_Λ, B_f + (H_f − 1)A_Λᴴ)`.
* `omegaKN_smul_left/right`, **`nodes_smul_omegaKN_cross`**: `x•ω_G(X, V) = ω_G(√x X, √x V)`.
* **`node_fixer_eq`** (the node at `t z` in kernel form): if `X(tz) = R_H(X(z) + V)` and the
  `√x_j`-scaled points split along `C`, then the node integral of the (`x_j`-weighted) piece
  phase at `t z` is `smoothKernel` with `u = X(z)`, `v = V`, `Sy = S(z)`,
  `Sx = c̃ − σ + x_j ω_G(V, ·)`, `ω = −x_j ω_G(X(z), ·)` (`integral_comp_rotU`,
  `omegaKN_rotU`, `phase_split`).
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Metric
open scoped Matrix.Norms.Frobenius

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P}

/-! ### Step 1: the chart at the recentred point -/

/-- `𝒴(g⁻¹y) = 𝒴(y) + A` for `g = recentreU A`. -/
lemma canonY_recentre (A : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (y : D.shape.G₁) :
    canonY ((recentreU A)⁻¹ * y) = canonY y + A := by
  obtain ⟨-, -, hE, hX, -⟩ := fixerCols_spec (recentreU_mem (𝔰 := D.shape) A)
  obtain ⟨hH, hY⟩ := recentreU_cols (𝔰 := D.shape) A
  rw [canonY_inv_mul_of_cols hE hX, hH, hY, Matrix.mul_one, sub_neg_eq_add]

variable {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ} {s : SliceShear D ρ' b}

/-- The node fixer `f = k₀ t⁻¹ k₀⁻¹` (`k₀ t z = f⁻¹ k₀ z`). -/
def nodeFix (b : SliceBase D γ) (t : D.shape.G₁) : D.shape.G₁ := b.k₀ * t⁻¹ * b.k₀⁻¹

/-- **hS at the recentred chart point**. -/
theorem CellInputP.S_fixer (c : CellInputP s) (p : PieceIdx c) {t : D.shape.G₁}
    (ht : t ∈ besselFixer) (z : D.shape.G₁) (x : Coord (n D)) :
    c.S p (t * z) x = c.S p z x +
      fixerChartShift D (c.Q p.1 p.2)
        (fcC ((recentreU (c.A x))⁻¹ * nodeFix b t * recentreU (c.A x))) -
      chartBilin D (c.Q p.1 p.2) (canonY (b.k₀ * z) + c.A x)
        (fcB (nodeFix b t) + (fcH (nodeFix b t) - 1) * (c.A x)ᴴ) := by
  obtain ⟨hf, heq⟩ := k₀_mul_fixer b ht z
  have hg := recentreU_mem (𝔰 := D.shape) (c.A x)
  have hft : (recentreU (c.A x))⁻¹ * nodeFix b t * recentreU (c.A x) ∈ besselFixer :=
    mul_mem (mul_mem (inv_mem hg) hf) hg
  obtain ⟨-, -, hE, -, hD⟩ := fixerCols_spec hft
  have e : (recentreU (c.A x))⁻¹ * (b.k₀ * (t * z)) =
      ((recentreU (c.A x))⁻¹ * nodeFix b t * recentreU (c.A x))⁻¹ *
        ((recentreU (c.A x))⁻¹ * (b.k₀ * z)) := by
    rw [heq, nodeFix]; group
  show chartS D (c.Q p.1 p.2) ((recentreU (c.A x))⁻¹ * (b.k₀ * (t * z))) = _
  rw [e, chartS_inv_mul_of_cols D _ hE hD, canonY_recentre, (fcB_recentre (c.A x) (f := nodeFix b t) hf).1]

/-! ### Real scaling of the phase -/

lemma kCols_smul (a : ℂ) (M : Matrix (Fin (n D)) (Fin (sliceCols D.shape)) ℂ) :
    kCols D (a • M) = a • kCols D M := rfl

lemma skewCoords_real_smul {m : ℕ} (a : ℝ) (M : Matrix (Fin m) (Fin m) ℂ) :
    skewCoords ((a : ℂ) • M) = a • skewCoords M := by
  funext q
  simp only [skewCoords, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma omegaKN_smul_left (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (a : ℝ) (X r : AhatE D) :
    omegaKN D G (a • X) r = a • omegaKN D G X r := by
  rw [omegaKN, omegaKN, frobMat_smul, omegaMatFull, omegaMatFull, kCols_smul,
    ← skewCoords_real_smul]
  congr 1
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub]
  rw [smul_comm (1 / 2 : ℂ) (a : ℂ)]

lemma omegaKN_smul_right (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (a : ℝ) (X r : AhatE D) :
    omegaKN D G X (a • r) = a • omegaKN D G X r := by
  rw [omegaKN, omegaKN, frobMat_smul, omegaMatFull, omegaMatFull, kCols_smul,
    ← skewCoords_real_smul]
  congr 1
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub]
  rw [smul_comm (1 / 2 : ℂ) (a : ℂ)]

/-- `x•ω_G(X, V) = ω_G(√x X, √x V)` for `x ≥ 0`. -/
lemma smul_omegaKN_eq (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) {x : ℝ} (hx : 0 ≤ x)
    (X V : AhatE D) :
    x • omegaKN D G X V = omegaKN D G (√x • X) (√x • V) := by
  rw [omegaKN_smul_left, omegaKN_smul_right, smul_smul, Real.mul_self_sqrt hx]

/-! ### Step 2: the node at `t z` -/

lemma continuous_omegaKN_right (G : Matrix (Fin D.shape.ϱ) (Fin (n D)) ℂ) (X : AhatE D) :
    Continuous (omegaKN D G X) := by
  unfold omegaKN omegaMatFull kCols
  have hF := continuous_frobMat (D := D)
  refine continuous_skewCoords.comp ?_
  fun_prop

end New.Strip34.Cover
