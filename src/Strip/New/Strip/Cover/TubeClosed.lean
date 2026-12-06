module

public import Strip.New.Strip.Cover.TubeH
public import Strip.New.Strip.Cover.SliceAdapt

set_option autoImplicit false

/-! # (MB) hAsub (c): `levelTubeσ` is closed; the closure step

`canonY`, `canonS` are continuous (the Gram matrix `Φ_Eᴴ Φ_E` is invertible everywhere), so the
shifted ball and the level tube are closed, and the capture passes to the closure.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

lemma continuous_phiE : Continuous fun z : 𝔰.G₁ => phiE z :=
  continuous_inv_val.matrix_mul continuous_const

lemma continuous_phiGramInv : Continuous fun z : 𝔰.G₁ => phiGramInv z := by
  have hP : Continuous fun z : 𝔰.G₁ => (phiE z)ᴴ * phiE z :=
    continuous_phiE.matrix_conjTranspose.matrix_mul continuous_phiE
  unfold phiGramInv
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  refine (hP.matrix_det.inv₀ fun z ↦ ?_).smul hP.matrix_adjugate
  exact ((isUnit_iff_isUnit_det _).1 (isUnit_phiE_gram z)).ne_zero

lemma continuous_canonY : Continuous (canonY (𝔰 := 𝔰)) := by
  have : (canonY (𝔰 := 𝔰)) = fun z ↦ -(phiGramInv z * (phiE z)ᴴ * nX z) := rfl
  rw [this]
  exact ((continuous_phiGramInv.matrix_mul continuous_phiE.matrix_conjTranspose).matrix_mul
    (continuous_inv_val.matrix_mul continuous_const)).neg

lemma continuous_canonS : Continuous (canonS (𝔰 := 𝔰)) := by
  have hA : Continuous fun z : 𝔰.G₁ => phiGramInv z * (phiE z)ᴴ * gammaStar z :=
    (continuous_phiGramInv.matrix_mul continuous_phiE.matrix_conjTranspose).matrix_mul
      (continuous_inv_val.matrix_mul continuous_const)
  have : (canonS (𝔰 := 𝔰)) = fun z ↦ (2⁻¹ : ℂ) • (phiGramInv z * (phiE z)ᴴ * gammaStar z -
      (phiGramInv z * (phiE z)ᴴ * gammaStar z)ᴴ) := rfl
  rw [this]
  exact (hA.sub hA.matrix_conjTranspose).const_smul (2⁻¹ : ℂ)

lemma isClosed_shiftedBall (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    IsClosed (shiftedBall α R σ) := by
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  have h1 : Continuous fun z : 𝔰.G₁ ↦ ‖A * canonY z‖ :=
    (continuous_const.matrix_mul continuous_canonY).norm
  have h2 : Continuous fun z : 𝔰.G₁ ↦ ‖A * canonS z * Aᴴ - σ‖ :=
    (((continuous_const.matrix_mul continuous_canonS).matrix_mul continuous_const).sub
      continuous_const).norm
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

/-- **`levelTubeσ` is closed** (for closed `K`). -/
theorem isClosed_levelTubeσ {K : Set 𝔰.G₁} (hK : IsClosed K) (β α : GL (Fin 𝔰.ϱ) ℂ)
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (R : ℝ) : IsClosed (levelTubeσ K β α σ R) :=
  hK.inter ((isClosed_shiftedBall α R σ).preimage (continuous_const.mul continuous_id))

end New.Strip34.Cover
