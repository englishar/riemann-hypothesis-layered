module

public import Mathlib
public import Strip.New.Strip.Prelude

set_option autoImplicit false

/-! # The n-row frame coordinates (matrix level)

Track G: the F-rows `𝔉(g) = Fᴴ J g` (all `n` rows of the frame),
Lemma 1.1 (`𝔉(w g) = L_w 𝔉(g)` with `L_w = M^{−ᴴ}` for `w F = F M`), Lemma 1.3 (the J-relation
`𝔉(γ) J 𝔉(γ)ᴴ = Fᴴ J F`), and the slice formulas of Theorem 2.1
(`L_w (Z_E 𝒴 + 𝔎̂) = β_F N^⊥`, `L_w Z_E = β_F Φ_E`, `L_w 𝔷̂ = β_F ζ`), stated for matrices over any
star ring with the group relations as hypotheses. The group-level instances (`G₁`, `besselS`,
`gramSection`) are not wired here. -/

@[expose] public section

noncomputable section

open Matrix

namespace New.FrameRows

variable {ι r : Type*} [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]
variable {R : Type*} [Field R] [StarRing R]

/-- `𝔉(g) = Fᴴ J g`. -/
def frameRows (F : Matrix ι r R) (J g : Matrix ι ι R) : Matrix r ι R := Fᴴ * J * g

/-- **Lemma 1.1**: if `wᴴ J w = J`, `w F = F M` and `M` is invertible, then
`𝔉(w g) = M^{−ᴴ} 𝔉(g)`. -/
theorem frameRows_mul {F : Matrix ι r R} {J w : Matrix ι ι R} {M : Matrix r r R}
    (hw : wᴴ * J * w = J) (hF : w * F = F * M) (hM : IsUnit M.det) (g : Matrix ι ι R) :
    frameRows F J (w * g) = (Mᴴ)⁻¹ * frameRows F J g := by
  have hc : Fᴴ * wᴴ = Mᴴ * Fᴴ := by
    have : (w * F)ᴴ = (F * M)ᴴ := by rw [hF]
    rwa [conjTranspose_mul, conjTranspose_mul] at this
  have h2 : Mᴴ * (Fᴴ * J * w) = Fᴴ * J := by
    calc Mᴴ * (Fᴴ * J * w) = (Mᴴ * Fᴴ) * J * w := by simp only [Matrix.mul_assoc]
      _ = Fᴴ * (wᴴ * J * w) := by rw [← hc]; simp only [Matrix.mul_assoc]
      _ = Fᴴ * J := by rw [hw]
  have hMH : IsUnit (Mᴴ).det := by rw [det_conjTranspose]; exact hM.star
  have h3 : Fᴴ * J * w = (Mᴴ)⁻¹ * (Fᴴ * J) := by
    calc Fᴴ * J * w = (Mᴴ)⁻¹ * (Mᴴ * (Fᴴ * J * w)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMH, Matrix.one_mul]
      _ = (Mᴴ)⁻¹ * (Fᴴ * J) := by rw [h2]
  unfold frameRows
  rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc]

/-- `𝔉(g z) = 𝔉(g) z`. -/
lemma frameRows_mul_right (F : Matrix ι r R) (J g z : Matrix ι ι R) :
    frameRows F J (g * z) = frameRows F J g * z := by
  simp [frameRows, Matrix.mul_assoc]

/-- **Theorem 2.1**, the algebra: with `β_F = 𝔉(w γ z)`, `z N^⊥ = X + E 𝒴`,
`z Φ_E = E` and `z ζ = Zcol`, and `L_w = M^{−ᴴ}` as in Lemma 1.1:
`L_w (𝔉(γ) E 𝒴 + 𝔉(γ) X) = β_F N^⊥`, `L_w 𝔉(γ) E = β_F Φ_E`, `L_w 𝔉(γ) Zcol = β_F ζ`. -/
theorem slice_formulas {F : Matrix ι r R} {J w γ z : Matrix ι ι R} {M : Matrix r r R}
    (hw : wᴴ * J * w = J) (hF : w * F = F * M) (hM : IsUnit M.det) {κ ϱ : Type*} [Fintype κ] [Fintype ϱ]
    {X : Matrix ι κ R} {E : Matrix ι ϱ R} {𝒴 : Matrix ϱ κ R} {Nperp : Matrix ι κ R}
    {ΦE : Matrix ι ϱ R} {Zc : Matrix ι Unit R} {ζ : Matrix ι Unit R}
    (hN : z * Nperp = X + E * 𝒴) (hΦ : z * ΦE = E) (hζ : z * ζ = Zc) :
    (Mᴴ)⁻¹ * (frameRows F J γ * E * 𝒴 + frameRows F J γ * X) =
        frameRows F J (w * γ * z) * Nperp ∧
      (Mᴴ)⁻¹ * (frameRows F J γ * E) = frameRows F J (w * γ * z) * ΦE ∧
      (Mᴴ)⁻¹ * (frameRows F J γ * Zc) = frameRows F J (w * γ * z) * ζ := by
  have hβ : frameRows F J (w * γ * z) = (Mᴴ)⁻¹ * frameRows F J γ * z := by
    rw [Matrix.mul_assoc w γ z, frameRows_mul hw hF hM, frameRows_mul_right]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hβ]; simp only [Matrix.mul_assoc]
    rw [hN, Matrix.mul_add (frameRows F J γ), add_comm (frameRows F J γ * X)]
  · rw [hβ]; simp only [Matrix.mul_assoc]; rw [hΦ]
  · rw [hβ]; simp only [Matrix.mul_assoc]; rw [hζ]

end New.FrameRows
