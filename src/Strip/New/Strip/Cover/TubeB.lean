module

public import Strip.New.Strip.Cover.TubeClosed
public import Strip.New.Strip.Cover.SliceCor

set_option autoImplicit false

/-! # (MB) Theorem B: the fixer-invariant Gram matrix `G̃ = Φ_Eᴴ Φ_E`

* **B1** (`norm_sq_star_dotProduct_frameMatrix_le_phiE`): for `s ∈ besselU`, `y, s·y ∈ frameBox ρ`
  and `G̃(s·y)⁻¹ ≤ Q`, the top part `m_c` of column `c` of `frameMatrix s` has
  `|wᴴ m_c|² ≤ 4ρ²·wᴴQw`. (Column `c` of `Φ(y) = Φ(sy)·M` is `Φ_E(sy) m_c + M_{n,c} ζ(sy)`,
  then Cauchy–Schwarz in the `G̃`-inner product.)
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {𝔰 : Shape}

lemma phiE_apply (z : 𝔰.G₁) (i : 𝔰.BesselIndex) (a : Fin 𝔰.ϱ) :
    phiE z i a = frameVector z a.castSucc i := by
  simp [phiE, frameVector, Matrix.mul_apply, inclMatrix, Matrix.one_apply, besselFrame_castSucc]

lemma phiGramInv_isHermitian (z : 𝔰.G₁) : (phiGramInv z)ᴴ = phiGramInv z :=
  phiGramInv_conjTranspose z

lemma mul_phiGramInv (z : 𝔰.G₁) : ((phiE z)ᴴ * phiE z) * phiGramInv z = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isUnit_phiE_gram z))

/-- **B1 (column bound)**, fixer-invariant form. -/
theorem norm_sq_star_dotProduct_frameMatrix_le_phiE {ρ : ℝ} {s y : 𝔰.G₁} (hs : s ∈ besselU)
    (hy : y ∈ frameBox ρ) (hsy : s * y ∈ frameBox ρ) {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ}
    (hQ : phiGramInv (s * y) ≤ Q) (c : Fin (𝔰.ϱ + 1)) (w : Fin 𝔰.ϱ → ℂ) :
    ‖star w ⬝ᵥ (fun a ↦ frameMatrix s a.castSucc c)‖ ^ 2 ≤ 4 * ρ ^ 2 * qf Q w := by
  set G := phiE (s * y)
  set Gi := phiGramInv (s * y)
  set m : Fin 𝔰.ϱ → ℂ := fun a ↦ frameMatrix s a.castSucc c
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hy 0)
  -- column `c` of the frame relation
  have hlast : ‖frameMatrix s (Fin.last 𝔰.ϱ) c‖ ≤ 1 := by
    rcases (Fin.le_last c).lt_or_eq with h | h
    · rw [frameMatrix_lower hs h]; simp
    · rw [h, frameMatrix_diag hs]; simp
  have hcol : WithLp.toLp 2 (G *ᵥ m) = frameVector y c -
      frameMatrix s (Fin.last 𝔰.ϱ) c • frameVector (s * y) (Fin.last 𝔰.ϱ) := by
    rw [frameVector_eq_sum (y := y) c hs, Fin.sum_univ_castSucc, add_sub_cancel_right]
    ext i
    simp [G, m, mulVec, dotProduct, phiE_apply, mul_comm]
  have hGm : ∑ i, ‖(G *ᵥ m) i‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
    have hn := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (G *ᵥ m) : EuclideanSpace ℂ _)
    rw [← hn]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hcol]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have h1 := hy c
    have h2 := hsy (Fin.last 𝔰.ϱ)
    have : ‖frameMatrix s (Fin.last 𝔰.ϱ) c‖ * ‖frameVector (s * y) (Fin.last 𝔰.ϱ)‖ ≤ 1 * ρ :=
      mul_le_mul hlast h2 (norm_nonneg _) zero_le_one
    linarith
  -- Cauchy–Schwarz in the `G̃` inner product
  have hdot : star w ⬝ᵥ m = star (G *ᵥ (Gi *ᵥ w)) ⬝ᵥ (G *ᵥ m) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, phiGramInv_isHermitian, phiGramInv_mul, one_mulVec]
  have hGw : ∑ i, ‖(G *ᵥ (Gi *ᵥ w)) i‖ ^ 2 = qf Gi w := by
    rw [sum_norm_sq_mulVec, qf, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      phiGramInv_isHermitian]
    congr 3
    rw [phiGramInv_mul, Matrix.one_mul]
  rw [hdot]
  refine (norm_sq_star_dotProduct_le _ _).trans ?_
  rw [hGw]
  have hq0 : 0 ≤ qf Gi w := hGw ▸ by positivity
  calc qf Gi w * ∑ i, ‖(G *ᵥ m) i‖ ^ 2 ≤ qf Q w * (2 * ρ) ^ 2 :=
        mul_le_mul (qf_le_of_le hQ w) hGm (by positivity) (hq0.trans (qf_le_of_le hQ w))
    _ = 4 * ρ ^ 2 * qf Q w := by ring

end New.Strip34.Cover
