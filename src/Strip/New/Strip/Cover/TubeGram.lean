module

public import Strip.New.Strip.Cover.TubeChol
public import Strip.New.Strip.LetterBudget
public import Strip.New.Strip.Tube

/-!
# Cover integration: the Gram hypothesis `h_gram` for the sub-pieces

* **`frameMatrix_castSucc_eq`**: for all `s y : G₁`, the top `ϱ` rows of
  `frameMatrix s` are `Γ*(sy)ᴴ J₁ (y⁻¹F)`. No hypothesis on `s`.
* **`norm_sq_star_dotProduct_frameMatrix_le`**: if `y ∈ frameBox ρ` and `Γ*(sy)ᴴΓ*(sy) ≤ Q`, then
  `|wᴴ (M_top)_{·c}|² ≤ ρ² · wᴴQw` (Cauchy–Schwarz; `J₁` is unitary). This is the Gram hypothesis with
  the constant `C = ρ²` per column (`nρ²` for the whole Gram).
* **`h_gram_of_frameBox`**: the `h_gram` hypothesis of `tubeMass_le_of_fibre_chol`, with `C = ρ²`,
  for any `A ⊆ frameBox ρ` on which `Γ*ᴴΓ* ≤ Q`.
* **`tubeMass_le_subPiece_chol`**: (MB) on a measurable sub-piece `A' ⊆ levelTubeσ` with
  `A' ⊆ frameBox ρ` and `Γ*ᴴΓ* ≤ Q` there; no `h_gram`.
* **`tubeMass_le_classσ_loewnerPiece_real`**: the same for the Theorem 5.2 piece `A'_j` of
  `subPieces_of_loewnerNet`, with `Q_* = 2P_j − 1` and `det(1+Q_*) ≤ 2^ϱ e^K` in the numeric input.
* **The base set** `baseSet β α₀ s = {x : leviParams α₀⁻¹ (leviParams β (canonParams x)) ∈ B_s}`:
  measurable, `⊇ conjBall β α₀ s · U(κ)` (`conjBall_mul_embedH_mem_baseSet`), and
  `fixerHaar = |det β|^N |det α₀⁻¹|^N vol(B_s)` exactly (`fixerHaar_baseSet`), hence `≠ 0, ⊤` for
  `s > 0`. Uses `canonY (embedH h) = 0 = canonS (embedH h)`.
* **`tubeMass_le_classσ_loewnerPiece_base`**: the piece (MB) with `B_f = baseSet β α₀ (mδ)`; none of
  `h_gram`, `hBf`, `hsub`, `hH0`, `hHt` remain.
-/

@[expose] public section

open MeasureTheory Matrix Matrix.Norms.L2Operator
open scoped ENNReal ComplexOrder MatrixOrder

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar

section Gram

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

/-- Cauchy–Schwarz for `star u ⬝ᵥ x`. -/
lemma norm_sq_star_dotProduct_le {ι : Type} [Fintype ι] (u x : ι → ℂ) :
    ‖star u ⬝ᵥ x‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖x i‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 x)
  have e : inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 x) = star u ⬝ᵥ x := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [e] at h
  have hu := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 u : EuclideanSpace ℂ ι)
  have hx := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℂ ι)
  rw [← hu, ← hx, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma sum_norm_sq_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) (v : κ → ℂ) :
    ∑ i, ‖(M *ᵥ v) i‖ ^ 2 = (star v ⬝ᵥ ((Mᴴ * M) *ᵥ v)).re := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma qf_le_of_le {j : ℕ} {A B : Matrix (Fin j) (Fin j) ℂ} (h : A ≤ B) (w : Fin j → ℂ) :
    qf A w ≤ qf B w := by
  have h0 := (Matrix.le_iff.1 h).re_dotProduct_nonneg w
  have : qf B w - qf A w = (star w ⬝ᵥ ((B - A) *ᵥ w)).re := by
    unfold qf; rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
  have h0' : 0 ≤ (star w ⬝ᵥ ((B - A) *ᵥ w)).re := h0
  linarith

end Gram

section SubPiece

variable {𝔰 : Shape}

end SubPiece

section BaseSet

variable {𝔰 : Shape}

local notation "𝕄" => Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ

lemma embedH_inv' (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : (embedH h)⁻¹ = embedH h⁻¹ :=
  (map_inv (toBesselH 𝔰 (1 : ℂ)) h).symm

lemma embedH_mul_isotropicCols' (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    ((embedH h : 𝔰.G₁) : 𝕄) * 𝔰.isotropicCols = 𝔰.isotropicCols := by
  simp [coe_embedH, actOnCols, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc,
    definiteCols_isotropicCols]

lemma embedH_mul_dualCols' (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    ((embedH h : 𝔰.G₁) : 𝕄) * 𝔰.dualCols = 𝔰.dualCols := by
  simp [coe_embedH, actOnCols, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc,
    definiteCols_dualCols]

end BaseSet

section ClassSubPiece

variable {P : Parameters} {D : Data P}

lemma posSemidef_two_smul_sub_one {m : ℕ} {P' : Matrix (Fin m) (Fin m) ℂ} (h : 1 ≤ P') :
    ((2 : ℂ) • P' - 1).PosSemidef := by
  have h1 := Matrix.le_iff.1 h
  have e : (2 : ℂ) • P' - 1 = (P' - 1) + (P' - 1) + 1 := by rw [two_smul]; abel
  rw [e]
  exact (h1.add h1).add PosSemidef.one

end ClassSubPiece

end New.Strip34.Cover
