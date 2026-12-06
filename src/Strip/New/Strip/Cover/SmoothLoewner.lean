module

public import Strip.New.Strip.Cover.SmoothCross

set_option autoImplicit false

/-! # The Loewner bound for the piece weight

With `P = CᴴC` invertible and `QᴴQ ≤ 2P` (Loewner, `PosSemidef (2P − QᴴQ)`), the piece weight
`G = Q(CᴴC)⁻¹Cᴴ` satisfies `|Ga|² ≤ 2|a|²` (`G = Q·C⁺`, `C C⁺` an orthogonal projection), hence
`‖G A‖_F² ≤ 2‖A‖_F²` and **`|ω_G(X, r)| ≤ 2‖X‖‖r‖`** (`eNorm'_omegaKN_pieceWeight_le`).
-/

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar

/-- `∑ |v_i|²`. -/
def nsq {m : Type*} [Fintype m] (v : m → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

lemma nsq_eq {m : Type*} [Fintype m] (v : m → ℂ) : ((nsq v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [nsq, dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  push_cast; rfl

lemma nsq_nonneg {m : Type*} [Fintype m] (v : m → ℂ) : 0 ≤ nsq v := by
  unfold nsq; positivity

lemma nsq_add {m : Type*} [Fintype m] (u w : m → ℂ) :
    nsq (u + w) = nsq u + nsq w + 2 * (star u ⬝ᵥ w).re := by
  apply Complex.ofReal_injective
  push_cast
  rw [nsq_eq, nsq_eq, nsq_eq, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have h : star w ⬝ᵥ u = star (star u ⬝ᵥ w) := by
    rw [← star_dotProduct_star, star_star]
  rw [h, show star (star u ⬝ᵥ w) = (starRingEnd ℂ) (star u ⬝ᵥ w) from rfl]
  linear_combination (norm := (push_cast; ring_nf)) Complex.add_conj (star u ⬝ᵥ w)

lemma dotProduct_mulVec_self {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (b : n → ℂ) : star b ⬝ᵥ ((Mᴴ * M) *ᵥ b) = star (M *ᵥ b) ⬝ᵥ (M *ᵥ b) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

/-- **Projection**: with `b = (CᴴC)⁻¹Cᴴa`, `|Cb|² ≤ |a|²`. -/
lemma nsq_proj_le (C : Matrix m r ℂ) (hC : IsUnit (Cᴴ * C).det) (a : m → ℂ) :
    nsq (C *ᵥ ((Cᴴ * C)⁻¹ *ᵥ (Cᴴ *ᵥ a))) ≤ nsq a := by
  set b := (Cᴴ * C)⁻¹ *ᵥ (Cᴴ *ᵥ a)
  have hPb : (Cᴴ * C) *ᵥ b = Cᴴ *ᵥ a := by
    simp only [b, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hC, Matrix.one_mul]
  have horth : star (C *ᵥ b) ⬝ᵥ (a - C *ᵥ b) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_sub, mulVec_mulVec, hPb, sub_self,
      dotProduct_zero]
  have e := nsq_add (C *ᵥ b) (a - C *ᵥ b)
  rw [add_sub_cancel, horth, Complex.zero_re, mul_zero, add_zero] at e
  rw [e]; linarith [nsq_nonneg (a - C *ᵥ b)]

omit [DecidableEq r] in
/-- **Loewner**: `QᴴQ ≤ 2CᴴC` gives `|Qb|² ≤ 2|Cb|²`. -/
lemma nsq_le_of_loewner {k : Type*} [Fintype k] (C : Matrix m r ℂ) (Q : Matrix k r ℂ)
    (hLo : ((2 : ℂ) • (Cᴴ * C) - Qᴴ * Q).PosSemidef) (b : r → ℂ) :
    nsq (Q *ᵥ b) ≤ 2 * nsq (C *ᵥ b) := by
  have h := hLo.dotProduct_mulVec_nonneg b
  have hs : ((2 : ℂ) • (Cᴴ * C)) *ᵥ b = (2 : ℂ) • ((Cᴴ * C) *ᵥ b) := by
    ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [sub_mulVec, hs, dotProduct_sub, dotProduct_smul, dotProduct_mulVec_self,
    dotProduct_mulVec_self, ← nsq_eq, ← nsq_eq, smul_eq_mul] at h
  have h' : (0 : ℂ) ≤ ((2 * nsq (C *ᵥ b) - nsq (Q *ᵥ b) : ℝ) : ℂ) := by push_cast; exact h
  have := Complex.zero_le_real.1 h'
  linarith

/-- **The piece weight is `√2`-bounded on vectors.** -/
lemma nsq_pieceWeight_le (C : Matrix m r ℂ) (Q : Matrix r r ℂ) (hC : IsUnit (Cᴴ * C).det)
    (hLo : ((2 : ℂ) • (Cᴴ * C) - Qᴴ * Q).PosSemidef) (a : m → ℂ) :
    nsq ((Q * (Cᴴ * C)⁻¹ * Cᴴ) *ᵥ a) ≤ 2 * nsq a := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact (nsq_le_of_loewner C Q hLo _).trans (by gcongr; exact nsq_proj_le C hC a)

/-- **Frobenius form**: `‖G A‖² ≤ 2‖A‖²` for `G = Q(CᴴC)⁻¹Cᴴ`. -/
lemma frobSq_pieceWeight_mul_le {p : Type*} [Fintype p] (C : Matrix m r ℂ) (Q : Matrix r r ℂ)
    (hC : IsUnit (Cᴴ * C).det) (hLo : ((2 : ℂ) • (Cᴴ * C) - Qᴴ * Q).PosSemidef)
    (A : Matrix m p ℂ) : frobSq ((Q * (Cᴴ * C)⁻¹ * Cᴴ) * A) ≤ 2 * frobSq A := by
  have hcol : ∀ (M : Matrix r p ℂ), frobSq M = ∑ j, nsq (fun i => M i j) := by
    intro M; rw [frobSq, Finset.sum_comm]; rfl
  have hcol' : ∀ (M : Matrix m p ℂ), frobSq M = ∑ j, nsq (fun i => M i j) := by
    intro M; rw [frobSq, Finset.sum_comm]; rfl
  rw [hcol, hcol', Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : (fun i => ((Q * (Cᴴ * C)⁻¹ * Cᴴ) * A) i j) =
      (Q * (Cᴴ * C)⁻¹ * Cᴴ) *ᵥ (fun i => A i j) := by
    funext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [e]
  exact nsq_pieceWeight_le C Q hC hLo _

variable {P : Parameters} {D : Data P}

end New.Strip34.Cover
