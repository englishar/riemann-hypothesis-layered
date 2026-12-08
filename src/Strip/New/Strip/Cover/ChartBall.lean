module

public import Strip.New.Strip.BallVolume
public import Strip.New.Strip.Cover.LiftSplitChart
public import Strip.New.Strip.Cover.TubeSigma

set_option autoImplicit false

/-! # (MB) hAsub, step 1: the chart base lies in the class gauge ball

For `q ∈ chartBase α Rw RS` with `2ϱR_S ≤ R_w²`: `u(q) ∈ ownLeviBall α R_w`
(`unipotentOf_mem_ownLeviBall_of_chartBase`). The `S`-box gives `‖α S αᴴ‖ ≤ 2ϱR_S` via
`norm_entry_le_of_skewCoords`; the `Y` condition is `‖αY‖_F ≤ R_w`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

/-- The `L²` operator norm is at most `√(frobSq)`. -/
lemma opNorm_le_of_frobSq {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (M : Matrix m l ℂ) {R : ℝ} (hR : 0 ≤ R) (h : frobSq M ≤ R ^ 2) : ‖M‖ ≤ R := by
  refine (New.BallVolume.opNorm_le_sqrt_sum M).trans ?_
  rw [← Real.sqrt_sq hR]; exact Real.sqrt_le_sqrt h

/-- **The chart base is inside the class gauge ball**: `u(q) ∈ ℓ(α)⁻¹u(B_{R_w})ℓ(α)`. -/
theorem unipotentOf_mem_ownLeviBall_of_chartBase (α : GL (Fin D.shape.ϱ) ℂ) {Rw RS : ℝ}
    (hw : 0 ≤ Rw) (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) {q : D.shape.UnipotentParams}
    (hq : q ∈ chartBase (D := D) ((↑α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)) Rw RS) :
    unipotentOf q ∈ ownLeviBall α Rw := by
  obtain ⟨hY, hS⟩ := hq
  set A : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ := (↑α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
  set Ai : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ := (↑(α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
  have hAiA : Ai * A = 1 := by simp [A, Ai]
  set M := A * skewOfReal q.2 * Aᴴ
  have hMsk : Mᴴ = -M := by
    simp [M, conjTranspose_mul, conjTranspose_skewOfReal, Matrix.mul_assoc]
  have hS' : ∀ p, |skewCoords (-M) p| ≤ RS := by
    intro p; have := hS p; simpa [M, Matrix.mul_neg, Matrix.neg_mul] using this
  have hnsk : (-M)ᴴ = -(-M) := by rw [conjTranspose_neg, hMsk]
  have hent : ∀ i j, ‖M i j‖ ≤ 2 * RS := fun i j ↦ by
    simpa using norm_entry_le_of_skewCoords hnsk hS' i j
  refine ⟨(A * q.1, New.skewCoords M), ⟨?_, ?_⟩, ?_⟩
  · exact opNorm_le_of_frobSq _ hw hY
  · rw [New.skewOfReal_skewCoords hMsk]
    refine opNorm_le_of_frobSq _ (sq_nonneg _) ?_
    unfold frobSq
    calc ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ∑ _i : Fin D.shape.ϱ, ∑ _j : Fin D.shape.ϱ, (2 * RS) ^ 2 := by
          gcongr with i _ j _; exact hent i j
      _ = (D.shape.ϱ : ℝ) ^ 2 * (2 * RS) ^ 2 := by simp; ring
      _ ≤ (Rw ^ 2) ^ 2 := by
          rcases Nat.eq_zero_or_pos D.shape.ϱ with h0 | h0
          · rw [h0]; simp; positivity
          · have hRS0 : 0 ≤ RS := (abs_nonneg _).trans (hS' (⟨0, h0⟩, ⟨0, h0⟩))
            have := pow_le_pow_left₀ (by positivity) hRS 2
            nlinarith
  · show (leviElement α)⁻¹ * unipotentOf _ * leviElement α = unipotentOf q
    rw [leviConj_eq]
    congr 1
    refine Prod.ext ?_ ?_
    · show Ai * (A * q.1) = q.1
      rw [← Matrix.mul_assoc, hAiA, Matrix.one_mul]
    · show New.skewCoords (Ai * skewOfReal (New.skewCoords M) * Aiᴴ) = q.2
      rw [New.skewOfReal_skewCoords hMsk]
      have : Ai * M * Aiᴴ = skewOfReal q.2 := by
        have h2 : Aᴴ * Aiᴴ = 1 := by rw [← conjTranspose_mul, hAiA, conjTranspose_one]
        simp only [M, ← Matrix.mul_assoc, hAiA, Matrix.one_mul]
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      rw [this, New.skewCoords_skewOfReal]

end New.Strip34.Cover

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

variable {P : Parameters} {D : Data P}

/-- **Frame transport of the base**: if `t x = k⁻¹·fixerShift x` and `x ∈ twistBase k S`
(`k·(v·h_x) = u(q)·h`), then `k·(t x)⁻¹·k⁻¹ = u(q)·h`. -/
theorem conj_inv_t_of_twistBase {𝔰 : Shape} (k : 𝔰.G₁) {S : Set 𝔰.UnipotentParams}
    {x : 𝔰.FixerFactors} (hx : x ∈ twistBase k S) :
    ∃ q ∈ S, ∃ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
      k * (k⁻¹ * 𝔰.fixerShift x)⁻¹ * k⁻¹ = unipotentOf q * embedH h := by
  obtain ⟨q, hq, h, he⟩ := hx
  refine ⟨q, hq, h, ?_⟩
  rw [Shape.fixerShift, _root_.mul_inv_rev, inv_inv, inv_inv]
  simp only [mul_assoc, mul_inv_cancel, mul_one] at he ⊢
  exact he

end New.Strip34.Cover
