module

public import Strip.New.Strip.Cover.HAsub
public import Strip.New.Strip.Cover.SmoothFrob
public import Strip.New.Strip.Cover.LiftShiftK

set_option autoImplicit false

/-! # (MB) Frobenius-`Y` capture at the chart base

The chart base `chartBase Q R_w R_S` bounds `Y` in Frobenius norm, so the capture is redone with
a Frobenius `Y`-ball: `shiftedBallF α R σ = {z | |α𝒴(z)|_F ≤ R, ‖α𝒮(z)αᴴ − σ‖ ≤ R²}`.

* `frobSq_le_card_mul_opNorm_sq`: `|M|_F² ≤ #rows · ‖M‖²` (each row has norm `≤ ‖M‖`).
* `unip_mul_mem_shiftedBallF`: Følner capture `u(q')·shiftedBallF δ ⊆ shiftedBallF (s+δ)` for
  `|q'.1|_F ≤ s`, `‖skew q'.2‖ ≤ s²`.
* **`hAsubF_canonZ0`**: `tubeCap ⊆ shiftedBallF Q_{k,i} σ (R_w + √ϱ·R_cap)` at the canonical base.
-/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover
open New.RealPlace New.BesselSystem Shape New.ShearHaar

section Frob
open scoped Matrix.Norms.Frobenius

/-- Frobenius triangle inequality, in `frobSq` form. -/
lemma sqrt_frobSq_add_le {m l : Type*} [Fintype m] [Fintype l] (M N : Matrix m l ℂ) :
    √(frobSq (M + N)) ≤ √(frobSq M) + √(frobSq N) := by
  rw [frobSq_eq_norm_sq, frobSq_eq_norm_sq, frobSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_add_le _ _

end Frob

/-- Each row of `M` has Euclidean norm `≤ ‖M‖`, so `|M|_F² ≤ #rows · ‖M‖²`. -/
lemma frobSq_le_card_mul_opNorm_sq {m l : Type*} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] (M : Matrix m l ℂ) : frobSq M ≤ Fintype.card m * ‖M‖ ^ 2 := by
  have hrow : ∀ i, ∑ j, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    intro i
    have h := l2_opNorm_mulVec Mᴴ (EuclideanSpace.single i (1 : ℂ))
    have hn : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp
    rw [hn, mul_one, l2_opNorm_conjTranspose] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply,
      Matrix.conjTranspose_apply]
  unfold frobSq
  calc ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ ∑ _i : m, ‖M‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = _ := by simp

variable {𝔰 : Shape}

/-- The `σ`-shifted ball with a **Frobenius** `Y`-condition. -/
def shiftedBallF (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) : Set 𝔰.G₁ :=
  {z | √(frobSq ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonY z)) ≤ R ∧
    ‖(α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonS z * (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ - σ‖ ≤
      R ^ 2}

lemma isClosed_shiftedBallF (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ) (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) :
    IsClosed (shiftedBallF α R σ) := by
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  have hY : Continuous fun z : 𝔰.G₁ ↦ A * canonY z := continuous_const.matrix_mul continuous_canonY
  have h1 : Continuous fun z : 𝔰.G₁ ↦ √(frobSq (A * canonY z)) := by
    unfold frobSq
    exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).comp hY).norm.pow 2).sqrt
  have h2 : Continuous fun z : 𝔰.G₁ ↦ ‖A * canonS z * Aᴴ - σ‖ :=
    (((continuous_const.matrix_mul continuous_canonS).matrix_mul continuous_const).sub
      continuous_const).norm
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

/-- The op-norm capture gives the Frobenius one at radius `√ϱ·R`. -/
lemma shiftedBall_subset_shiftedBallF (α : GL (Fin 𝔰.ϱ) ℂ) {R : ℝ} (hR : 0 ≤ R)
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) {z : 𝔰.G₁} (hz : z ∈ shiftedBall α R σ) :
    z ∈ shiftedBallF α (√(𝔰.ϱ : ℝ) * R) σ := by
  obtain ⟨hY, hS⟩ := hz
  rcases Nat.eq_zero_or_pos 𝔰.ϱ with h0 | h0
  · haveI : IsEmpty (Fin 𝔰.ϱ) := by rw [h0]; infer_instance
    have : ∀ {l : Type} [Fintype l] (M : Matrix (Fin 𝔰.ϱ) l ℂ), frobSq M = 0 := by
      intro l _ M; unfold frobSq; rw [Finset.univ_eq_empty, Finset.sum_empty]
    refine ⟨by rw [this]; simp; positivity, ?_⟩
    have hs : ∀ M : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ, M = 0 := fun M ↦ by
      ext i; exact absurd i.2 (by omega)
    rw [hs (_ - σ), norm_zero]; positivity
  refine ⟨?_, ?_⟩
  · have h := frobSq_le_card_mul_opNorm_sq ((α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) * canonY z)
    rw [Fintype.card_fin] at h
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √(𝔰.ϱ : ℝ) * R)]
    refine Real.sqrt_le_sqrt (h.trans ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    gcongr
  · refine hS.trans ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (1 : ℝ) ≤ 𝔰.ϱ := by exact_mod_cast h0
    nlinarith [sq_nonneg R]

/-- `embedH h` preserves the Frobenius shifted ball. -/
lemma embedH_mul_mem_shiftedBallF (α : GL (Fin 𝔰.ϱ) ℂ) (R : ℝ)
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) {z : 𝔰.G₁}
    (hz : z ∈ shiftedBallF α R σ) : embedH h * z ∈ shiftedBallF α R σ := by
  refine ⟨?_, ?_⟩
  · rw [canonY_embedH_mul, ← Matrix.mul_assoc]
    have hu : (h⁻¹).val.val * ((h⁻¹).val.val)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (U_one_mem_unitaryGroup h⁻¹)
    rw [frobSq_mul_unitary _ hu]; exact hz.1
  · rw [canonS_embedH_mul]; exact hz.2

/-- **Følner capture, Frobenius `Y`**: `|q.1|_F ≤ s`, `‖skew q.2‖ ≤ s²`, `z ∈ shiftedBallF α δ σ`
give `u(leviParams α q)·z ∈ shiftedBallF α (s+δ) σ`. -/
theorem unip_mul_mem_shiftedBallF (α : GL (Fin 𝔰.ϱ) ℂ) {s δ : ℝ} (hs : 0 ≤ s)
    (σ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) {q : 𝔰.UnipotentParams} (hq1 : √(frobSq q.1) ≤ s)
    (hq2 : ‖skewOfReal q.2‖ ≤ s ^ 2) {z : 𝔰.G₁} (hz : z ∈ shiftedBallF α δ σ) :
    unipotentOf (leviParams α q) * z ∈ shiftedBallF α (s + δ) σ := by
  set A := (α : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)
  have h1 : A * ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ) = 1 := GL_mul_inv α
  have h2 : ((α⁻¹ : GL (Fin 𝔰.ϱ) ℂ) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ)ᴴ * Aᴴ = 1 := by
    rw [← conjTranspose_mul, h1, conjTranspose_one]
  obtain ⟨hY, hS⟩ := hz
  have hδ : 0 ≤ δ := (Real.sqrt_nonneg _).trans hY
  have hYop : ‖A * canonY z‖ ≤ δ :=
    opNorm_le_of_frobSq _ hδ (by
      have := Real.sqrt_le_sqrt (le_refl (frobSq (A * canonY z)))
      rw [← Real.sq_sqrt (frobSq_nonneg (A * canonY z))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hY 2)
  have hq1op : ‖q.1‖ ≤ s :=
    opNorm_le_of_frobSq _ hs (by
      rw [← Real.sq_sqrt (frobSq_nonneg q.1)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hq1 2)
  have eY : A * canonY (unipotentOf (leviParams α q) * z) = A * canonY z + q.1 := by
    rw [canonY_unip_mul, Matrix.mul_add, leviParams, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have eS : A * canonS (unipotentOf (leviParams α q) * z) * Aᴴ =
      A * canonS z * Aᴴ - skewM ((A * canonY z) * q.1ᴴ) - skewOfReal q.2 := by
    rw [canonS_unip_mul, skewOfReal_leviParams]
    simp only [leviParams, skewM, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  constructor
  · rw [eY]
    exact (sqrt_frobSq_add_le _ _).trans (by linarith)
  · rw [eS]
    have hc : ‖skewM ((A * canonY z) * q.1ᴴ)‖ ≤ δ * s :=
      (norm_skewM_le _).trans ((l2_opNorm_mul _ _).trans (by
        rw [l2_opNorm_conjTranspose]; exact mul_le_mul hYop hq1op (norm_nonneg _) hδ))
    have e : A * canonS z * Aᴴ - skewM ((A * canonY z) * q.1ᴴ) - skewOfReal q.2 - σ =
        (A * canonS z * Aᴴ - σ) - skewM ((A * canonY z) * q.1ᴴ) - skewOfReal q.2 := by abel
    rw [e]
    calc _ ≤ ‖(A * canonS z * Aᴴ - σ) - skewM ((A * canonY z) * q.1ᴴ)‖ + ‖skewOfReal q.2‖ :=
          norm_sub_le _ _
      _ ≤ (‖A * canonS z * Aᴴ - σ‖ + ‖skewM ((A * canonY z) * q.1ᴴ)‖) + ‖skewOfReal q.2‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (δ ^ 2 + δ * s) + s ^ 2 := by gcongr
      _ ≤ (s + δ) ^ 2 := by nlinarith

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- The chart base, Frobenius form: `u(q) = ℓ(α)⁻¹u(q')ℓ(α)` with `|q'.1|_F ≤ R_w`,
`‖skew q'.2‖ ≤ R_w²`. -/
theorem exists_frob_of_chartBase (α : GL (Fin D.shape.ϱ) ℂ) {Rw RS : ℝ}
    (hw : 0 ≤ Rw) (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) {q : D.shape.UnipotentParams}
    (hq : q ∈ chartBase (D := D) ((↑α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)) Rw RS) :
    ∃ q' : D.shape.UnipotentParams, √(frobSq q'.1) ≤ Rw ∧ ‖skewOfReal q'.2‖ ≤ Rw ^ 2 ∧
      unipotentOf q = unipotentOf (leviParams α q') := by
  obtain ⟨hY, hS⟩ := hq
  set A : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ := (↑α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
  set Ai : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ :=
    (↑(α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
  have hAiA : Ai * A = 1 := by simp [A, Ai]
  set M := A * skewOfReal q.2 * Aᴴ
  have hMsk : Mᴴ = -M := by
    simp [M, conjTranspose_mul, conjTranspose_skewOfReal, Matrix.mul_assoc]
  have hS' : ∀ p, |skewCoords (-M) p| ≤ RS := by
    intro p; have := hS p; simpa [M, Matrix.mul_neg, Matrix.neg_mul] using this
  have hnsk : (-M)ᴴ = -(-M) := by rw [conjTranspose_neg, hMsk]
  have hent : ∀ i j, ‖M i j‖ ≤ 2 * RS := fun i j ↦ by
    simpa using norm_entry_le_of_skewCoords hnsk hS' i j
  refine ⟨(A * q.1, New.skewCoords M), ?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq hw]; exact Real.sqrt_le_sqrt hY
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
  · rw [← leviConj_eq]
    symm
    show (leviElement α)⁻¹ * unipotentOf _ * leviElement α = unipotentOf q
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

/-- **hAsub, Frobenius `Y`, generic frame `k`.** -/
theorem hAsubF_chart (k : D.shape.G₁) (α : GL (Fin D.shape.ϱ) ℂ) {Rw RS R : ℝ} (hw : 0 ≤ Rw)
    (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) (σ : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    {Ω : Set D.shape.G₁} (hΩ : ∀ z ∈ Ω, k * z ∈ shiftedBallF α R σ) :
    closure (Set.image2 (· * ·) ((fun x ↦ (k⁻¹ * D.shape.fixerShift x)⁻¹) ''
        twistBase k (chartBase (D := D) (↑α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
          Rw RS)) Ω) ⊆
      (fun y ↦ k * y) ⁻¹' shiftedBallF α (Rw + R) σ := by
  refine closure_minimal ?_ ((isClosed_shiftedBallF α _ σ).preimage
    (continuous_const.mul continuous_id))
  rintro _ ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩
  obtain ⟨q, hq, h, he⟩ := conj_inv_t_of_twistBase k hx
  obtain ⟨q', hq1, hq2, hqe⟩ := exists_frob_of_chartBase α hw hRS hq
  have e : k * ((k⁻¹ * D.shape.fixerShift x)⁻¹ * z) =
      unipotentOf (leviParams α q') * (embedH h * (k * z)) := by
    rw [← hqe, ← mul_assoc, ← mul_assoc, ← he]; group
  show k * ((k⁻¹ * D.shape.fixerShift x)⁻¹ * z) ∈ shiftedBallF α (Rw + R) σ
  rw [e]
  exact unip_mul_mem_shiftedBallF α hw σ hq1 hq2
    (embedH_mul_mem_shiftedBallF α R σ h (hΩ z hz))

/-- **hAsub at the `Z₀` canonical base, Frobenius `Y`**:
`tubeCap ⊆ shiftedBallF Q_{k,i} σ (R_w + √ϱ·R_cap)`, `σ = skewOf(ofInt i.2)`. -/
theorem hAsubF_canonZ0 (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {ρ' : ℝ} {hρ : 1 ≤ ρ'}
    {hρρ : ρ' ≤ ρ D} (c : CellInputP (sliceShearK (B.canonZ0 hB) hρ hρρ))
    (hCE : ∀ x, c.CE x = CEk (B.canonZ0 hB) x) (i : CellClassIdxP c) {Rw RS : ℝ} (hw : 0 ≤ Rw)
    (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) (hcap : 0 ≤ Rcap D) {Ω : Set D.shape.G₁}
    (hΩ : Ω ⊆ cellRegionSP c i) :
    closure (Set.image2 (· * ·) ((fun x ↦ ((kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x)⁻¹) ''
        twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D)
          (↑(c.Qgl i.1) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) Rw RS)) Ω) ⊆
      shiftedBallF (c.Qgl i.1) (Rw + √(D.shape.ϱ : ℝ) * Rcap D)
        (skewOf (ofInt (i.2 : CellIdx D → ℤ))) := by
  have h := hAsubF_chart (kTw (B.canonZ0 hB)) (c.Qgl i.1) hw hRS
    (skewOf (ofInt (i.2 : CellIdx D → ℤ))) (R := √(D.shape.ϱ : ℝ) * Rcap D) (Ω := Ω)
    (fun (z : D.shape.G₁) (hz : z ∈ Ω) ↦ by
      have hc := cellRegionSP_capture c hCE i (hΩ hz)
      have hk : kTw (B.canonZ0 hB) = (B.canonZ0 hB).k₀ := by rw [kTw_canonZ0]; rfl
      rw [hk]
      have h2 := hc.2
      rw [Set.mem_ofPred_eq, leviElement_one, inv_one, one_mul] at h2
      exact shiftedBall_subset_shiftedBallF _ hcap _ h2)
  intro y hy
  simpa [kTw_canonZ0] using h hy

end New.Strip34.Cover
