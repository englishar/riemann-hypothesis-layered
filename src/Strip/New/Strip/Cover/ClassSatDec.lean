module

public import Strip.New.Strip.Cover.ClassSatA3
public import Strip.New.Strip.Cover.ChartBall
public import Strip.New.Strip.Cover.HAsub

set_option autoImplicit false

/-! # Theorem A.3: the decomposition `hdec` at the `Z₀` canonical base, and `hΩdet`

* `inLeviBall_of_chartBase`: `q ∈ chartBase α R_w R_S` (with `2ϱR_S ≤ R_w²`) gives
  `n(q) ∈ InLeviBall α⁻¹ R_w`.
* `dec_twistBase_one`: for `x ∈ twistBase 1 (chartBase α …)`, `f ∈ Fix` and `z, f z ∈ shiftedBall α R σ`,
  `(t x)⁻¹ z = u_b · u_c · embedH h · (f z)` with `u_b` in the Levi ball of radius `R_w` and `u_c`
  in that of radius `2R` (Lemma A1 + `embedH`-conjugation).
* `hΩdet_canonZ0`: the `hΩdet` field of `split_of_tubeCap86` at `B.canonZ0 hB`, base
  `twistBase (kTw _) (chartBase Q_p R_w R_S)`, for `Ω ⊆ shiftedBall ∩ classSat(R_cap+1)`;
  `hΩdet_canonZ0_cell`: the same for `Ω ⊆ cellRegionSP c i ∩ classSat(R_cap+1)`.
-/

@[expose] public section

noncomputable section

open Matrix Matrix.Norms.L2Operator

namespace New.Strip34.Cover

open New.RealPlace New.BesselSystem Shape New.ShearHaar


variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

local notation "Mϱ" => Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ

/-- **The chart base is in the Levi ball of `α⁻¹`**: `n(q) ∈ InLeviBall α⁻¹ R_w`. -/
theorem inLeviBall_of_chartBase (α : GL (Fin D.shape.ϱ) ℂ) {Rw RS : ℝ} (hw : 0 ≤ Rw)
    (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) {q : D.shape.UnipotentParams}
    (hq : q ∈ chartBase (D := D) ((↑α : Mϱ)) Rw RS) :
    InLeviBall (((α⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ) Rw (unipotentOf q) := by
  obtain ⟨q₁, ⟨hY, hS⟩, e⟩ := unipotentOf_mem_ownLeviBall_of_chartBase α hw hRS hq
  simp only [leviConj_eq] at e
  set q₂ := leviParams α q₁
  refine ⟨-q₂, -q₁.1, -skewOfReal q₁.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e]; exact eq_inv_of_mul_eq_one_left (unipotentOf_mul_neg q₂)
  · simp [q₂, leviParams, Matrix.mul_neg]
  · rw [Prod.snd_neg, map_neg, skewOfReal_leviParams]; simp [Matrix.mul_neg, Matrix.neg_mul]
  · rwa [norm_neg]
  · rwa [norm_neg]

/-- **Decomposition at `k = 1`** (Lemma A1 + `embedH`-conjugation). -/
theorem dec_twistBase_one (α : GL (Fin D.shape.ϱ) ℂ) {Rw RS R : ℝ} (hw : 0 ≤ Rw)
    (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) (σ : Mϱ) {x : D.shape.FixerFactors}
    (hx : x ∈ twistBase (1 : D.shape.G₁) (chartBase (D := D) ((↑α : Mϱ)) Rw RS))
    {z f : D.shape.G₁} (hf : f ∈ besselFixer) (hz : z ∈ shiftedBall α R σ)
    (hfz : f * z ∈ shiftedBall α R σ) :
    ∃ (ub uc : D.shape.G₁) (h : U (1 : Matrix D.shape.κ D.shape.κ ℂ)),
      ((1 : D.shape.G₁)⁻¹ * D.shape.fixerShift x)⁻¹ * z = ub * uc * embedH h * (f * z) ∧
      InLeviBall (((α⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ) Rw ub ∧
      InLeviBall (((α⁻¹ : GL (Fin D.shape.ϱ) ℂ)) : Mϱ) (2 * R) uc := by
  obtain ⟨q₀, hq₀, h₀, he⟩ := conj_inv_t_of_twistBase (1 : D.shape.G₁) hx
  simp only [inv_one, one_mul, mul_one] at he ⊢
  obtain ⟨h, q, hfq⟩ := exists_embedH_mul_unipotentOf_inv (inv_mem hf)
  set q' : D.shape.UnipotentParams := (q.1 * (h.val.val)ᴴ, q.2)
  have ei : embedH h⁻¹ = (embedH h)⁻¹ := map_inv (toBesselH D.shape (1 : ℂ)) h
  have hf' : f = embedH h⁻¹ * unipotentOf q' := by
    calc f = (embedH h * (unipotentOf q)⁻¹)⁻¹ := by rw [← hfq, inv_inv]
      _ = (embedH h)⁻¹ * (embedH h * unipotentOf q) * (embedH h)⁻¹ := by group
      _ = embedH h⁻¹ * unipotentOf q' := by
          simp only [embedH_mul_unipotentOf, ei, mul_assoc, mul_inv_cancel, mul_one]; rfl
  have hA1 := inLeviBall_of_shiftedBall α σ q' h⁻¹ hz (by rw [← mul_assoc, ← hf']; exact hfz)
  have hz' : z = (unipotentOf q')⁻¹ * embedH h * (f * z) := by
    rw [hf', ei]; group
  refine ⟨unipotentOf q₀, embedH h₀ * (unipotentOf q')⁻¹ * (embedH h₀)⁻¹, h₀ * h, ?_,
    inLeviBall_of_chartBase α hw hRS hq₀, InLeviBall.conj_embedH hA1 h₀⟩
  have em : embedH (h₀ * h) = embedH h₀ * embedH h := map_mul (toBesselH D.shape (1 : ℂ)) h₀ h
  generalize f * z = g at hz' ⊢
  subst hz'
  rw [he, em]; group

/-- **`hΩdet` at the `Z₀` canonical base** on the class-chart base, for `Ω` inside the closed
shifted ball and `classSat` of radius `R_cap + 1` (both in the `Q_p` frame). -/
theorem hΩdet_canonZ0 (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {ρ' : ℝ}
    {b : SliceBase D (gramSection (gsMat B.Z))} {s : SliceShear D ρ' b} (c : CellInputP s)
    (hCE : ∀ x, c.CE x = CEk b x) (p : PieceIdx c) {Rw RS : ℝ} (hw0 : 0 ≤ Rw)
    (hRw : (Rw + 2 * Rcap D + 2) ^ 2 ≤ ρ D ^ 10)
    (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) (σ : Mϱ) {Ω : Set D.shape.G₁}
    (hΩ : ∀ z ∈ Ω, z ∈ shiftedBall (c.Qgl p) (Rcap D + 1) σ ∧
      z ∈ classSat (gramSection (gsMat B.Z)) (ρ D) 1 (c.Qgl p) σ (Rcap D + 1)) :
    ∀ x ∈ twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) (↑(c.Qgl p) : Mϱ) Rw RS),
      ∀ z ∈ Ω, (dualGram (((kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x)⁻¹ * z)).det.re ≤
        capExp86 D (gramSection (gsMat B.Z)) := by
  refine hΩdet_of_decomp (B.canonZ0 hB) c hCE p
    (fun x ↦ (kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x) _ Ω hw0 hRw ?_
  intro x hx z hz
  rw [kTw_canonZ0] at hx
  simp only [kTw_canonZ0]
  obtain ⟨hz1, hbox, f, hf, hlen, hO⟩ := hΩ z hz
  rw [one_mul] at hO
  obtain ⟨ub, uc, h, he, hb, hc⟩ :=
    dec_twistBase_one (c.Qgl p) hw0 hRS σ hx hf hz1 ⟨hO.1.le, hO.2.le⟩
  refine ⟨ub, uc, f * z, h, he, hb, ?_, ?_, ?_⟩
  · rw [show 2 * Rcap D + 2 = 2 * (Rcap D + 1) by ring]; exact hc
  · intro a
    rw [frameVector_mul_of_mem_besselFixer hf]
    exact (hbox a).trans (by linarith)
  · simpa using hlen.le

/-- **`hΩdet` at the `Z₀` canonical base for the cut class region** `Ω ⊆ cellRegionSP c i ∩
classSat(R_cap + 1)`: the capture lemma supplies the closed shifted ball. -/
theorem hΩdet_canonZ0_cell (B : SliceBase D γ) (hB : B.Z = realFrameGram γ) {ρ' : ℝ}
    {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D} (c : CellInputP (sliceShearK (B.canonZ0 hB) hρ hρρ))
    (hCE : ∀ x, c.CE x = CEk (B.canonZ0 hB) x) (i : CellClassIdxP c) {Rw RS : ℝ}
    (hw0 : 0 ≤ Rw) (hRw : (Rw + 2 * Rcap D + 2) ^ 2 ≤ ρ D ^ 10)
    (hRS : 2 * D.shape.ϱ * RS ≤ Rw ^ 2) {Ω : Set D.shape.G₁}
    (hΩ : Ω ⊆ cellRegionSP c i ∩ classSat (gramSection (gsMat B.Z)) (ρ D) 1 (c.Qgl i.1)
      (skewOf (ofInt (i.2 : CellIdx D → ℤ))) (Rcap D + 1)) :
    ∀ x ∈ twistBase (kTw (B.canonZ0 hB)) (chartBase (D := D) (↑(c.Qgl i.1) : Mϱ) Rw RS),
      ∀ z ∈ Ω, (dualGram (((kTw (B.canonZ0 hB))⁻¹ * D.shape.fixerShift x)⁻¹ * z)).det.re ≤
        capExp86 D (gramSection (gsMat B.Z)) := by
  refine hΩdet_canonZ0 B hB c hCE i.1 hw0 hRw hRS _ fun z hz ↦ ⟨?_, (hΩ hz).2⟩
  have hcap := (cellRegionSP_capture c hCE i (hΩ hz).1).2
  rw [Set.mem_ofPred_eq, leviElement_one, inv_one, one_mul, SliceBase.canonZ0_k₀, one_mul] at hcap
  exact shiftedBall_mono _ _ (by linarith) hcap

end New.Strip34.Cover
