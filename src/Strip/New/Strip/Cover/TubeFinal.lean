module

public import Strip.New.Strip.Cover.TubeDirect

set_option autoImplicit false

/-! # The separation budget

* `one_le_volume_closedBall_bR`: `1 ≤ vol(B_b)` (the unit cube `[-1/2,1/2]^{N̂}` sits inside).
* `FlatBump.M0_ge`, `abs_ftBump_alpha_le`: `|α_j| ≤ m!·(2e)^m`.
* `tubeInner_le`, `supCost_tube_le_real`: per-θ cost `≤ J·m!(2e)^m·e³·CA·(2R_s+1)^{ϱ²}·(N̂+1)^{2n²}`.
* `tubeCAJ_le`, `tubeRs_le`, `nodeA_le`, `tubeTotal_le`: the ρ/T/N̂ budget.
* **`smoothSepHypothesisK`**: `SmoothSepHypothesisK`, via `smoothSepHypothesisK_of_costBound'`.
-/

@[expose] public section

noncomputable section
open MeasureTheory ENNReal Metric Set Real
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace New.ShearPartition

/-- `M₀ ≥ ∫_0^{R_*²} u^{m−1} = R_*^{2m}/m` (the flat part of `g`). -/
lemma FlatBump.M0_ge {m : ℕ} {Rs S : ℝ} (G : FlatBump m Rs S) (hm : 0 < m) :
    (Rs ^ 2) ^ m / m ≤ G.M0 := by
  have hint : IntegrableOn (fun u ↦ G.g u * u ^ (m - 1)) (Ioi 0) :=
    Integrable.of_integral_ne_zero G.M0_pos.ne'
  have h1 : ∫ u in Ioc 0 (Rs ^ 2), G.g u * u ^ (m - 1) ≤ G.M0 := by
    unfold FlatBump.M0
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall fun x hx ↦ Ioc_subset_Ioi_self hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (G.nonneg u) (pow_nonneg (le_of_lt hu) _)
  have h2 : ∫ u in Ioc 0 (Rs ^ 2), G.g u * u ^ (m - 1) = ∫ u in Ioc 0 (Rs ^ 2), u ^ (m - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [G.flat u hu.2, one_mul]
  rw [h2, ← intervalIntegral.integral_of_le (by positivity), integral_pow] at h1
  have e : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [e] at h1
  have e2 : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [← Nat.cast_add_one, e]
  rw [e2] at h1
  simpa [zero_pow hm.ne'] using h1

/-- `|α_j| ≤ m!·(2e)^m` at the nodes `1 + j/m`, provided `π R_*² ≥ 1`. -/
lemma FlatBump.abs_alpha_le {m : ℕ} {Rs S : ℝ} (G : FlatBump m Rs S) (hm : 0 < m)
    (hR : 1 ≤ π * Rs ^ 2) (j : Fin (m + 1)) :
    |G.α (nodes m) j| ≤ m.factorial * (2 * Real.exp 1) ^ m := by
  have hM0 := G.M0_ge hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hβ0 : 0 < G.β := inv_pos.2 (mul_pos (cm_pos m) G.M0_pos)
  have hβ : G.β ≤ m.factorial := by
    unfold FlatBump.β
    have hpos : 0 < cm m * G.M0 := mul_pos (cm_pos m) G.M0_pos
    refine (inv_le_comm₀ hpos (by positivity)).2 ?_
    have hc : cm m * ((Rs ^ 2) ^ m / m) = (π * Rs ^ 2) ^ m / m.factorial := by
      unfold cm
      have : (m.factorial : ℝ) = m * (m - 1).factorial := by
        rw [← Nat.mul_factorial_pred hm.ne']; push_cast; ring
      rw [this, mul_pow]; field_simp
    calc (m.factorial : ℝ)⁻¹ ≤ (π * Rs ^ 2) ^ m / m.factorial := by
          rw [inv_eq_one_div]; gcongr; exact one_le_pow₀ hR
      _ = cm m * ((Rs ^ 2) ^ m / m) := hc.symm
      _ ≤ cm m * G.M0 := mul_le_mul_of_nonneg_left hM0 (cm_pos m).le
  have hP : |∏ l ∈ Finset.univ.erase j, (nodes m j - nodes m l)|⁻¹ ≤ (2 * Real.exp 1) ^ m :=
    (Finset.single_le_sum (f := fun j ↦ |∏ l ∈ Finset.univ.erase j, (nodes m j - nodes m l)|⁻¹)
      (fun _ _ ↦ inv_nonneg.2 (abs_nonneg _)) (Finset.mem_univ j)).trans
      (sum_inv_abs_prod_nodes_le hm)
  rw [FlatBump.α, abs_div, abs_of_pos hβ0, div_eq_mul_inv]
  exact mul_le_mul hβ hP (inv_nonneg.2 (abs_nonneg _)) (by positivity)

end New.ShearPartition

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} (D : Data P)

lemma two_le_Rhat : 2 ≤ Rhat D := by
  unfold Rhat
  have hρ := one_le_ρ D
  have hn : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have h6 : (2 : ℝ) ≤ √(6 * n D) := by
    rw [show (2 : ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have : (1 : ℝ) ≤ ρ D ^ 2 := one_le_pow₀ hρ
  nlinarith

lemma NhatN_le_bR : (NhatN D : ℝ) ≤ bR D := by
  unfold bR; rw [Nhat_eq]
  have := two_le_Rhat D
  have : (0 : ℝ) ≤ NhatN D := Nat.cast_nonneg _
  nlinarith

/-- **Step 1**: `1 ≤ vol(B_b)`. -/
theorem one_le_volume_closedBall_bR : 1 ≤ volume (closedBall (0 : AhatE D) (bR D)) := by
  have hp := PiLp.volume_preserving_ofLp (ι := Fin (NhatN D))
  have hN1 : (1 : ℝ) ≤ NhatN D := by exact_mod_cast NhatN_pos D
  have hsub : (WithLp.ofLp (p := 2) (V := Fin (NhatN D) → ℝ)) ⁻¹'
      (closedBall (0 : Fin (NhatN D) → ℝ) (1 / 2)) ⊆ closedBall (0 : AhatE D) (bR D) := by
    intro x hx
    simp only [mem_preimage, mem_closedBall, dist_zero_right] at hx ⊢
    have hi : ∀ i, ‖x i‖ ≤ 1 / 2 := fun i ↦
      (norm_le_pi_norm (WithLp.ofLp x) i).trans hx
    rw [EuclideanSpace.norm_eq]
    have hs : ∑ i, ‖x i‖ ^ 2 ≤ bR D ^ 2 := by
      calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin (NhatN D), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have := hi i; have := norm_nonneg (x i); nlinarith
        _ = NhatN D := by simp
        _ ≤ bR D ^ 2 := by have := NhatN_le_bR D; nlinarith
    calc √(∑ i, ‖x i‖ ^ 2) ≤ √(bR D ^ 2) := Real.sqrt_le_sqrt hs
      _ = bR D := Real.sqrt_sq (bR_pos D).le
  calc (1 : ℝ≥0∞) = volume (closedBall (0 : Fin (NhatN D) → ℝ) (1 / 2)) := by
        rw [Real.volume_pi_closedBall _ (by norm_num)]; norm_num
    _ = volume ((WithLp.ofLp (p := 2) (V := Fin (NhatN D) → ℝ)) ⁻¹'
          (closedBall (0 : Fin (NhatN D) → ℝ) (1 / 2))) :=
        (hp.measure_preimage measurableSet_closedBall.nullMeasurableSet).symm
    _ ≤ _ := measure_mono hsub

/-- **Step 2**: `|α_j| ≤ m!·(2e)^m` for the flat-top bump. -/
theorem abs_ftBump_alpha_le (hm : 0 < mC D) (j : Fin (mC D + 1)) :
    |(ftBump D (mC D)).α (nodes (mC D)) j| ≤ (mC D).factorial * (2 * Real.exp 1) ^ mC D :=
  (ftBump D (mC D)).abs_alpha_le hm (by
    have h2 := two_le_Rhat D; have h3 := Real.pi_gt_three; nlinarith [mul_le_mul h3.le (pow_le_pow_left₀ (by norm_num) h2 2) (by norm_num) (by positivity)]) j

lemma dims_sum : 2 * (D.shape.ϱ * Fintype.card D.shape.κ) + 2 * Fintype.card D.shape.κ +
    2 * n D ^ 2 = NhatN D := by
  show _ = 2 * n D * (Fintype.card D.shape.κ + n D)
  have : n D = D.shape.ϱ + 1 := rfl
  rw [this]; ring

lemma aR_div_bR : aR D / bR D = 1 + 2 / (NhatN D : ℝ) := by
  have hb := bR_pos D
  have hR := Rhat_pos D
  have hN' : (0 : ℝ) < NhatN D := Nat.cast_pos.2 (NhatN_pos D)
  have hN'' : Nhat D ≠ 0 := (Nhat_pos D).ne'
  unfold aR bR; rw [← Nhat_eq]; field_simp

/-- The fibre `Γ` of `supCost_tube_le` is `gammaW_le`'s. -/
lemma gammaTube_le :
    (aR D / bR D) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) + 2 * Fintype.card D.shape.κ) /
      (√(1 - tubeEps D ^ 2) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) +
        2 * Fintype.card D.shape.κ) * tubeEps D ^ (2 * n D ^ 2)) ≤
      ((NhatN D : ℝ) + 1) ^ (4 * n D ^ 2) := by
  have h1 : 1 ≤ aR D / bR D := by
    rw [aR_div_bR]; have : 0 ≤ 2 / (NhatN D : ℝ) := by positivity
    linarith
  unfold tubeEps
  exact gammaW_le (NhatN_pos D) (dims_sum D) rfl (one_le_n D) h1 (aR_div_bR D).le

/-- **Step 3**: the bracket of `supCost_tube_le` is at most `W²`,
`W = e³·CA·(2R_s+1)^{ϱ²}·(N̂+1)^{2n²}`. -/
theorem tubeInner_le (θ : TubeΘ D) {Rw RS Rs CA : ℝ} {M : ℝ≥0∞} (hM : M ≤ 1)
    (Rw_ge : (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) * (2 * bR D + 2 * R1 D) ≤ Rw)
    (hϱ : 1 ≤ D.shape.ϱ) (hRS : 1 ≤ RS) (hRs : 0 ≤ Rs) :
    ENNReal.ofReal ((bR D + (√(1 + etaP D) * Rw + 2 * Rbox D) / √(nodes (mC D) θ.2.1)) ^
        (2 * (D.shape.ϱ * Fintype.card D.shape.κ))) *
      ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card (CellIdx D) * M *
      tubeM (D := D) CA (√(1 + 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ))) Rw RS θ *
      ENNReal.ofReal ((aR D / bR D) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) +
          2 * Fintype.card D.shape.κ) /
        (√(1 - tubeEps D ^ 2) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) +
          2 * Fintype.card D.shape.κ) * tubeEps D ^ (2 * n D ^ 2))) ≤
    ENNReal.ofReal ((Real.exp 3 * CA * (2 * Rs + 1) ^ Fintype.card (CellIdx D) *
      ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2)) ^ 2) := by
  have hκ := card_kappa_pos (D := D)
  have hm1 : 1 ≤ D.shape.ϱ * Fintype.card D.shape.κ := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) hκ.ne')
  have hfr : Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) =
      2 * (D.shape.ϱ * Fintype.card D.shape.κ) := by
    rw [finrank_matrix_complex, Fintype.card_fin]
  have hnu1 := one_le_nodes (mC D) θ.2.1
  have hnu2 : nodes (mC D) θ.2.1 ≤ 2 := by
    have hm : 0 < mC D := card_SLIdx_pos (two_le_n hϱ)
    exact nodes_le_two hm θ.2.1
  set lam := √(1 + 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ))
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam : lam ^ 2 ≤ 1 + 1 / ((D.shape.ϱ * Fintype.card D.shape.κ : ℕ) : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; exact le_rfl
  have hF := tubeFolner_le D hm1 Rw_ge hnu1 hnu2 hlam0 hlam
  have hb := bR_pos D
  have hbox := Rbox_nonneg (D := D)
  have hRw : 0 ≤ Rw := by
    have h1 : (1 : ℝ) ≤ (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) := by exact_mod_cast hm1
    have := R1_nonneg D
    nlinarith
  set F1 := (bR D + (√(1 + etaP D) * Rw + 2 * Rbox D) / √(nodes (mC D) θ.2.1)) ^
    (2 * (D.shape.ϱ * Fintype.card D.shape.κ))
  set F2 := (lam * √(nodes (mC D) θ.2.1) / Rw) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ))
  have hF1 : 0 ≤ F1 := by positivity
  have hF2 : 0 ≤ F2 := by positivity
  set Γ := (aR D / bR D) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) +
          2 * Fintype.card D.shape.κ) /
        (√(1 - tubeEps D ^ 2) ^ (2 * (D.shape.ϱ * Fintype.card D.shape.κ) +
          2 * Fintype.card D.shape.κ) * tubeEps D ^ (2 * n D ^ 2))
  have ha : 0 < aR D := by unfold aR; linarith [Rhat_nonneg D]
  have hΓ0 : 0 ≤ Γ := div_nonneg (pow_nonneg (div_nonneg ha.le hb.le) _)
    (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (pow_nonneg (Real.sqrt_nonneg _) _))
  have hΓ := gammaTube_le D
  set X := (2 * Rs + 1) ^ Fintype.card (CellIdx D)
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
  have h2RS : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * RS) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hinv : (ENNReal.ofReal (2 * RS) ^ Fintype.card (CellIdx D))⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.2 (one_le_pow₀ h2RS)
  unfold tubeM
  rw [hfr]
  calc _ ≤ ENNReal.ofReal F1 * ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card (CellIdx D) * 1 *
        (ENNReal.ofReal (CA ^ 2) * 1 * ENNReal.ofReal F2) * ENNReal.ofReal Γ := by
        gcongr
    _ = ENNReal.ofReal F1 * ENNReal.ofReal X * ENNReal.ofReal (CA ^ 2) * ENNReal.ofReal F2 *
        ENNReal.ofReal Γ := by
          rw [← ENNReal.ofReal_pow (p := 2 * Rs + 1) (by linarith)]; ring
    _ = ENNReal.ofReal (F1 * X * CA ^ 2 * F2 * Γ) := by
        rw [ENNReal.ofReal_mul, ENNReal.ofReal_mul, ENNReal.ofReal_mul, ENNReal.ofReal_mul] <;>
          positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have he : Real.exp 3 ^ 2 = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
        have hN : (((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2)) ^ 2 = ((NhatN D : ℝ) + 1) ^ (4 * n D ^ 2) := by
          rw [← pow_mul]; ring_nf
        have hXX : X ≤ X ^ 2 := by nlinarith
        rw [mul_pow, mul_pow, mul_pow, he, hN]
        calc F1 * X * CA ^ 2 * F2 * Γ = ((F1 * F2) * CA ^ 2 * X) * Γ := by ring
          _ ≤ (Real.exp 6 * CA ^ 2 * X ^ 2) * ((NhatN D : ℝ) + 1) ^ (4 * n D ^ 2) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hF (sq_nonneg CA)) hXX
                (by linarith) (by positivity)) hΓ hΓ0 (by positivity)
          _ = _ := by ring

section PerThetaReal
open ProbabilityTheory
variable {D} {γ : D.shape.G₁} {ρ' : ℝ}
variable {v : NumberField.InfinitePlace D.E} {Ω : Set D.shape.G₁}

lemma jBound_nonneg (ϱ : ℕ) (M : ℝ) : 0 ≤ jBound ϱ M := by unfold jBound; positivity

/-- **Steps 1–3 at fixed `θ`**: the per-`θ` cost is at most
`J·m!(2e)^m·e³·CA·(2R_s+1)^{ϱ²}·(N̂+1)^{2n²}` (`vol(B_b)` cancels against `nodeW = α/vol`, `κ`-linear powers cancelled). -/
theorem supCost_tube_le_real {B : SliceBase D γ} (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D)
    (hϱ : 1 ≤ D.shape.ϱ)
    (i : CellClassIdxP (CellInputP.ofK B hρ hρρ hϱ)) {L : SepLift D v γ Ω}
    (hL : LiftBaseK B ((CellInputP.ofK B hρ hρρ hϱ).Q i.1.1 i.1.2) L)
    (hY₀ : CYBound (CellInputP.ofK B hρ hρρ hϱ) i.1 L (√(1 + etaP D) * hL.Rw))
    (CA : ℝ) (hCA : 0 ≤ CA) (θ : TubeΘ D)
    (hθ : θ.1 ∈ (CellInputP.ofK B hρ hρρ hϱ).pc i.1) :
    supCost ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (volume.prod volume)
        (smoothFamP (bR D) (tdC1 (b := B) L) (tdV (b := B) L)
          (tdSx (CellInputP.ofK B hρ hρρ hϱ) i.1 i.2 L) θ)
        (fun ξ ↦ L.canonQ (phiTube (CellInputP.ofK B hρ hρρ hϱ) i.1 CA θ ξ)) ≤
      ENNReal.ofReal (jBound (n D) (wBound D (Rbox D) (√2 * hL.Rw)) *
        ((mC D).factorial * (2 * Real.exp 1) ^ mC D) *
        (Real.exp 3 * CA * (2 * tubeRs D hL.Rw hL.RS (√(1 + etaP D) * hL.Rw) + 1) ^
          Fintype.card (CellIdx D) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2))) := by
  have hRw0 : 0 ≤ hL.Rw := by
    have hκ := card_kappa_pos (D := D)
    have h1 : (1 : ℝ) ≤ (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) := by
      have : 1 ≤ D.shape.ϱ * Fintype.card D.shape.κ := Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by omega) hκ.ne')
      exact_mod_cast this
    have := R1_nonneg D; have := bR_pos D
    nlinarith [hL.Rw_ge]
  have hRs0 : 0 ≤ tubeRs D hL.Rw hL.RS (√(1 + etaP D) * hL.Rw) := by
    have := Rbox_nonneg (D := D); have := (bR_pos D).le
    have := (zero_le_one.trans hL.one_le_RS)
    have ha : 0 < aR D := by unfold aR; linarith [Rhat_nonneg D, bR_pos D]
    unfold tubeRs U0K'; positivity
  refine (supCost_tube_le hρ hρρ hϱ i hL hY₀ (by positivity) CA θ hθ).trans ?_
  have hin := tubeInner_le D θ (M := (D.shape.fixerMeasure L.c)[|(L.𝔅)] univ) prob_le_one
    hL.Rw_ge hϱ hL.one_le_RS hRs0 (CA := CA)
  set W := Real.exp 3 * CA * (2 * tubeRs D hL.Rw hL.RS (√(1 + etaP D) * hL.Rw) + 1) ^
    Fintype.card (CellIdx D) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2)
  have hW : 0 ≤ W := by positivity
  set V := volume (closedBall (0 : AhatE D) (bR D))
  have hV1 : 1 ≤ V := one_le_volume_closedBall_bR D
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  set vr := V.toReal
  have hv1 : 1 ≤ vr := by
    have := ENNReal.toReal_mono hVt hV1; rwa [ENNReal.toReal_one] at this
  have hv0 : 0 < vr := by linarith
  have hVe : V = ENNReal.ofReal vr := (ENNReal.ofReal_toReal hVt).symm
  set J := jBound (n D) (wBound D (Rbox D) (√2 * hL.Rw))
  have hJ : 0 ≤ J := jBound_nonneg _ _
  set A := ((mC D).factorial : ℝ) * (2 * Real.exp 1) ^ mC D
  have hm : 0 < mC D := card_SLIdx_pos (two_le_n hϱ)
  have hα := abs_ftBump_alpha_le D hm θ.2.1
  have hnode : |nodeW D θ.2.1| = |(ftBump D (mC D)).α (nodes (mC D)) θ.2.1| * vr⁻¹ := by
    unfold nodeW; rw [abs_mul, abs_of_pos (inv_pos.2 hv0)]
  calc _ ≤ ENNReal.ofReal (J * |nodeW D θ.2.1|) * (V * ENNReal.ofReal (W ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal (J * |nodeW D θ.2.1| * (vr * W)) := by
        rw [hVe, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hW, ← ENNReal.ofReal_mul hv0.le, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hnode]
        calc J * (|(ftBump D (mC D)).α (nodes (mC D)) θ.2.1| * vr⁻¹) * (vr * W)
            = J * |(ftBump D (mC D)).α (nodes (mC D)) θ.2.1| * (vr⁻¹ * vr) * W := by ring
          _ ≤ J * A * 1 * W := by rw [inv_mul_cancel₀ hv0.ne']; gcongr
          _ = _ := by ring

end PerThetaReal

section Budget

lemma jBound_mono (ϱ : ℕ) {M M' : ℝ} (h0 : 0 ≤ M) (h : M ≤ M') : jBound ϱ M ≤ jBound ϱ M' := by
  unfold jBound
  have h1 : 0 ≤ 1 + M := by linarith
  gcongr

lemma etaP_le_one (hϱ : 1 ≤ D.shape.ϱ) : etaP D ≤ 1 := by
  unfold etaP
  have hκ : (1 : ℝ) ≤ Fintype.card D.shape.κ := by exact_mod_cast card_kappa_pos (D := D)
  have h1 : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
  rw [div_le_one (by positivity)]; nlinarith

lemma sqrt_one_add_etaP_le (hϱ : 1 ≤ D.shape.ϱ) : √(1 + etaP D) ≤ √2 :=
  Real.sqrt_le_sqrt (by linarith [etaP_le_one D hϱ])

/-- **Step 4**: `CA·J ≤ ρ^{16n²}` at `CA = CAof(U0K'(√(1+η)R_w))`. -/
theorem tubeCAJ_le (hϱ : 1 ≤ D.shape.ϱ) {Rw : ℝ} (hRw0 : 0 ≤ Rw)
    (Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)) :
    CAof D (U0K' D (√(1 + etaP D) * Rw)) * jBound (n D) (wBound D (Rbox D) (√2 * Rw)) ≤
      ρ D ^ (16 * n D ^ 2) := by
  refine le_trans ?_ (tubeCACO_le D hRw0 Rw_le)
  have hJ : 0 ≤ jBound (n D) (wBound D (Rbox D) (√2 * Rw)) := jBound_nonneg _ _
  refine mul_le_mul_of_nonneg_right ?_ hJ
  unfold CAof
  have hbox := Rbox_nonneg (D := D)
  have hb := (bR_pos D).le
  have ha : 0 ≤ aR D := by unfold aR; linarith [Rhat_nonneg D]
  have hY : √(1 + etaP D) * Rw ≤ √2 * Rw := mul_le_mul_of_nonneg_right (sqrt_one_add_etaP_le D hϱ) hRw0
  have hκ : 1 ≤ √(Fintype.card D.shape.κ : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast card_kappa_pos (D := D))
  have hU : U0K' D (√(1 + etaP D) * Rw) ≤ U0K D (√2 * Rw) := by
    unfold U0K' U0K wBound
    have h0 : 0 ≤ √2 * Rw + 2 * Rbox D := by positivity
    nlinarith
  refine jBound_mono _ (by unfold U0K'; positivity) ?_
  exact mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg 2)

lemma Rhat_le_bR : Rhat D ≤ bR D := by
  unfold bR
  have h : (2 : ℝ) ≤ Nhat D := by
    rw [Nhat_eq]
    have : 2 ≤ NhatN D := le_trans (by nlinarith [one_le_n D]) (two_n_sq_le_NhatN D)
    exact_mod_cast this
  nlinarith [Rhat_pos D]

/-- **Step 5a**: the fibre cube radius `2·tubeRs + 1 ≤ ρ⁵`. -/
theorem tubeRs_le (hϱ : 1 ≤ D.shape.ϱ) {Rw RS : ℝ} (hRw0 : 0 ≤ Rw) (hRS0 : 0 ≤ RS)
    (Rw_le : Rw ≤ (NhatN D : ℝ) * (bR D + R1 D)) (RS_le : RS ≤ Rw * (bR D + R1 D)) :
    2 * tubeRs D Rw RS (√(1 + etaP D) * Rw) + 1 ≤ ρ D ^ 5 := by
  set b := D.filling.b
  have hb := b_ge_1000 D
  have hρ := one_le_ρ D
  set s := b ^ 2 * ρ D ^ 2 with hs
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ (by linarith)
    have : (1 : ℝ) ≤ ρ D ^ 2 := one_le_pow₀ hρ
    nlinarith
  have hR1 : R1 D ≤ 2 * s := by rw [hs]; have := R1_le D; linarith
  have hbR : bR D ≤ s := bR_le D
  have hR10 := R1_nonneg D
  have hbR0 := (bR_pos D).le
  have hN : (NhatN D : ℝ) ≤ b := by rw [← Nhat_eq]; linarith [Nhat_add_one_le_b D]
  have hnb := n_le_b D
  have hbs : b ≤ s := by
    rw [hs]
    have : (1 : ℝ) ≤ ρ D ^ 2 := one_le_pow₀ hρ
    nlinarith
  have hRbox : Rbox D ≤ 3 * s := by unfold Rbox; linarith
  have hRbox0 := Rbox_nonneg (D := D)
  have hRw : Rw ≤ 3 * b * s := by
    calc Rw ≤ (NhatN D : ℝ) * (bR D + R1 D) := Rw_le
      _ ≤ b * (3 * s) := mul_le_mul hN (by linarith) (by linarith) (by linarith)
      _ = 3 * b * s := by ring
  have hRS : RS ≤ 9 * b * s ^ 2 := by
    calc RS ≤ Rw * (bR D + R1 D) := RS_le
      _ ≤ (3 * b * s) * (3 * s) := mul_le_mul hRw (by linarith) (by linarith) (by positivity)
      _ = 9 * b * s ^ 2 := by ring
  have hRh := Rhat_le_bR D
  have ha : aR D ≤ 2 * s := by unfold aR; linarith
  have ha0 : 0 ≤ aR D := by unfold aR; linarith [Rhat_nonneg D]
  have hs2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs20 := Real.sqrt_nonneg 2
  have hY : √(1 + etaP D) * Rw ≤ 6 * b * s := by
    have := sqrt_one_add_etaP_le D hϱ
    calc √(1 + etaP D) * Rw ≤ 2 * (3 * b * s) :=
          mul_le_mul (this.trans hs2) hRw hRw0 (by norm_num)
      _ = 6 * b * s := by ring
  have hY0 : 0 ≤ √(1 + etaP D) * Rw := by positivity
  have hU : U0K' D (√(1 + etaP D) * Rw) ≤ 15 * b * s := by
    unfold U0K'; nlinarith
  have hU0 : 0 ≤ U0K' D (√(1 + etaP D) * Rw) := by unfold U0K'; positivity
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hsRbox : √2 * Rbox D ≤ 6 * s := by nlinarith
  have hsRbox0 : 0 ≤ √2 * Rbox D := by positivity
  have hmid : √2 * Rbox D * (Rw + 2 * (√2 * Rbox D)) + Rw * (√2 * Rbox D) ≤ 72 * b * s ^ 2 := by
    have h1 : Rw + 2 * (√2 * Rbox D) ≤ 3 * b * s + 12 * s := by linarith
    have h2 : √2 * Rbox D * (Rw + 2 * (√2 * Rbox D)) ≤ 6 * s * (3 * b * s + 12 * s) :=
      mul_le_mul hsRbox h1 (by positivity) (by positivity)
    have h3 : Rw * (√2 * Rbox D) ≤ 3 * b * s * (6 * s) := mul_le_mul hRw hsRbox hsRbox0 (by positivity)
    nlinarith
  have hlast : 4 * U0K' D (√(1 + etaP D) * Rw) * (bR D + U0K' D (√(1 + etaP D) * Rw)) ≤
      960 * b ^ 2 * s ^ 2 := by
    have h1 : bR D + U0K' D (√(1 + etaP D) * Rw) ≤ 16 * b * s := by nlinarith
    calc 4 * U0K' D (√(1 + etaP D) * Rw) * (bR D + U0K' D (√(1 + etaP D) * Rw))
        ≤ 4 * (15 * b * s) * (16 * b * s) := by gcongr
      _ = 960 * b ^ 2 * s ^ 2 := by ring
  have hT : 2 * tubeRs D Rw RS (√(1 + etaP D) * Rw) + 1 ≤ 2100 * b ^ 2 * s ^ 2 := by
    unfold tubeRs
    have : 1 ≤ b ^ 2 * s ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) (one_le_pow₀ hs1)
    nlinarith
  have h37 := b_pow_le_ρ D
  calc 2 * tubeRs D Rw RS (√(1 + etaP D) * Rw) + 1 ≤ 2100 * b ^ 2 * s ^ 2 := hT
    _ = 2100 * b ^ 6 * ρ D ^ 4 := by rw [hs]; ring
    _ ≤ b ^ 2 * b ^ 6 * ρ D ^ 4 := by
        gcongr; nlinarith
    _ = b ^ 8 * ρ D ^ 4 := by ring
    _ ≤ b ^ 37 * ρ D ^ 4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1 (by norm_num)) (by positivity)
    _ ≤ ρ D * ρ D ^ 4 := by gcongr
    _ = ρ D ^ 5 := by ring

/-- `m!(2e)^m ≤ ρ^{2n²}`. -/
lemma nodeA_le : ((mC D).factorial : ℝ) * (2 * Real.exp 1) ^ mC D ≤ ρ D ^ (2 * n D ^ 2) := by
  have hm : mC D ≤ n D ^ 2 := card_SLIdx_le (n D)
  have hρ := one_le_ρ D
  have hb := b_ge_1000 D
  have h37 := b_pow_le_ρ D
  have hnb := n_le_b D
  have hbρ : D.filling.b ^ 2 ≤ ρ D :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h37
  have hn2 : ((n D ^ 2 : ℕ) : ℝ) ≤ ρ D := by
    rw [Nat.cast_pow]
    exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hnb 2) hbρ
  have he : 2 * Real.exp 1 ≤ ρ D := by
    have h1 : D.filling.b ≤ ρ D :=
      le_trans (le_self_pow₀ (by linarith) (by norm_num)) h37
    have := Real.exp_one_lt_d9; linarith
  have hf : ((mC D).factorial : ℝ) ≤ ρ D ^ (n D ^ 2) := by
    calc ((mC D).factorial : ℝ) ≤ ((mC D : ℕ) : ℝ) ^ mC D := by exact_mod_cast Nat.factorial_le_pow _
      _ ≤ ((n D ^ 2 : ℕ) : ℝ) ^ (n D ^ 2) := by
          have : ((mC D : ℕ) : ℝ) ≤ ((n D ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm
          calc ((mC D : ℕ) : ℝ) ^ mC D ≤ ((n D ^ 2 : ℕ) : ℝ) ^ mC D := by gcongr
            _ ≤ _ := pow_le_pow_right₀ (by
                have : 1 ≤ n D ^ 2 := Nat.one_le_pow _ _ (one_le_n D)
                exact_mod_cast this) hm
      _ ≤ ρ D ^ (n D ^ 2) := by gcongr
  have hE : (2 * Real.exp 1) ^ mC D ≤ ρ D ^ (n D ^ 2) :=
    (pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀ hρ hm)
  calc ((mC D).factorial : ℝ) * (2 * Real.exp 1) ^ mC D ≤ ρ D ^ (n D ^ 2) * ρ D ^ (n D ^ 2) :=
        mul_le_mul hf hE (by positivity) (by positivity)
    _ = ρ D ^ (2 * n D ^ 2) := by rw [← pow_add]; ring_nf

end Budget

section Final
open ProbabilityTheory
variable {D}

/-- **Step 5b, the real budget**: per-`θ` constant × piece volume × `#TubeIdx` `≤ SepBound`. -/
lemma tubeTotal_le (γ : D.shape.G₁) (hT : 1 ≤ T D γ) :
    ρ D ^ (24 * n D ^ 2) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) *
      (R1 D ^ (2 * n D) * T D γ) ^ n D * ρ D ^ (2 * n D ^ 2) ≤ SepBound D γ := by
  have hρ := one_le_ρ D
  have hb := b_ge_1000 D
  have h37 := b_pow_le_ρ D
  have hR1 : R1 D ≤ ρ D ^ 3 := by
    have h1 := R1_le D
    have h2 : 2 * D.filling.b ^ 2 ≤ ρ D := by
      calc 2 * D.filling.b ^ 2 ≤ D.filling.b * D.filling.b ^ 2 := by gcongr; linarith
        _ = D.filling.b ^ 3 := by ring
        _ ≤ D.filling.b ^ 37 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ ρ D := h37
    calc R1 D ≤ 2 * D.filling.b ^ 2 * ρ D ^ 2 := h1
      _ ≤ ρ D * ρ D ^ 2 := by gcongr
      _ = ρ D ^ 3 := by ring
  have hN1 : (1 : ℝ) ≤ (NhatN D : ℝ) + 1 := by linarith [(Nat.cast_nonneg (NhatN D) : (0:ℝ) ≤ _)]
  have hT0 : 0 ≤ T D γ := by linarith
  have e1 : (R1 D ^ (2 * n D) * T D γ) ^ n D = R1 D ^ (2 * n D ^ 2) * T D γ ^ n D := by
    rw [mul_pow, ← pow_mul]; ring_nf
  rw [e1]
  unfold SepBound
  rw [Nhat_eq]
  have hR1' : R1 D ^ (2 * n D ^ 2) ≤ ρ D ^ (6 * n D ^ 2) := by
    calc R1 D ^ (2 * n D ^ 2) ≤ (ρ D ^ 3) ^ (2 * n D ^ 2) :=
          pow_le_pow_left₀ (R1_nonneg D) hR1 _
      _ = ρ D ^ (6 * n D ^ 2) := by rw [← pow_mul]; ring_nf
  calc ρ D ^ (24 * n D ^ 2) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) *
        (R1 D ^ (2 * n D ^ 2) * T D γ ^ n D) * ρ D ^ (2 * n D ^ 2)
      ≤ ρ D ^ (24 * n D ^ 2) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) *
        (ρ D ^ (6 * n D ^ 2) * T D γ ^ n D) * ρ D ^ (2 * n D ^ 2) := by gcongr
    _ = T D γ ^ n D * ρ D ^ (32 * n D ^ 2) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) := by
        rw [show 32 * n D ^ 2 = 24 * n D ^ 2 + 6 * n D ^ 2 + 2 * n D ^ 2 by ring, pow_add, pow_add]
        ring
    _ ≤ T D γ ^ (100 * n D) * ρ D ^ (100 * n D ^ 2) * ((NhatN D : ℝ) + 1) ^ (8 * n D ^ 2) := by
        gcongr <;> omega

/-- **Steps 5–6 assembled, concrete form**: the cost inequality of
`smoothSepHypothesisK_of_costBound'` at the witnesses `CellInputP.ofK`, `SmoothInputP.frob`, for
every lift with `LiftBaseK`. -/
theorem tubeCost_ofK_le {P : Parameters} {D : Data P} (hD : D.profile = .strip34)
    {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁} (B : SliceBase D γ)
    (k : CellClassIdxP (CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD)))
    {Ω : Set D.shape.G₁} (L : SepLift D v γ Ω)
    (hL : LiftBaseK B ((CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD)).Q k.1.1 k.1.2) L) :
    ∫⁻ θ, supCost ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (volume.prod volume)
      (smoothFamP (bR D) (tdC1 (b := B) L) (tdV (b := B) L)
        (tdSx (CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD)) k.1 k.2 L) θ)
        (fun ξ ↦ L.canonQ (phiTube (CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD)) k.1
          (CAof D (U0K' D (√(1 + etaP D) * hL.Rw))) θ ξ))
        ∂(tubeMeasure (CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD)) k.1) ≤
      ENNReal.ofReal (SepBound D γ) := by
  have hϱ := one_le_varrho D hD
  have hRw0 : 0 ≤ hL.Rw := by
    have hκ := card_kappa_pos (D := D)
    have h1 : (1 : ℝ) ≤ (D.shape.ϱ * Fintype.card D.shape.κ : ℝ) := by
      have : 1 ≤ D.shape.ϱ * Fintype.card D.shape.κ := Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by omega) hκ.ne')
      exact_mod_cast this
    have := R1_nonneg D; have := bR_pos D
    nlinarith [hL.Rw_ge]
  have hRS0 : 0 ≤ hL.RS := zero_le_one.trans hL.one_le_RS
  have hY₀ : CYBound (CellInputP.ofK B (one_le_ρ D) le_rfl hϱ) k.1 L (√(1 + etaP D) * hL.Rw) := fun x hx Λ hΛ ↦ by
    refine (frob_CEk_mul_le_Q_fine B (one_le_ρ D) le_rfl hϱ k.1.1 k.1.2 hΛ _).trans ?_
    have hq := hL.baseQ_le x hx
    rw [frobSq_eq_norm_sq] at hq
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_iff_left₀ (norm_nonneg _) hRw0 two_ne_zero).1 hq) (by positivity)
  have hCA : 0 ≤ CAof D (U0K' D (√(1 + etaP D) * hL.Rw)) := jBound_nonneg _ _
  set K : ℝ := ρ D ^ (24 * n D ^ 2) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2)
  have hρ := one_le_ρ D
  have hθ : ∀ θ : TubeΘ D, θ.1 ∈ (CellInputP.ofK B (one_le_ρ D) le_rfl hϱ).pc k.1 →
      supCost ((D.shape.fixerMeasure L.c)[|(L.𝔅)]) (volume.prod volume)
        (smoothFamP (bR D) (tdC1 (b := B) L) (tdV (b := B) L) (tdSx (CellInputP.ofK B (one_le_ρ D) le_rfl hϱ) k.1 k.2 L) θ)
        (fun ξ ↦ L.canonQ (phiTube (CellInputP.ofK B (one_le_ρ D) le_rfl hϱ) k.1 (CAof D (U0K' D (√(1 + etaP D) * hL.Rw))) θ ξ)) ≤ ENNReal.ofReal K := fun θ hθ ↦ by
    refine (supCost_tube_le_real (one_le_ρ D) le_rfl hϱ k hL hY₀ _ hCA θ hθ).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hJ := jBound_nonneg (n D) (wBound D (Rbox D) (√2 * hL.Rw))
    have hCAJ := tubeCAJ_le D hϱ hRw0 hL.Rw_le
    have hA := nodeA_le D
    have hX := tubeRs_le D hϱ hRw0 hRS0 hL.Rw_le hL.RS_le
    set X := 2 * tubeRs D hL.Rw hL.RS (√(1 + etaP D) * hL.Rw) + 1
    have hX0 : 0 ≤ X := by
      have : 0 ≤ tubeRs D hL.Rw hL.RS (√(1 + etaP D) * hL.Rw) := by
        have := Rbox_nonneg (D := D); have := (bR_pos D).le
        have ha : 0 < aR D := by unfold aR; linarith [Rhat_nonneg D, bR_pos D]
        unfold tubeRs U0K'; positivity
      linarith
    have hcard : Fintype.card (CellIdx D) ≤ n D ^ 2 := by
      simp only [CellIdx, Fintype.card_prod, Fintype.card_fin]
      have : D.shape.ϱ ≤ n D := Nat.le_succ _
      nlinarith
    have hXc : X ^ Fintype.card (CellIdx D) ≤ ρ D ^ (5 * n D ^ 2) :=
      calc X ^ Fintype.card (CellIdx D) ≤ (ρ D ^ 5) ^ Fintype.card (CellIdx D) :=
            pow_le_pow_left₀ hX0 hX _
        _ ≤ (ρ D ^ 5) ^ (n D ^ 2) := pow_le_pow_right₀ (one_le_pow₀ hρ) hcard
        _ = ρ D ^ (5 * n D ^ 2) := by rw [← pow_mul]
    have he : Real.exp 3 ≤ ρ D := by
      have h1 : D.filling.b ≤ ρ D :=
        le_trans (le_self_pow₀ (by linarith [b_ge_1000 D]) (by norm_num)) (b_pow_le_ρ D)
      have : Real.exp 3 ≤ 1000 := by
        have := Real.exp_one_lt_d9
        calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
          _ ≤ 3 ^ 3 := by gcongr; linarith
          _ ≤ 1000 := by norm_num
      linarith [b_ge_1000 D]
    have hN0 : (0 : ℝ) ≤ ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) := by positivity
    calc jBound (n D) (wBound D (Rbox D) (√2 * hL.Rw)) * ((mC D).factorial * (2 * Real.exp 1) ^ mC D) *
          (Real.exp 3 * CAof D (U0K' D (√(1 + etaP D) * hL.Rw)) * X ^ Fintype.card (CellIdx D) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2))
        = (CAof D (U0K' D (√(1 + etaP D) * hL.Rw)) * jBound (n D) (wBound D (Rbox D) (√2 * hL.Rw))) *
            ((mC D).factorial * (2 * Real.exp 1) ^ mC D) * Real.exp 3 *
            X ^ Fintype.card (CellIdx D) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) := by ring
      _ ≤ ρ D ^ (16 * n D ^ 2) * ρ D ^ (2 * n D ^ 2) * ρ D * ρ D ^ (5 * n D ^ 2) *
            ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) := by gcongr
      _ = ρ D ^ (23 * n D ^ 2 + 1) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) := by
          rw [show 23 * n D ^ 2 + 1 = 16 * n D ^ 2 + 2 * n D ^ 2 + 1 + 5 * n D ^ 2 by ring,
            pow_add, pow_add, pow_add, pow_one]
      _ ≤ ρ D ^ (24 * n D ^ 2) * ((NhatN D : ℝ) + 1) ^ (2 * n D ^ 2) := by
          gcongr
          nlinarith [one_le_n D]
  refine (lintegral_tubeMeasure_le (CellInputP.ofK B (one_le_ρ D) le_rfl hϱ) k.1 _ hθ).trans ?_
  have hvol := volume_pc_ofK_le (b := B) (hρ := one_le_ρ D) (hρρ := le_rfl) hϱ k.1
  have hcard := card_TubeIdx_le D
  have hK0 : 0 ≤ K := by positivity
  have hT := B.one_le_T
  calc ENNReal.ofReal K * volume ((CellInputP.ofK B (one_le_ρ D) le_rfl hϱ).pc k.1) * (Fintype.card (TubeIdx D) : ℝ≥0∞)
      ≤ ENNReal.ofReal K * ENNReal.ofReal ((R1 D ^ (2 * n D) * T D γ) ^ n D) *
          ENNReal.ofReal (ρ D ^ (2 * n D ^ 2)) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard
    _ = ENNReal.ofReal (K * (R1 D ^ (2 * n D) * T D γ) ^ n D * ρ D ^ (2 * n D ^ 2)) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hK0 (pow_nonneg (mul_nonneg (pow_nonneg (R1_nonneg D) _)
          (by linarith)) _)), ENNReal.ofReal_mul hK0]
    _ ≤ ENNReal.ofReal (SepBound D γ) := ENNReal.ofReal_le_ofReal (tubeTotal_le γ hT)

/-- **The presentation at the concrete witnesses** (`c = CellInputP.ofK`, `d = SmoothInputP.frob c`),
for every class and every lift with `LiftBaseK` (the content of `smoothSepHypothesisK`, with the
witnesses exposed for the lift side). -/
def sepPresentation_ofK {P : Parameters} {D : Data P} (hD : D.profile = .strip34)
    {v : NumberField.InfinitePlace D.E} {γ : D.shape.G₁} (B : SliceBase D γ)
    (k : CellClassIdxP (CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD)))
    {Ω : Set D.shape.G₁} (L : SepLift D v γ Ω)
    (hL : LiftBaseK B ((CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD)).Q k.1.1 k.1.2) L) :
    SepPresentation ((D.shape.fixerMeasure L.c)[|L.𝔅])
      (tubeMeas (D.filling.besselSystem v) L.A 1)
      (fun x z ↦ (classWeightsσs34P (SmoothInputP.frob
        (CellInputP.ofK B (one_le_ρ D) le_rfl (one_le_varrho D hD))) hD).χ k (L.t x * z)) L.A
      (ENNReal.ofReal (SepBound D γ)) :=
  (tubeDataOf _ (fun _ ↦ rfl) (fun _ ↦ rfl) k L
    (tubeCostInputOf' _ k L (Y₀ := √(1 + etaP D) * hL.Rw) (fun x hx Λ hΛ ↦ by
      refine (frob_CEk_mul_le_Q_fine B (one_le_ρ D) le_rfl (one_le_varrho D hD) k.1.1 k.1.2 hΛ
        _).trans ?_
      have hq := hL.baseQ_le x hx
      rw [frobSq_eq_norm_sq] at hq
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_iff_left₀ (norm_nonneg _) hL.Rw_nonneg two_ne_zero).1 hq) (by positivity))
      (tubeCost_ofK_le hD B k L hL))).toSep L.𝔅_ne_zero L.𝔅_ne_top

end Final

end New.Strip34.Cover
