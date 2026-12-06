module

public import Strip.New.Strip.Cover.SepBlock
public import Strip.New.Strip.Cover.SepFibre3
public import Strip.New.Strip.Cover.SepSmoothClass

set_option autoImplicit false

/-! # The fibred per-parameter cost through the block isometry

* `blockInv`, `blockInv_blockIso`, `blockIso_add_of_mem`: `B(y + v) = (B y).1 + v, (B y).2` for
  `v ∈ K`.
* `smoothP_eq_smoothPF`: the node indicator in block coordinates.
* `supCost_mul_le`, `supCost_mono`: the `c₁` factor (a.e. bound) and monotonicity in `Q`.
* `supCost_smoothP_block`: `supCost` of `smoothP` with a block-`Q` equals that of `smoothPF`.
* **`smoothFamFibre_le`**: the per-θ fibred cost
  `supCost(m, smoothFamP b c₁ v Sx θ, Q) ≤ C₁·|B_b|·(fibre′ bound)` for `Q ≤ g ∘ (block E_P⊕E_W)`.

Normalisation: `|B_b|⁻¹` sits in `nodeW` (hence in `tdC1`), so `C₁ = jBound·|α_j|·|B_b|⁻¹`
and `C₁·|B_b| = jBound·|α_j|`: the fibre′ left-hand side is matched exactly.
-/

@[expose] public section

noncomputable section

open MeasureTheory ENNReal Metric Set

namespace New.Strip34.Cover

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `E_P ⊕ E_W` block type. -/
abbrev BlkT (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)) ×
    EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ)))

/-- The inverse block map. -/
def blockInv (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (w : K × BlkT K L) : E :=
  (w.1 : E) + ((perpIso K L).symm w.2 : E)

lemma continuous_blockInv (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) :
    Continuous (blockInv K L) := by
  unfold blockInv
  exact (continuous_subtypeVal.comp continuous_fst).add
    (continuous_subtypeVal.comp ((perpIso K L).symm.continuous.comp continuous_snd))

lemma blockInv_blockIso (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (y : E) :
    blockInv K L (blockIso K L y) = y := by
  simp only [blockInv, blockIso, LinearIsometryEquiv.symm_apply_apply]
  exact K.starProjection_add_starProjection_orthogonal y

lemma blockIso_add_of_mem (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (y : E) {v : E}
    (hv : v ∈ K) :
    blockIso K L (y + v) = ((blockIso K L y).1 + ⟨v, hv⟩, (blockIso K L y).2) := by
  have h1 : K.orthogonalProjectionOnto v = ⟨v, hv⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := K) ⟨v, hv⟩
  have h2 : Kᗮ.orthogonalProjectionOnto v = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (K.le_orthogonal_orthogonal hv)
  simp [blockIso, map_add, h1, h2]

variable {X : Type} [MeasurableSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

lemma smoothP_eq_smoothPF (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) {b : ℝ} (hb : 0 ≤ b)
    (v : X → E) (hvK : ∀ x, v x ∈ K) (Sx : X → E → ι → ℝ) (ξ : E × (ι → ℝ)) (x : X) :
    smoothP b v Sx ξ x = smoothPF b (fun x ↦ (⟨v x, hvK x⟩ : K))
      (fun x r ↦ Sx x (blockInv K L r)) ((blockIso K L ξ.1, ξ.2)) x := by
  unfold smoothP smoothPF
  have hn := blockIso_norm_sq K L (ξ.1 + v x)
  rw [blockIso_add_of_mem K L _ (hvK x)] at hn
  have hiff : ‖ξ.1 + v x‖ ≤ b ↔
      ‖(blockIso K L ξ.1).1 + ⟨v x, hvK x⟩‖ ^ 2 + ‖(blockIso K L ξ.1).2‖ ^ 2 ≤ b ^ 2 := by
    rw [hn]; exact (pow_le_pow_iff_left₀ (norm_nonneg _) hb two_ne_zero).symm
  have hB : Sx x (blockInv K L (blockIso K L ξ.1)) = Sx x ξ.1 := by rw [blockInv_blockIso]
  beta_reduce
  rw [hB]
  by_cases h : ‖ξ.1 + v x‖ ≤ b ∧ ξ.2 + Sx x ξ.1 ∈ cell01
  · rw [if_pos h, if_pos ⟨hiff.1 h.1, h.2⟩]
  · rw [if_neg h, if_neg (fun h' ↦ h ⟨hiff.2 h'.1, h'.2⟩)]

section Gen
variable {Ξ : Type*} [MeasurableSpace Ξ]

lemma supCost_mono (m : Measure X) (lam : Measure Ξ) (p : Ξ → X → ℂ) {Q Q' : Ξ → ℝ≥0∞}
    (h : ∀ ξ, Q ξ ≤ Q' ξ) : supCost m lam p Q ≤ supCost m lam p Q' := by
  unfold supCost
  exact lintegral_mono fun ξ ↦ by gcongr; exact h ξ

lemma supCost_mul_le (m : Measure X) (lam : Measure Ξ) (p : Ξ → X → ℂ) (Q : Ξ → ℝ≥0∞)
    (c : X → ℂ) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hc : ∀ᵐ x ∂m, ‖c x‖ₑ ≤ C) :
    supCost m lam (fun ξ x ↦ c x * p ξ x) Q ≤ C * supCost m lam p Q := by
  unfold supCost
  rw [← lintegral_const_mul' _ _ hC]
  refine lintegral_mono fun ξ ↦ ?_
  have hin : ∫⁻ x, ‖c x * p ξ x‖ₑ ^ 2 ∂m ≤ C ^ 2 * ∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m := by
    rw [← lintegral_const_mul' _ _ (pow_ne_top hC)]
    refine lintegral_mono_ae (hc.mono fun x hx ↦ ?_)
    rw [enorm_mul, mul_pow]
    gcongr
  have h2 : (C ^ 2 * ∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) =
      C * (∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ x, ‖c x * p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * Q ξ
      ≤ (C ^ 2 * ∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * Q ξ := by
        gcongr
    _ = C * ((∫⁻ x, ‖p ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * Q ξ) := by rw [h2, mul_assoc]

end Gen

/-- **Transport through the block isometry.** -/
theorem supCost_smoothP_block (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (m : Measure X)
    [SFinite m] {b : ℝ} (hb : 0 ≤ b) {v : X → E} (hvm : Measurable v) (hvK : ∀ x, v x ∈ K)
    {Sx : X → E → ι → ℝ} (hSx : Measurable fun w : X × E ↦ Sx w.1 w.2)
    {g : BlkT K L → ℝ≥0∞} (hg : Measurable g) :
    supCost m (volume.prod volume) (smoothP b v Sx) (fun ξ ↦ g (blockIso K L ξ.1).2) =
      supCost m volume (smoothPF b (fun x ↦ (⟨v x, hvK x⟩ : K))
        (fun x r ↦ Sx x (blockInv K L r))) (fun ξ ↦ g ξ.1.2) := by
  have hv' : Measurable fun x ↦ (⟨v x, hvK x⟩ : K) := hvm.subtype_mk
  have hS' : Measurable fun w : X × (K × BlkT K L) ↦ Sx w.1 (blockInv K L w.2) :=
    hSx.comp (measurable_fst.prodMk ((continuous_blockInv K L).measurable.comp measurable_snd))
  have hF : Measurable fun ξ : (K × BlkT K L) × (ι → ℝ) ↦
      (∫⁻ x, ‖smoothPF b (fun x ↦ (⟨v x, hvK x⟩ : K))
        (fun x r ↦ Sx x (blockInv K L r)) ξ x‖ₑ ^ 2 ∂m) ^ (1 / 2 : ℝ) * g ξ.1.2 :=
    (measurable_l2 m (measurable_smoothPF b hv' hS')).mul
      (hg.comp (measurable_snd.comp measurable_fst))
  have hmp : MeasurePreserving (Prod.map (blockIso K L) (id : (ι → ℝ) → (ι → ℝ)))
      ((volume : Measure E).prod (volume : Measure (ι → ℝ)))
      (((volume : Measure K).prod (volume : Measure (BlkT K L))).prod
        (volume : Measure (ι → ℝ))) :=
    (measurePreserving_blockIso K L).prod (MeasurePreserving.id _)
  unfold supCost
  rw [show (volume : Measure ((K × BlkT K L) × (ι → ℝ))) =
    ((volume : Measure K).prod (volume : Measure (BlkT K L))).prod (volume : Measure (ι → ℝ)) from rfl,
    ← hmp.lintegral_comp hF]
  refine lintegral_congr fun ξ ↦ ?_
  simp only [Prod.map_fst, Prod.map_snd, id]
  congr 3
  funext x
  rw [smoothP_eq_smoothPF K L hb v hvK Sx ξ x]
  rfl

/-- **The fibred per-parameter cost**: on a base `𝔅` with `m(𝔅ᶜ) = 0`, offset in `K`
(`E_V`), and `Q ≤ g ∘ (E_P ⊕ E_W block)` with the fibre′ profile `hg2`. -/
theorem smoothFamFibre_le {Θ : Type} (K : Submodule ℝ E) (L : Submodule ℝ Kᗮ) (m : Measure X)
    [SFinite m] {b a ε : ℝ} (hb : 0 < b) (ha : 0 < a) (hε0 : 0 < ε) (hε1 : ε < 1)
    (c₁ : Θ → X → ℂ) (v : Θ → X → E) (Sx : Θ → X → E → ι → ℝ) (θ : Θ)
    (hvm : Measurable (v θ)) (hSx : Measurable fun w : X × E ↦ Sx θ w.1 w.2)
    {𝔅 : Set X} (h𝔅 : MeasurableSet 𝔅) (hm : m 𝔅ᶜ = 0)
    {C₁ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hc₁ : ∀ x ∈ 𝔅, ‖c₁ θ x‖ₑ ≤ C₁)
    (hvK : ∀ x ∈ 𝔅, v θ x ∈ K) {R Rs : ℝ} (hR0 : 0 ≤ R) (hRs0 : 0 ≤ Rs)
    (hR : ∀ x ∈ 𝔅, ‖v θ x‖ ≤ R) (hRs : ∀ x ∈ 𝔅, ∀ r q, |Sx θ x r q| ≤ Rs)
    {Q : E × (ι → ℝ) → ℝ≥0∞} {g : BlkT K L → ℝ≥0∞} (hgm : Measurable g)
    (hQ : ∀ ξ, Q ξ ≤ g (blockIso K L ξ.1).2) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    {c : EuclideanSpace ℝ (Fin (Module.finrank ℝ L))}
    (hg2 : ∀ t : BlkT K L, g t ^ 2 ≤ M * (closedBall c a).indicator
      (fun tP ↦ ENNReal.ofReal (fibreRad a (tP - c) ^ Module.finrank ℝ K)) t.fst) :
    supCost m (volume.prod volume) (smoothFamP b c₁ v Sx θ) Q ≤
      C₁ * (volume (closedBall (0 : E) b) *
        (ENNReal.ofReal ((b + R) ^ Module.finrank ℝ K) *
          ENNReal.ofReal (2 * Rs + 1) ^ Fintype.card ι * m univ * M *
          ENNReal.ofReal ((a / b) ^ (Module.finrank ℝ K +
              Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)))) /
            (√(1 - ε ^ 2) ^ (Module.finrank ℝ K +
              Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ L)))) *
              ε ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ)))))) ^
          (1 / 2 : ℝ)) := by
  classical
  have h𝔅ae : ∀ᵐ x ∂m, x ∈ 𝔅 := by
    rw [ae_iff]; simpa [Set.compl_def] using hm
  -- cut the data to `𝔅`
  let v' : X → E := 𝔅.indicator (v θ)
  let Sx' : X → E → ι → ℝ := fun x r ↦ if x ∈ 𝔅 then Sx θ x r else 0
  have hv'K : ∀ x, v' x ∈ K := fun x ↦ by
    by_cases hx : x ∈ 𝔅
    · simp only [v', Set.indicator_of_mem hx]; exact hvK x hx
    · simp only [v', Set.indicator_of_notMem hx]; exact K.zero_mem
  have hv'm : Measurable v' := hvm.indicator h𝔅
  have hSx'm : Measurable fun w : X × E ↦ Sx' w.1 w.2 :=
    Measurable.ite (h𝔅.preimage measurable_fst) hSx measurable_const
  have hR' : ∀ x, ‖v' x‖ ≤ R := fun x ↦ by
    by_cases hx : x ∈ 𝔅
    · simpa [v', hx] using hR x hx
    · simpa [v', hx] using hR0
  have hRs' : ∀ x r q, |Sx' x r q| ≤ Rs := fun x r q ↦ by
    by_cases hx : x ∈ 𝔅
    · simpa [Sx', hx] using hRs x hx r q
    · simpa [Sx', hx] using hRs0
  have hae : ∀ ξ, ∀ᵐ x ∂m, smoothFamP b c₁ v Sx θ ξ x = c₁ θ x * smoothP b v' Sx' ξ x := by
    intro ξ
    filter_upwards [h𝔅ae] with x hx
    simp [smoothFamP, smoothP, v', Sx', hx, Set.indicator_of_mem hx]
  rw [supCost_congr_ae m _ Q hae]
  have hc₁ae : ∀ᵐ x ∂m, ‖c₁ θ x‖ₑ ≤ C₁ := h𝔅ae.mono fun x hx ↦ hc₁ x hx
  refine (supCost_mul_le m _ (smoothP b v' Sx') Q (c₁ θ) hC₁ hc₁ae).trans ?_
  gcongr
  refine (supCost_mono m _ _ hQ).trans ?_
  rw [supCost_smoothP_block K L m hb.le hv'm hv'K hSx'm hgm]
  have hfib := smoothNodeSep_cost_fibre' (E₁ := K)
    (P := EuclideanSpace ℝ (Fin (Module.finrank ℝ L)))
    (W := EuclideanSpace ℝ (Fin (Module.finrank ℝ Lᗮ))) (ι := ι) m hb ha hε0 hε1
    (v := fun x ↦ (⟨v' x, hv'K x⟩ : K)) hv'm.subtype_mk
    (Sx := fun x r ↦ Sx' x (blockInv K L r))
    (hSx'm.comp (measurable_fst.prodMk
      ((continuous_blockInv K L).measurable.comp measurable_snd))) hR0
    (fun x ↦ by simpa using hR' x) (fun x r q ↦ hRs' x _ q)
    (Q := fun ξ ↦ g ξ.1.2) (hgm.comp (measurable_snd.comp measurable_fst)) hgm
    (fun ξ ↦ le_rfl) hM hg2
  rw [← volume_closedBall_eq_radBall K L hb.le] at hfib
  have h0 : volume (closedBall (0 : E) b) ≠ 0 := (measure_closedBall_pos _ _ hb).ne'
  have ht : volume (closedBall (0 : E) b) ≠ ⊤ := measure_closedBall_lt_top.ne
  calc _ = volume (closedBall (0 : E) b) * ((volume (closedBall (0 : E) b))⁻¹ *
        supCost m volume (smoothPF b (fun x ↦ (⟨v' x, hv'K x⟩ : K))
          (fun x r ↦ Sx' x (blockInv K L r))) (fun ξ ↦ g ξ.1.2)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by gcongr

end New.Strip34.Cover
