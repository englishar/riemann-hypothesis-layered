module

public import Strip.New.Strip.Cover.TubeGlue
public import Strip.New.Strip.Cover.SepBudgetV
public import Strip.New.Strip.Cover.SepFibre
public import Strip.New.Strip.Cover.TubeCA

set_option autoImplicit false

/-! # The `Y`-fibre

**`measure_slice_perp_le`**: if `L` maps into `K`, the slice `{‖L y + w‖ ≤ a}` only sees the
`K`-part of `w` in a ball of radius `fibreRad a (P_⊥ w)`, so
`μ{‖L y + w‖ ≤ a} ≤ 1[‖P_⊥ w‖ ≤ a]·(λ·fibreRad a (P_⊥ w)/R)^{dim V}·μ(linBall L' R)`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology

namespace New.Strip34.Cover

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]
  {W : Type} {W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [SeminormedAddCommGroup W']
  [NormedSpace ℝ W']

omit [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- `BorelSpace V` is explicit so callers can supply it up to defeq (Frobenius norm topology). -/
theorem measure_slice_perp_le (hV : BorelSpace V) (hμ : μ.IsAddHaarMeasure) (K : Submodule ℝ W) [K.HasOrthogonalProjection]
    (L : V →ₗ[ℝ] W) (hLK : ∀ y, L y ∈ K) (L' : V →ₗ[ℝ] W') {lam a R : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hcmp : ∀ y, ‖L' y‖ ≤ lam * ‖L y‖)
    (hB : μ (linBall L' R) ≠ ⊤) (w : W) :
    μ {y | ‖L y + w‖ ≤ a} ≤
      (if ‖(Kᗮ.orthogonalProjectionOnto w : W)‖ ≤ a then
        ENNReal.ofReal ((lam * fibreRad a (Kᗮ.orthogonalProjectionOnto w : W) / R) ^
          Module.finrank ℝ V) else 0) * μ (linBall L' R) := by
  haveI := hV; haveI := hμ
  set wK : W := (K.orthogonalProjectionOnto w : W)
  set wP : W := (Kᗮ.orthogonalProjectionOnto w : W)
  have hw : w = wK + wP := (K.starProjection_add_starProjection_orthogonal w).symm
  have hsq : ∀ y, ‖L y + w‖ ^ 2 = ‖L y + wK‖ ^ 2 + ‖wP‖ ^ 2 := by
    intro y
    have hmem : L y + wK ∈ K := K.add_mem (hLK y) (K.orthogonalProjectionOnto w).2
    have horth : inner ℝ (L y + wK) wP = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem (Kᗮ.orthogonalProjectionOnto w).2
    rw [hw, ← add_assoc, norm_add_sq_real, horth, mul_zero, add_zero]
  by_cases hP : ‖wP‖ ≤ a
  · rw [if_pos hP]
    set r := fibreRad a wP
    have hr0 : 0 ≤ r := fibreRad_nonneg a wP
    have hsub : ∀ ε > 0, {y | ‖L y + w‖ ≤ a} ⊆ {y | ‖L y + wK‖ ≤ r + ε} := by
      intro ε hε y hy
      simp only [Set.mem_setOf_eq] at hy ⊢
      have ha : 0 ≤ a := (norm_nonneg _).trans hy
      have h1 : ‖L y + wK‖ ^ 2 ≤ a ^ 2 - ‖wP‖ ^ 2 := by
        have := hsq y; nlinarith [norm_nonneg (L y + w)]
      have h2 : ‖L y + wK‖ ≤ r := by
        rw [show r = √(a ^ 2 - ‖wP‖ ^ 2) from rfl]
        exact Real.le_sqrt_of_sq_le h1
      linarith
    have hbd : ∀ ε > 0, μ {y | ‖L y + w‖ ≤ a} ≤
        ENNReal.ofReal ((lam * (r + ε) / R) ^ Module.finrank ℝ V) * μ (linBall L' R) :=
      fun ε hε ↦ (measure_mono (hsub ε hε)).trans
        (measure_affineSlice_le_centred μ L L' hlam (by linarith) hR hcmp wK)
    have hcont : Tendsto (fun ε : ℝ ↦
        ENNReal.ofReal ((lam * (r + ε) / R) ^ Module.finrank ℝ V) * μ (linBall L' R))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((lam * r / R) ^ Module.finrank ℝ V) * μ (linBall L' R))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hB)
      have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal ((lam * (r + ε) / R) ^ Module.finrank ℝ V) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa only [add_zero] using this
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun ε hε ↦ hbd ε hε)
  · rw [if_neg hP, zero_mul, nonpos_iff_eq_zero, ← measure_empty (μ := μ)]
    congr 1
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    by_contra h
    push_neg at h
    have := hsq y
    have h2 : ‖L y + w‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have : ‖wP‖ ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg ‖L y + wK‖]
    exact hP ((pow_le_pow_iff_left₀ (norm_nonneg _) ((norm_nonneg _).trans h) two_ne_zero).1 this)

end Abstract

section Concrete

open scoped Matrix.Norms.Frobenius ComplexOrder
open New.RealPlace Shape New.ShearHaar New.ShearPartition

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁}

/-- Left multiplication by `Q` as an `ℝ`-linear map. -/
def mulQ (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Matrix (Fin D.shape.ϱ) D.shape.κ ℂ →ₗ[ℝ] Matrix (Fin D.shape.ϱ) D.shape.κ ℂ where
  toFun Y := Q * Y
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' c M := by rw [RingHom.id_apply, Matrix.mul_smul]

lemma baseY_eq_linBall (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) {Rw : ℝ} (hRw : 0 ≤ Rw) :
    baseY (D := D) Q Rw = linBall (mulQ (D := D) Q) Rw := by
  ext Y
  show frobSq (Q * Y) ≤ Rw ^ 2 ↔ ‖Q * Y‖ ≤ Rw
  rw [frobSq_eq_norm_sq]
  exact pow_le_pow_iff_left₀ (norm_nonneg _) hRw two_ne_zero

/-- **Step 3b (concrete)**: the `Y`-fibre of the node condition against `baseY Q R_w`. -/
theorem volume_uNode_le (b : SliceBase D γ) (j : Fin (mC D + 1)) (x : Coord (n D))
    (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) {lam Rw : ℝ} (hlam : 0 < lam) (hRw : 0 < Rw)
    (hcmp : ∀ Y : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ, ‖Q * Y‖ ≤ lam * ‖CEk b x * Y‖)
    (hB : volume (baseY (D := D) Q Rw) ≠ ⊤) (ξ₁ : AhatE D) (a : ℝ) :
    volume {Y | ‖uNode b j x Y - ξ₁‖ ≤ a} ≤
      (if ‖((EV (CEk b x))ᗮ.orthogonalProjectionOnto (uNode b j x 0 - ξ₁) : AhatE D)‖ ≤ a then
        ENNReal.ofReal ((lam * √(nodes (mC D) j) * fibreRad a
          ((EV (CEk b x))ᗮ.orthogonalProjectionOnto (uNode b j x 0 - ξ₁) : AhatE D) / Rw) ^
            Module.finrank ℝ (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ)) else 0) *
        volume (baseY (D := D) Q Rw) := by
  set C := CEk b x
  set s : ℝ := (√(nodes (mC D) j))⁻¹
  have hx : 0 < √(nodes (mC D) j) := Real.sqrt_pos.2 (nodes_pos j)
  set Lm : Matrix (Fin D.shape.ϱ) D.shape.κ ℂ →ₗ[ℝ] AhatE D := s • (frobL D ∘ₗ colK D ∘ₗ mulC C)
  have hLK : ∀ Y, Lm Y ∈ EV C := fun Y ↦ (EV C).smul_mem s ⟨Y, rfl⟩
  have hsplit : ∀ Y, uNode b j x Y - ξ₁ = Lm Y + (uNode b j x 0 - ξ₁) := by
    intro Y
    simp only [uNode, Lm, C, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, mulC,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, zero_add, map_add,
      smul_add]
    abel
  have hnorm : ∀ Y, ‖Lm Y‖ = s * ‖C * Y‖ := by
    intro Y
    have h1 : ‖frobL D (colK D (C * Y))‖ = ‖C * Y‖ := by
      have h := norm_frobL_sq (D := D) (colK D (C * Y))
      rw [frobSq_colK, frobSq_eq_norm_sq] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
    show ‖s • frobL D (colK D (C * Y))‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le), h1]
  have hcmp' : ∀ Y, ‖mulQ (D := D) Q Y‖ ≤ (lam * √(nodes (mC D) j)) * ‖Lm Y‖ := by
    intro Y
    rw [hnorm, show lam * √(nodes (mC D) j) * (s * ‖C * Y‖) = lam * ‖C * Y‖ by
      rw [mul_assoc, ← mul_assoc (√(nodes (mC D) j)) s, mul_inv_cancel₀ hx.ne', one_mul]]
    exact hcmp Y
  have e : {Y | ‖uNode b j x Y - ξ₁‖ ≤ a} = {Y | ‖Lm Y + (uNode b j x 0 - ξ₁)‖ ≤ a} := by
    ext Y; rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hsplit Y]
  rw [e, baseY_eq_linBall Q hRw.le]
  rw [baseY_eq_linBall Q hRw.le] at hB
  have key := measure_slice_perp_le (V := Matrix (Fin D.shape.ϱ) D.shape.κ ℂ) (W := AhatE D)
    (volume : Measure (Matrix (Fin D.shape.ϱ) D.shape.κ ℂ)) (by exact Pi.borelSpace)
    (by rw [New.volume_matrix_eq_pi]
        exact (inferInstance : (volume : Measure (Fin D.shape.ϱ → D.shape.κ → ℂ)).IsAddHaarMeasure))
    (EV C) Lm hLK (mulQ Q) (lam := lam * √(nodes (mC D) j))
    (by positivity) hRw hcmp' hB (uNode b j x 0 - ξ₁) (a := a)
  exact key

open Matrix in
/-- **Loewner, general constant**: `QᴴQ ≤ c·CᴴC` gives `|Qb|² ≤ c|Cb|²`. -/
lemma nsq_le_of_loewner_c {m r k : Type*} [Fintype m] [Fintype r] [Fintype k]
    (C : Matrix m r ℂ) (Q : Matrix k r ℂ) (c : ℝ)
    (hLo : (((c : ℂ)) • (Cᴴ * C) - Qᴴ * Q).PosSemidef) (b : r → ℂ) :
    nsq (Q *ᵥ b) ≤ c * nsq (C *ᵥ b) := by
  have h := hLo.dotProduct_mulVec_nonneg b
  have hs : ((c : ℂ) • (Cᴴ * C)) *ᵥ b = (c : ℂ) • ((Cᴴ * C) *ᵥ b) := by
    ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [sub_mulVec, hs, dotProduct_sub, dotProduct_smul, dotProduct_mulVec_self,
    dotProduct_mulVec_self, ← nsq_eq, ← nsq_eq, smul_eq_mul] at h
  have h' : (0 : ℂ) ≤ ((c * nsq (C *ᵥ b) - nsq (Q *ᵥ b) : ℝ) : ℂ) := by push_cast; exact h
  have := Complex.zero_le_real.1 h'
  linarith

open Matrix in
/-- **The fine comparison** `‖Q N‖ ≤ √(1 + 1/(ϱκ))·‖C_x N‖` on the piece (from `ofK_fine`). -/
lemma frob_Q_mul_le_CEk_fine (B : SliceBase D γ) {ρ' : ℝ} (hρ : 1 ≤ ρ') (hρρ : ρ' ≤ ρ D)
    (hϱ : 1 ≤ D.shape.ϱ) (k : ClassIdx B) (i : (CellInputP.ofK B hρ hρρ hϱ).J k)
    {x : Coord (n D)} (hx : x ∈ (CellInputP.ofK B hρ hρρ hϱ).piece k i) {l : Type*} [Fintype l]
    (N : Matrix (Fin D.shape.ϱ) l ℂ) :
    ‖(CellInputP.ofK B hρ hρρ hϱ).Q k i * N‖ ≤
      √(1 + 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ)) * ‖CEk B x * N‖ := by
  set η : ℝ := 1 + 1 / ((D.shape.ϱ : ℝ) * Fintype.card D.shape.κ)
  have hη : 0 ≤ η := by positivity
  have h := CellInputP.ofK_fine B hρ hρρ hϱ k i x hx
  rw [Matrix.le_iff] at h
  have hLo : (((η : ℂ)) • ((CEk B x)ᴴ * CEk B x) -
      ((CellInputP.ofK B hρ hρρ hϱ).Q k i)ᴴ * (CellInputP.ofK B hρ hρρ hϱ).Q k i).PosSemidef := h
  have hf : frobSq ((CellInputP.ofK B hρ hρρ hϱ).Q k i * N) ≤ η * frobSq (CEk B x * N) := by
    rw [frobSq_cols', frobSq_cols', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [col_mul', col_mul']
    exact nsq_le_of_loewner_c _ _ η hLo _
  rw [frobSq_eq_norm_sq, frobSq_eq_norm_sq] at hf
  have h2 : (√η * ‖CEk B x * N‖) ^ 2 = η * ‖CEk B x * N‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hη]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2 ▸ hf)

end Concrete

end New.Strip34.Cover
