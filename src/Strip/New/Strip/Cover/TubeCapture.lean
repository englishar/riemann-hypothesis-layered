module

public import Strip.New.Strip.BallVolume
public import Strip.New.Strip.Cover.CellInputConcrete
public import Strip.New.Strip.Cover.TubeSigma
public import Strip.New.Strip.Cover.CellDet
public import Strip.New.Strip.Cover.LiftPiece

set_option autoImplicit false

/-! # The `tube` capture for the class regions `cellRegionSP`

xi's capture argument (Thm 4.3̂) at `sliceShearK`, in the `k₀`-frame. For `z` in the widened
region of the class `((k, i), σ)` (some `Λ` in the piece with `q(Λ) ≤ R₁²`, and the recentred chart
`S′(z, Λ)` within `R_ω` plus one cube of `σ`):
* `frobSq_Q_canonY_le`: `|Q 𝒴(k₀z)|² ≤ 8R₁²` (`Q = Q_{k,i}`; the C-split and the Loewner bound);
* `eNorm'_chartS_sub_le`: `|chartS_Q(k₀z) − σ| ≤ R_c + R_ω + ϱ` (`recentre_le`, the cube, `|w| ≤ R_ω`);
* **`cellRegionSP_capture`**: `k₀z ∈ levelTubeσ univ 1 Q σ₀ R_cap`, with `α₀ = Q` (as a unit),
  `β = 1`, `σ₀ = skewOf σ` and `R_cap = √(8R₁² + √2(R_c + R_ω + ϱ))`;
* **`tube_of_capture`**: the `tube` field of `ofCellPreT2D` from a capture `Ω ⊆ Kt` and
  `(t x)⁻¹ ∈ B_f` on `𝔅`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace New.Strip34.Cover
open New.RealPlace Shape New.ShearHaar New.ShearPartition New.BesselSystem

/-! ### Generic pieces -/

section Generic

open Matrix.Norms.L2Operator

/-- `skewCoords` inverts `skewOf`. -/
lemma skewCoords_skewOf {r : ℕ} (y : Fin r × Fin r → ℝ) : skewCoords (skewOf y) = y := by
  funext p
  obtain ⟨i, j⟩ := p
  unfold skewCoords skewOf
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp
  · simp [h.not_gt, h.ne']

/-- On skew-Hermitian matrices, the operator norm is at most `√2·|skewCoords|`. -/
lemma l2_norm_le_of_skew {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} (hM : Mᴴ = -M) :
    ‖M‖ ≤ √2 * eNorm' (skewCoords M) := by
  set y := skewCoords M
  have hMy : M = skewOf y := (skewOf_skewCoords hM).symm
  refine (New.BallVolume.opNorm_le_sqrt_sum M).trans ?_
  have h1 : ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ 2 * ∑ q, y q ^ 2 := by
    have e : ∀ i j, ‖M i j‖ ^ 2 = Complex.normSq (skewOf y i j) := fun i j ↦ by
      rw [hMy, Complex.sq_norm]
    simp_rw [e]
    calc ∑ i, ∑ j, Complex.normSq (skewOf y i j) ≤ ∑ i, ∑ j, (y (i, j) ^ 2 + y (j, i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (normSq_skewOf_le y i j).2
      _ = 2 * ∑ q, y q ^ 2 := by
          simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
          rw [Finset.sum_comm (f := fun i j => y (j, i) ^ 2)]
          ring
  rw [← eNorm'_sq] at h1
  rw [show √2 * eNorm' y = √(2 * eNorm' y ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (eNorm'_nonneg _)]]
  exact Real.sqrt_le_sqrt h1

/-- **The `tube` field from a capture.** If every point of `Ω` lies in `Kt` and `(t x)⁻¹ ∈ B_f` on
`𝔅`, then `t x · z ∈ Ω ⇒ z ∈ B_f·K_t` for a.e. `x ∈ 𝔅`. -/
theorem tube_of_capture {X G : Type*} [MeasurableSpace X] [Group G] {μ : Measure X} {𝔅 : Set X}
    (h𝔅 : MeasurableSet 𝔅) (t : X → G) {Ω Bf Kt : Set G} (hΩ : Ω ⊆ Kt)
    (hBf : ∀ x ∈ 𝔅, (t x)⁻¹ ∈ Bf) :
    ∀ᵐ x ∂μ.restrict 𝔅, ∀ z, t x * z ∈ Ω → z ∈ Set.image2 (· * ·) Bf Kt :=
  ae_restrict_of_forall_mem h𝔅 fun x hx z hz ↦
    ⟨(t x)⁻¹, hBf x hx, t x * z, hΩ hz, by simp⟩

end Generic

/-! ### The capture at `sliceShearK` -/

section Capture

variable {P : Parameters} {D : Data P} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}
  {hρ : 1 ≤ ρ'} {hρρ : ρ' ≤ ρ D}

/-- **`|Q𝒴(k₀z)|²_F ≤ 8R₁²`** on the support, for any `Q` with `QᴴQ ≤ 2C_E(Λ)ᴴC_E(Λ)`. -/
theorem frobSq_Q_canonY_le (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (x : Coord (n D))
    (hLo : ((2 : ℂ) • ((CEk b x)ᴴ * CEk b x) - Qᴴ * Q).PosSemidef)
    (z : D.shape.G₁) (hq : shearQ (AK b z) x ≤ R1 D ^ 2) :
    frobSq (Q * canonY (b.k₀ * z)) ≤ 8 * R1 D ^ 2 := by
  have hC := isUnit_CEk b x
  have hLY : (lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z) =
      CEk b x * canonY (b.k₀ * z) + Kk b x := by
    rw [hatY, Matrix.mul_add, CEk, Kk]; simp only [Matrix.mul_assoc]
  set C := CEk b x
  set Y := canonY (b.k₀ * z)
  set A := Ak b x
  have hsplit := shearQ_AK_eq b z x
  have hH0 := frobSq_nonneg' ((lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z))
  have hZ0 := frobSq_nonneg' ((lam x)⁻¹ * realFrameGram (gramSection b.Z))
  have hcc : cplus C * C = 1 := by
    rw [cplus, Matrix.mul_assoc, nonsing_inv_mul _ hC]
  have hYA : cplus C * ((lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z)) = Y + A := by
    rw [hLY, Matrix.mul_add, ← Matrix.mul_assoc, hcc, Matrix.one_mul]
    exact congrArg (Y + ·) (Ak_eq b x).symm
  have b1 : frobSq (Q * (Y + A)) ≤ 2 * R1 D ^ 2 := by
    have := frobSq_loewner_le C Q hLo (Y + A)
    have h2 := frobSq_proj_le C hC ((lam x)⁻¹ * hatY (gramSection b.Z) (b.k₀ * z))
    rw [hYA] at h2
    linarith
  have b2 : frobSq (Q * A) ≤ 2 * R1 D ^ 2 := by
    have := frobSq_loewner_le C Q hLo A
    have h2 := frobSq_proj_le C hC (Kk b x)
    have h3 := frobSq_Kk_le b x
    rw [← Ak_eq] at h2
    linarith
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin D.shape.ϱ) (n := D.shape.κ) (α := ℂ)
  have hu : ‖Q * (Y + A)‖ ^ 2 ≤ 2 * R1 D ^ 2 := by rw [frob_norm_sq]; exact b1
  have hv : ‖Q * A‖ ^ 2 ≤ 2 * R1 D ^ 2 := by rw [frob_norm_sq]; exact b2
  have hQY : ‖Q * Y‖ ≤ ‖Q * (Y + A)‖ + ‖Q * A‖ := by
    have : Q * Y = Q * (Y + A) - Q * A := by rw [Matrix.mul_add]; abel
    rw [this]; exact norm_sub_le _ _
  have h0 := norm_nonneg (Q * Y)
  rw [← frob_norm_sq]
  nlinarith [sq_nonneg (‖Q * (Y + A)‖ - ‖Q * A‖), norm_nonneg (Q * (Y + A)), norm_nonneg (Q * A)]

lemma eNorm'_add_le {ι : Type} [Fintype ι] (u v : ι → ℝ) : eNorm' (u + v) ≤ eNorm' u + eNorm' v := by
  unfold eNorm'; rw [WithLp.toLp_add]; exact norm_add_le _ _

/-- **The chart lies near `σ`**: `|chartS_Q(k₀z) − σ| ≤ R_c + R_ω + ϱ` on the class region. -/
theorem eNorm'_chartS_sub_le (c : CellInputP (sliceShearK b hρ hρρ)) (i : CellClassIdxP c)
    {z : D.shape.G₁} {x : Coord (n D)} (hx : x ∈ c.pc i.1)
    (hq : shearQ ((sliceShearK b hρ hρρ).A z) x ≤ R1 D ^ 2) {w : CellIdx D → ℝ}
    (hw : eNorm' w ≤ Romega D)
    (hσ : ∀ q, |c.S i.1 z x q - w q - ofInt (i.2 : CellIdx D → ℤ) q| < 1) :
    eNorm' (chartS D (c.Q i.1.1 i.1.2) (b.k₀ * z) - ofInt (i.2 : CellIdx D → ℤ)) ≤
      Rc D + Romega D + D.shape.ϱ := by
  have h1 := c.recentre_le i.1.1 i.1.2 x hx z hq
  set S := c.S i.1 z x
  set T := chartS D (c.Q i.1.1 i.1.2) (b.k₀ * z)
  set σ := ofInt (i.2 : CellIdx D → ℤ)
  have h1' : eNorm' (T - S) ≤ Rc D := by
    rw [← eNorm'_neg, neg_sub]; exact h1
  have h2 : eNorm' (S - w - σ) ≤ D.shape.ϱ := by
    have hsq : eNorm' (S - w - σ) ^ 2 ≤ (D.shape.ϱ : ℝ) ^ 2 := by
      rw [eNorm'_sq]
      calc ∑ q, (S - w - σ) q ^ 2 ≤ ∑ _q : CellIdx D, (1 : ℝ) :=
            Finset.sum_le_sum fun q _ ↦ by
              have := hσ q
              simp only [Pi.sub_apply] at this ⊢
              rw [← sq_abs]; nlinarith [abs_nonneg (S q - w q - σ q)]
        _ = (D.shape.ϱ : ℝ) ^ 2 := by simp [CellIdx]; ring
    exact (pow_le_pow_iff_left₀ (eNorm'_nonneg _) (by positivity) two_ne_zero).1 hsq
  have e : T - σ = (T - S) + ((S - w - σ) + w) := by abel
  rw [e]
  refine (eNorm'_add_le _ _).trans ?_
  have := eNorm'_add_le (S - w - σ) w
  linarith

variable (D) in
/-- The capture radius `R_cap = √(8R₁² + √2(R_c + R_ω + ϱ))`. -/
def Rcap : ℝ := √(8 * R1 D ^ 2 + √2 * (Rc D + Romega D + D.shape.ϱ))

/-- The piece chart `Q_{k,i}` is invertible (`Q² = P_{Λj}`, `Λj ∈` piece). -/
lemma CellInputP.isUnit_det_Q {s : SliceShear D ρ' b} (c : CellInputP s) (p : PieceIdx c) :
    IsUnit (c.Q p.1 p.2).det := by
  have h := c.isUnit_CE p.1 p.2 _ (c.Λj_mem p.1 p.2)
  rw [← c.Q_mul_self, det_mul] at h
  exact isUnit_of_mul_isUnit_left h

/-- The piece chart as a unit, `α₀ = Q_{k,i}`. -/
def CellInputP.Qgl {s : SliceShear D ρ' b} (c : CellInputP s) (p : PieceIdx c) :
    GL (Fin D.shape.ϱ) ℂ :=
  nonsingInvUnit _ (c.isUnit_det_Q p)

open Matrix.Norms.L2Operator in
/-- **The capture**: on the widened class region of `((k, i), σ)`,
`k₀z ∈ levelTubeσ univ 1 Q_{k,i} (skewOf σ) R_cap` (`β = 1`, `α₀ = Q_{k,i} = P_{Λj}^{1/2}`). -/
theorem cellRegionSP_capture (c : CellInputP (sliceShearK b hρ hρρ))
    (hCE : ∀ x, c.CE x = CEk b x) (i : CellClassIdxP c) {z : D.shape.G₁}
    (hz : z ∈ cellRegionSP c i) :
    b.k₀ * z ∈ levelTubeσ Set.univ 1 (c.Qgl i.1) (skewOf (ofInt (i.2 : CellIdx D → ℤ)))
      (Rcap D) := by
  obtain ⟨x, hx, hq, w, hw, hσ⟩ := hz
  refine ⟨Set.mem_univ _, ?_⟩
  rw [Set.mem_ofPred_eq, leviElement_one, inv_one, one_mul]
  have hQ : ((c.Qgl i.1 : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) =
      c.Q i.1.1 i.1.2 := rfl
  set Q := c.Q i.1.1 i.1.2
  have hLo := c.loewner i.1.1 i.1.2 x hx
  rw [hCE] at hLo
  have hR1 := R1_nonneg D
  have hRc : 0 ≤ Rc D := by unfold Rc; positivity
  have hRw : 0 ≤ Romega D := (eNorm'_nonneg _).trans hw
  have hpos : 0 ≤ √2 * (Rc D + Romega D + D.shape.ϱ) := by positivity
  constructor
  · rw [hQ]
    refine (New.BallVolume.opNorm_le_sqrt_sum _).trans ?_
    unfold Rcap
    refine Real.sqrt_le_sqrt ?_
    have := frobSq_Q_canonY_le Q x hLo z hq
    unfold frobSq at this
    linarith
  · rw [hQ]
    have hskew : (Q * canonS (b.k₀ * z) * Qᴴ - skewOf (ofInt (i.2 : CellIdx D → ℤ)))ᴴ =
        -(Q * canonS (b.k₀ * z) * Qᴴ - skewOf (ofInt (i.2 : CellIdx D → ℤ))) := by
      rw [conjTranspose_sub, skew_conj_canonS, skewOf_conjTranspose]; abel
    refine (l2_norm_le_of_skew hskew).trans ?_
    rw [skewCoords_sub, skewCoords_skewOf]
    have h2 := eNorm'_chartS_sub_le c i hx hq hw hσ
    unfold Rcap
    rw [Real.sq_sqrt (by positivity)]
    have : √2 * eNorm' (chartS D Q (b.k₀ * z) - ofInt (i.2 : CellIdx D → ℤ)) ≤
        √2 * (Rc D + Romega D + D.shape.ϱ) :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    have hc : skewCoords (Q * canonS (b.k₀ * z) * Qᴴ) = chartS D Q (b.k₀ * z) := rfl
    rw [hc]
    nlinarith [sq_nonneg (R1 D)]

end Capture

end New.Strip34.Cover
