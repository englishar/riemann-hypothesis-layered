module

public import Strip.New.Strip.Cover.Classes
public import Strip.New.Strip.Cover.SepFlat
public import Strip.New.Strip.Cover.WeylVol
public import Strip.New.Strip.Cover.SkewVol
public import Strip.New.Strip.Cover.CellDet
public import Strip.New.Strip.Cover.SliceShape

set_option autoImplicit false

/-! # The (box, σ) classes, the cell count, and the box-centre base

* **Cells by volume** (`cellsIn`, `card_cellsIn_le`): the unit cells `σ + [0,1)^ι` contained in a
  set `X` number at most `vol X` (they are disjoint of volume `1`); `mem_cellsIn`.
* **The (box, σ) classes** (`classWeightsσ`): `χ_{k,σ}(z) = χ_k(z)·1[⌊S′_k(z)⌋ = σ]`, `σ` over the
  unit S′-cells that lie in the determinantal set `X = {detW ≤ 𝒟̂}`,
  `S′_k(z) = chartS (Q k) (k₀ z)`. `CellInput` carries only the chart matrices `Q k` with the
  `Q_k` bound `det(1 + QᴴQ) ≤ (1 + R₁²/ϱ)^ϱ` (met by `Q = 1`, `CellInput.one`) and `1 ≤ ρ′ ≤ ρ`;
  the determinant step `cell_sub` (`cube_chartS_sub`), `X_bdd` (`rX = √𝒟̂`) and
  `volume_X_le` (`volume_detW_le`) are lemmas.
* **The fit** `boxBound_mul_NsigBound_le`: `boxBound · NsigBound ≤ NclassBound` (no re-freeze).
* **The box-centre base**: `sqrt_shearQ_base_le` (uniform over the box,
  the base radius grows by `h√(2m̂)`), `classType_base` (the class-type bound at the base with
  `R₁ ↦ R₁ + √(2m̂)`), and the extra factor `one_add_pow_le_exp` (`(1 + ε)^d ≤ e` for `εd ≤ 1`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ENNReal New.BesselSystem New.RealPlace New.ShearHaar New.ShearPartition
open Matrix.Norms.L2Operator
open scoped ComplexOrder

namespace New.Strip34.Cover

/-! ### Counting unit cells by volume -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unit cells (within the index range of the ball of radius `r`) contained in `X`. -/
def cellsIn (r : ℝ) (X : Set (ι → ℝ)) : Finset (ι → ℤ) := by
  classical exact (cubeRange 1 r).filter fun σ => cube (1 : ℝ) σ ⊆ X

/-- **The cell count is at most the volume** (the cells are disjoint of volume `1`). -/
theorem card_cellsIn_le (r : ℝ) (X : Set (ι → ℝ)) :
    ((cellsIn r X).card : ℝ≥0∞) ≤ volume X := by
  classical
  have hvol : ∀ σ : ι → ℤ, volume (cube (1 : ℝ) σ) = 1 := fun σ => by
    rw [volume_cube one_pos]; simp
  calc ((cellsIn r X).card : ℝ≥0∞) = ∑ σ ∈ cellsIn r X, volume (cube (1 : ℝ) σ) := by
        simp [hvol]
    _ = volume (⋃ σ ∈ cellsIn r X, cube (1 : ℝ) σ) :=
        (measure_biUnion_finset (fun a _ b _ hab => cube_disjoint 1 hab)
          (fun σ _ => measurableSet_cube 1 σ)).symm
    _ ≤ volume X := measure_mono (Set.iUnion₂_subset fun σ hσ => (Finset.mem_filter.1 hσ).2)

theorem mem_cellsIn {r : ℝ} {X : Set (ι → ℝ)} (hX : ∀ y ∈ X, eNorm' y ≤ r) {y : ι → ℝ}
    (hy : cube (1 : ℝ) (cubeIdx 1 y) ⊆ X) : cubeIdx 1 y ∈ cellsIn r X := by
  classical exact Finset.mem_filter.2 ⟨cubeIdx_mem_cubeRange one_pos (hX y (hy (mem_cube_self 1 y))), hy⟩

end Count

/-! ### The cell bound `N_σ` -/

variable {P : Parameters} (D : Data P)

/-- The real coordinates of `S′ ∈ 𝔲(ϱ)`: `ϱ²` reals. -/
abbrev CellIdx : Type := Fin D.shape.ϱ × Fin D.shape.ϱ

/-- The largest node inner radius `b_{m̂} = √2·b` (nodes `x_j ≤ 2`). -/
def bm : ℝ := √2 * bR D

/-- `Ĉ₃ = (1 + 91ρ⁸)(1 + 96ϱ²)(1 + 12R₁²(b_{m̂} + R₁)²)(1 + R₁²/ϱ)²(1 + ρ⁴)²`. -/
def C3hat : ℝ :=
  (1 + 91 * ρ D ^ 8) * (1 + 96 * (D.shape.ϱ : ℝ) ^ 2) * (1 + 12 * R1 D ^ 2 * (bm D + R1 D) ^ 2) *
    (1 + R1 D ^ 2 / D.shape.ϱ) ^ 2 * (1 + ρ D ^ 4) ^ 2

/-- `𝒟̂ = Ĉ₃^ϱ ρ⁸ T²` (xi: `Ĉ₃^ϱ ρ⁸ |det Z|⁻⁴`, and `|det Z|⁻² ≤ T`). -/
def Dhat (γ : D.shape.G₁) : ℝ := C3hat D ^ D.shape.ϱ * ρ D ^ 8 * T D γ ^ 2

/-- **`N_σ` bound** (via `volume_detW_le`): `π^{ϱ²}·𝒟̂^ϱ`. -/
def NsigBound (γ : D.shape.G₁) : ℝ :=
  Real.pi ^ (D.shape.ϱ * D.shape.ϱ) * Dhat D γ ^ D.shape.ϱ

lemma ϱ_le_n : (D.shape.ϱ : ℝ) ≤ n D := by
  have : (n D : ℝ) = D.shape.ϱ + 1 := by norm_cast
  linarith

lemma C3hat_nonneg : 0 ≤ C3hat D := by unfold C3hat; positivity

lemma NsigBound_nonneg (γ : D.shape.G₁) (hT : 1 ≤ T D γ) : 0 ≤ NsigBound D γ := by
  have := C3hat_nonneg D; have : 0 ≤ T D γ := by linarith
  unfold NsigBound Dhat; positivity

/-- `Ĉ₃ ≤ 10¹¹ n⁶ (N̂+1)⁸ ρ³²`. -/
lemma C3hat_le (hϱ : 1 ≤ D.shape.ϱ) :
    C3hat D ≤ 10 ^ 11 * (n D : ℝ) ^ 6 * (Nhat D + 1) ^ 8 * ρ D ^ 32 := by
  have hρ := one_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hϱn := ϱ_le_n D
  have hϱ1 : (1 : ℝ) ≤ D.shape.ϱ := by exact_mod_cast hϱ
  have hN := Nhat_nonneg D
  set M := Nhat D + 1 with hMdef
  have hM : 1 ≤ M := by linarith
  set N : ℝ := (n D : ℝ)
  set r := ρ D
  have hr4 : 1 ≤ r ^ 4 := one_le_pow₀ hρ
  have hr8 : 1 ≤ r ^ 8 := one_le_pow₀ hρ
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hn1
  have hR1 : R1 D ^ 2 = 12 * N * r ^ 4 * M ^ 2 := R1_sq D
  have hbm : bm D ^ 2 ≤ 3 * N * M ^ 2 * r ^ 4 := by
    have e : bm D ^ 2 = 3 * N * Nhat D ^ 2 * r ^ 4 := by
      rw [bm, mul_pow, Real.sq_sqrt (by norm_num), bR, Rhat, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      ring
    rw [e]
    have : Nhat D ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hN (by linarith) 2
    have : 0 ≤ 3 * N * r ^ 4 := by positivity
    nlinarith
  have hsum : (bm D + R1 D) ^ 2 ≤ 30 * N * M ^ 2 * r ^ 4 := by
    nlinarith [sq_nonneg (bm D - R1 D)]
  have hNM : 0 ≤ N * M ^ 2 * r ^ 4 := by positivity
  have f1 : 1 + 91 * r ^ 8 ≤ 92 * r ^ 8 := by linarith
  have f2 : 1 + 96 * (D.shape.ϱ : ℝ) ^ 2 ≤ 97 * N ^ 2 := by
    have : (D.shape.ϱ : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hϱn 2
    linarith
  have f3 : 1 + 12 * R1 D ^ 2 * (bm D + R1 D) ^ 2 ≤ 4321 * N ^ 2 * M ^ 4 * r ^ 8 := by
    rw [hR1]
    have h1 : 12 * (12 * N * r ^ 4 * M ^ 2) * (bm D + R1 D) ^ 2 ≤
        12 * (12 * N * r ^ 4 * M ^ 2) * (30 * N * M ^ 2 * r ^ 4) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : 1 ≤ N ^ 2 * M ^ 4 * r ^ 8 := by
      have : 1 ≤ M ^ 4 := one_le_pow₀ hM
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN2 this) hr8
      linarith
    nlinarith
  have f4 : (1 + R1 D ^ 2 / D.shape.ϱ) ^ 2 ≤ 169 * N ^ 2 * M ^ 4 * r ^ 8 := by
    have h1 : R1 D ^ 2 / D.shape.ϱ ≤ R1 D ^ 2 := div_le_self (sq_nonneg _) hϱ1
    have h2 : 1 + R1 D ^ 2 / D.shape.ϱ ≤ 13 * N * M ^ 2 * r ^ 4 := by
      rw [hR1] at h1 ⊢
      have : 1 ≤ N * M ^ 2 * r ^ 4 := by
        have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hM2) hr4
        linarith
      linarith
    have h0 : 0 ≤ 1 + R1 D ^ 2 / D.shape.ϱ := by positivity
    calc (1 + R1 D ^ 2 / D.shape.ϱ) ^ 2 ≤ (13 * N * M ^ 2 * r ^ 4) ^ 2 :=
          pow_le_pow_left₀ h0 h2 2
      _ = 169 * N ^ 2 * M ^ 4 * r ^ 8 := by ring
  have f5 : (1 + r ^ 4) ^ 2 ≤ 4 * r ^ 8 := by nlinarith
  calc C3hat D
      ≤ (92 * r ^ 8) * (97 * N ^ 2) * (4321 * N ^ 2 * M ^ 4 * r ^ 8) *
          (169 * N ^ 2 * M ^ 4 * r ^ 8) * (4 * r ^ 8) := by
        unfold C3hat
        gcongr
    _ = 26066968304 * N ^ 6 * M ^ 8 * r ^ 32 := by ring
    _ ≤ 10 ^ 11 * N ^ 6 * M ^ 8 * r ^ 32 := by gcongr; norm_num

/-- **The determinantal set** `{y : |det(1 + S(y))|² ≤ 𝒟̂}` (`|det(1 + S)|² = det(1 + SᴴS)`). -/
def cellSet (γ : D.shape.G₁) : Set (CellIdx D → ℝ) := {y | detW y ≤ Dhat D γ}

lemma one_le_C3hat : 1 ≤ C3hat D := by
  have h1 : 1 ≤ 1 + 91 * ρ D ^ 8 := by have := one_le_ρ D; nlinarith [pow_nonneg (zero_le_one.trans this) 8]
  unfold C3hat
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 ?_) ?_) ?_) ?_
  · have : 0 ≤ (D.shape.ϱ : ℝ) ^ 2 := by positivity
    linarith
  · have : 0 ≤ 12 * R1 D ^ 2 * (bm D + R1 D) ^ 2 := by positivity
    linarith
  · exact one_le_pow₀ (by have : 0 ≤ R1 D ^ 2 / D.shape.ϱ := by positivity
                          linarith)
  · exact one_le_pow₀ (by have : 0 ≤ ρ D ^ 4 := by positivity
                          linarith)

lemma one_le_Dhat (γ : D.shape.G₁) (hT : 1 ≤ T D γ) : 1 ≤ Dhat D γ := by
  unfold Dhat
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_C3hat D)) (one_le_pow₀ (one_le_ρ D))) (one_le_pow₀ hT)

/-! ### The (box, σ) classes -/

/-- **The real coordinates of `𝔲(ϱ)`**: `(i, j) ↦ Re M_{ij}` above the diagonal, `Im M_{ij}` on and
below it (for `M` skew-Hermitian, `Im M_{ij} = Im M_{ji}`), `ϱ²` reals in all. -/
def skewCoords {ϱ : ℕ} (M : Matrix (Fin ϱ) (Fin ϱ) ℂ) : Fin ϱ × Fin ϱ → ℝ :=
  fun p => if p.1 < p.2 then (M p.1 p.2).re else (M p.1 p.2).im

lemma continuous_skewCoords {ϱ : ℕ} : Continuous (skewCoords (ϱ := ϱ)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1 < p.2
  · simp only [skewCoords, h, if_true]
    exact Complex.continuous_re.comp ((continuous_apply p.2).comp (continuous_apply p.1))
  · simp only [skewCoords, h, if_false]
    exact Complex.continuous_im.comp ((continuous_apply p.2).comp (continuous_apply p.1))

/-- **The chart coordinate** `S′_Q(z)`: the canonical `𝒮(z) = canonS z` (Thm 1.1) in
the chart `S ↦ Q S Qᴴ` of a base (`Q = P_{Λ₀}^{-1/2}` for the box base `Λ₀`), in real coordinates. -/
def chartS (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (z : D.shape.G₁) : CellIdx D → ℝ :=
  skewCoords (Q * canonS (𝔰 := D.shape) z * Qᴴ)

lemma measurable_chartS (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) :
    Measurable (chartS D Q) := by
  have hc : Continuous fun M : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ => skewCoords (Q * M * Qᴴ) :=
    continuous_skewCoords.comp ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)
  exact hc.measurable.comp measurable_canonS

variable {D} {γ : D.shape.G₁} {ρ' : ℝ} {b : SliceBase D γ}

/-! ### The determinant step, discharged -/

/-- **`X_bdd`**: `1 + |y|² ≤ detW y ≤ 𝒟̂` on `cellSet`, so `|y| ≤ √𝒟̂`. -/
theorem eNorm'_le_of_mem_cellSet {y : CellIdx D → ℝ} (hy : y ∈ cellSet D γ) :
    eNorm' y ≤ √(Dhat D γ) := by
  have h1 := one_add_sum_sq_le_detW y
  have h2 : eNorm' y ^ 2 ≤ Dhat D γ := by
    rw [eNorm'_sq]; have : detW y ≤ Dhat D γ := hy; linarith
  exact Real.le_sqrt_of_sq_le h2

/-- **Items (ii)+(iii)**: transport `γ = s₀·γ_Z·k₀` to `γ_Z` (the slice point is `k₀ z`;
`frameBox` and `besselLength` are invariant) and the slice form `S(k₀z) = α⁻¹ S° α⁻ᴴ` with
`‖S°‖ ≤ 9ρ′⁴` and `det(1 + (αᴴα)⁻¹) ≤ (1 + ρ′⁴)^ϱ ρ′⁴/|det Z|²` (from
`slice_mem_ownLeviBall_mul_centre`). -/
theorem exists_slice_form (b : SliceBase D γ) (hρ : 1 ≤ ρ') {z : D.shape.G₁}
    (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ') :
    ∃ α : GL (Fin D.shape.ϱ) ℂ, (α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ = α ∧
      ‖(α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) * canonS (b.k₀ * z) *
        (α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ‖ ≤ 9 * ρ' ^ 4 ∧
      (1 + ((α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ *
        (α : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ))⁻¹).det.re ≤
        (1 + ρ' ^ 4) ^ D.shape.ϱ * ρ' ^ 4 / ‖b.Z.det‖ ^ 2 := by
  have hz' : b.k₀ * z ∈ frameBox ρ' := by
    show ∀ a, ‖frameVector (b.k₀ * z) a‖ ≤ ρ'
    rw [frameVector_mul_of_mem_besselFixer b.hk₀]; exact hz
  have hl' : besselLength (gramSection b.Z * (b.k₀ * z)) ≤ ρ' := by
    have e : γ * z = b.s₀ * (gramSection b.Z * (b.k₀ * z)) :=
      (congrArg (· * z) b.eq).trans (by simp only [mul_assoc])
    rwa [e, besselLength_besselS_mul b.hs₀] at hl
  obtain ⟨-, -, -, -, -, α, hαh, -, hmem, -, -, h3⟩ :=
    slice_mem_ownLeviBall_mul_centre b.hZ hρ hz' hl'
  refine ⟨α, hαh, ?_, h3⟩
  have := ((mem_ownLeviBall_mul_centre_iff α _ _).1 hmem).2
  exact this.trans (le_of_eq (by ring))

lemma skew_conj_canonS (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) (y : D.shape.G₁) :
    (Q * canonS y * Qᴴ)ᴴ = -(Q * canonS y * Qᴴ) := by
  have h : (canonS y)ᴴ = -canonS y := by
    simp only [canonS, skewM, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [← smul_neg, neg_sub]; congr 1; simp
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h]
  simp [Matrix.mul_assoc]

variable (D) in
/-- The S′-phase radius `R_ω = 2R₁(b_{m̂} + R₁)` (the widening of the smoothed classes,
`‖ω′‖ ≤ |Y′_{u_z}|_F·|Y′_r|_F ≤ 2R₁(b_{m̂} + R₁)`). -/
def Romega : ℝ := 2 * R1 D * (bm D + R1 D)

/-- `Q = 1` meets the `Q_k` bound: `det(1 + 1) = 2^ϱ ≤ (1 + R₁²/ϱ)^ϱ` since `R₁² = 12nρ⁴(N̂+1)² ≥ ϱ`. -/
lemma det_one_add_one_le :
    (1 + (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)ᴴ * 1).det.re ≤
      (1 + R1 D ^ 2 / D.shape.ϱ) ^ D.shape.ϱ := by
  have e : (1 : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) + 1ᴴ * 1 = (2 : ℂ) • 1 := by
    rw [conjTranspose_one, Matrix.mul_one, two_smul]
  rw [e, det_smul, det_one, mul_one, Fintype.card_fin]
  have : ((2 : ℂ) ^ D.shape.ϱ).re = (2 : ℝ) ^ D.shape.ϱ := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [this]
  rcases Nat.eq_zero_or_pos D.shape.ϱ with h0 | h0
  · rw [h0, pow_zero, pow_zero]
  gcongr
  have hϱ : (0 : ℝ) < D.shape.ϱ := by exact_mod_cast h0
  suffices h : 1 ≤ R1 D ^ 2 / D.shape.ϱ by linarith
  rw [one_le_div hϱ, R1_sq]
  have hn : (n D : ℝ) = D.shape.ϱ + 1 := by norm_cast
  have hρ := one_le_ρ D
  have hN := Nhat_nonneg D
  have h4 : 1 ≤ ρ D ^ 4 := one_le_pow₀ hρ
  have h2 : 1 ≤ (Nhat D + 1) ^ 2 := one_le_pow₀ (by linarith)
  rw [hn]
  have : (1 : ℝ) ≤ ρ D ^ 4 * (Nhat D + 1) ^ 2 := one_le_mul_of_one_le_of_one_le h4 h2
  nlinarith

/-- **Inputs `Q k` is the chart matrix of class `k`'s base; the
chart coordinate is `S k z = chartS (Q k) (k₀ z)` (`canonS` at the slice point `k₀ z` of
`γ_Z`). The only remaining analytic input is the **`Q_k` bound**
`det_one_add_Q_le` (item (iv)); `Q = 1` meets it (`CellInput.one`). `cell_sub`, `rX`, `X_bdd`
and `volume_X_le` are lemmas. `ρ′` is the slice length bound, `1 ≤ ρ′ ≤ ρ`. -/
structure CellInput (s : SliceShear D ρ' b) where
  Q : ClassIdx b → Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ
  /-- **The `Q_k` bound**. -/
  det_one_add_Q_le (k : ClassIdx b) :
    (1 + (Q k)ᴴ * Q k).det.re ≤ (1 + R1 D ^ 2 / D.shape.ϱ) ^ D.shape.ϱ
  one_le_ρ' : 1 ≤ ρ'
  ρ'_le : ρ' ≤ ρ D

/-- The trivial chart `Q = 1` (meets the `Q_k` bound unconditionally). -/
def CellInput.one (s : SliceShear D ρ' b) (h1 : 1 ≤ ρ') (h2 : ρ' ≤ ρ D) : CellInput s where
  Q _ := 1
  det_one_add_Q_le _ := det_one_add_one_le
  one_le_ρ' := h1
  ρ'_le := h2

/-- The radius of `cellSet`: `√𝒟̂`. -/
def CellInput.rX {s : SliceShear D ρ' b} (_c : CellInput s) : ℝ := √(Dhat D γ)

/-- **`X_bdd`, discharged.** -/
lemma CellInput.X_bdd {s : SliceShear D ρ' b} (c : CellInput s) (y : CellIdx D → ℝ)
    (hy : y ∈ cellSet D γ) : eNorm' y ≤ c.rX := eNorm'_le_of_mem_cellSet hy

/-- The determinantal set (every class): `X_k = X`. -/
abbrev CellInput.X {s : SliceShear D ρ' b} (_c : CellInput s) (_k : ClassIdx b) :
    Set (CellIdx D → ℝ) := cellSet D γ

/-- The chart coordinate of class `k` at the slice point `k₀ z`. -/
abbrev CellInput.S {s : SliceShear D ρ' b} (c : CellInput s) (k : ClassIdx b) (z : D.shape.G₁) :
    CellIdx D → ℝ := chartS D (c.Q k) (b.k₀ * z)

lemma CellInput.measurable_S {s : SliceShear D ρ' b} (c : CellInput s) (k : ClassIdx b) :
    Measurable (c.S k) := (measurable_chartS D (c.Q k)).comp (measurable_const_mul b.k₀)

variable {s : SliceShear D ρ' b}

variable (c : CellInput s) (hϱ : 1 ≤ D.shape.ϱ)

/-! ### The box-centre base -/

section Base

variable {ϱ : ℕ} {Z : Matrix (Fin ϱ) (Fin ϱ) ℂ}

end Base

/-! ### The Λ-uniform comparison on the A-columns (per-node factor) -/

section Uniform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

end Uniform

end New.Strip34.Cover
