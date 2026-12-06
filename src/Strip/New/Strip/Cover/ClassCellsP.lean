module

public import Strip.New.Strip.Cover.ClassPieces
public import Strip.New.Strip.Cover.Ledger
public import Strip.New.Strip.Cover.CellFields2

set_option autoImplicit false

/-! # The widened cell set for the per-piece chart `Q = P_{Λ_j}^{1/2}`

The per-piece chart has `det(1 + QᴴQ) = det(1 + P_{Λ_j}) ≤ (1 + (R₁ + √2·n)²)^ϱ`
instead of `(1 + R₁²/ϱ)^ϱ`. Everything goes through with `(1 + R₁²/ϱ)` replaced by
`(1 + (R₁ + √2·n)²)` in `Ĉ₃`:

* `C3hatP`, `DhatP`, `cellSetP`, `NsigBoundP`;
* **`detW_le_of_nearP`** (the determinant step near the chart point at the widened `Q` bound);
* `volume_cellSetP_le`, `eNorm'_le_of_mem_cellSetP`;
* **`NsigBoundP_le`**: `N_σ^P ≤ N_σ·ρ^{16n²}` (from `1 + (R₁ + √2n)² ≤ ρ⁸`, `kappa_le_b`).
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ENNReal New.BesselSystem New.RealPlace New.ShearHaar New.ShearPartition
open Matrix.Norms.L2Operator
open scoped ComplexOrder

namespace New.Strip34.Cover

variable {P : Parameters} (D : Data P)

/-- The recentring radius `R_c = 8R₁²` (`|S̃ − S| ≤ |c_g| + |β_Q(𝒴 + A, Aᴴ)|
= O(R₁²)` on the support). -/
def Rc : ℝ := 8 * R1 D ^ 2

/-- The squared offset radius of the recentred widened cells: `12ϱ² + 3R_ω² + 3R_c²` (a cell is
within `2` per coordinate of `S̃ − ω`, `|ω| ≤ R_ω`, and `|S̃ − S| ≤ R_c`). -/
def BnearP : ℝ := 12 * (D.shape.ϱ : ℝ) ^ 2 + 3 * Romega D ^ 2 + 3 * Rc D ^ 2

lemma BnearP_nonneg : 0 ≤ BnearP D := by unfold BnearP; positivity

/-- `Ĉ₃` at the widened chart bound and the recentred offset: `(1 + R₁²/ϱ)²` replaced by
`(1 + (R₁ + √2·n)²)²`, and the offset factor `(1 + 96ϱ²)(1 + 12R₁²(b_{m̂}+R₁)²)` by `1 + 50B^P`. -/
def C3hatP : ℝ :=
  (1 + 91 * ρ D ^ 8) * (1 + 50 * BnearP D) *
    (1 + (R1 D + √2 * n D) ^ 2) ^ 2 * (1 + ρ D ^ 4) ^ 2

/-- `𝒟̂^P = Ĉ₃^{P,ϱ} ρ⁸ T²`. -/
def DhatP (γ : D.shape.G₁) : ℝ := C3hatP D ^ D.shape.ϱ * ρ D ^ 8 * T D γ ^ 2

/-- The widened determinantal cell set. -/
def cellSetP (γ : D.shape.G₁) : Set (CellIdx D → ℝ) := {y | detW y ≤ DhatP D γ}

/-- `N_σ^P = π^{ϱ²}(𝒟̂^P)^ϱ`. -/
def NsigBoundP (γ : D.shape.G₁) : ℝ :=
  Real.pi ^ (D.shape.ϱ * D.shape.ϱ) * DhatP D γ ^ D.shape.ϱ

lemma one_le_C3hatP : 1 ≤ C3hatP D := by
  have hρ := one_le_ρ D
  have hB := BnearP_nonneg D
  unfold C3hatP
  refine one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_) ?_
  · nlinarith [pow_nonneg (zero_le_one.trans hρ) 8]
  · linarith
  · exact one_le_pow₀ (by nlinarith [sq_nonneg (R1 D + √2 * n D)])
  · exact one_le_pow₀ (by nlinarith [pow_nonneg (zero_le_one.trans hρ) 4])

lemma C3hatP_nonneg : 0 ≤ C3hatP D := zero_le_one.trans (one_le_C3hatP D)

lemma one_le_DhatP (γ : D.shape.G₁) (hT : 1 ≤ T D γ) : 1 ≤ DhatP D γ := by
  unfold DhatP
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_C3hatP D)) (one_le_pow₀ (one_le_ρ D))) (one_le_pow₀ hT)

lemma NsigBoundP_nonneg (γ : D.shape.G₁) (hT : 1 ≤ T D γ) : 0 ≤ NsigBoundP D γ := by
  have := one_le_DhatP D γ hT
  unfold NsigBoundP; positivity

variable {D} in
theorem eNorm'_le_of_mem_cellSetP {γ : D.shape.G₁} {y : CellIdx D → ℝ} (hy : y ∈ cellSetP D γ) :
    eNorm' y ≤ √(DhatP D γ) := by
  have h1 := one_add_sum_sq_le_detW y
  have h2 : eNorm' y ^ 2 ≤ DhatP D γ := by
    rw [eNorm'_sq]; have : detW y ≤ DhatP D γ := hy; linarith
  exact Real.le_sqrt_of_sq_le h2

lemma volume_cellSetP_le (γ : D.shape.G₁) (hT : 1 ≤ T D γ) :
    volume (cellSetP D γ) ≤ ENNReal.ofReal (NsigBoundP D γ) := by
  have h := volume_detW_le D.shape.ϱ (DhatP D γ) (one_le_DhatP D γ hT)
  refine h.trans (le_of_eq ?_)
  unfold NsigBoundP; congr 2; ring

/-- `b ≤ ρ` (`ρ = b^{37n}`). -/
lemma b_le_ρ : D.filling.b ≤ ρ D := by
  have hb : (1 : ℝ) ≤ D.filling.b := one_le_b D
  rw [rho_eq]
  calc D.filling.b = D.filling.b ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hb (by have := one_le_n D; omega)

/-- **The widened chart factor is `≤ ρ⁸`**: `1 + (R₁ + √2·n)² ≤ ρ⁸`. -/
lemma one_add_R1_add_sq_le : 1 + (R1 D + √2 * n D) ^ 2 ≤ ρ D ^ 8 := by
  have hk := kappa_le_b D
  have hbρ := b_le_ρ D
  have hρ := one_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hM1 : (1 : ℝ) ≤ Nhat D + 1 := by linarith [Nhat_nonneg D]
  set M := Nhat D + 1
  set N : ℝ := (n D : ℝ)
  set r := ρ D
  have hM6 : (1 : ℝ) ≤ M ^ 6 := one_le_pow₀ hM1
  have hN2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hn1
  -- `1000 N² M⁶ ≤ r`.
  have hk' : 1000 * N ^ 2 * M ^ 6 ≤ r := hk.trans hbρ
  have hNr : N ≤ r := by nlinarith [mul_le_mul hN2 hM6 zero_le_one (by linarith)]
  have hMr : M ^ 2 ≤ r := by
    have : M ^ 2 ≤ M ^ 6 := pow_le_pow_right₀ hM1 (by norm_num)
    nlinarith [mul_le_mul hN2 hM6 zero_le_one (by linarith)]
  have h29 : (29 : ℝ) ≤ r := by nlinarith [mul_le_mul hN2 hM6 zero_le_one (by linarith)]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR := R1_sq D
  -- `(R₁ + √2N)² ≤ 2R₁² + 4N²`.
  have h1 : (R1 D + √2 * N) ^ 2 ≤ 2 * R1 D ^ 2 + 4 * N ^ 2 := by
    nlinarith [sq_nonneg (R1 D - √2 * N)]
  have hr4 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ hρ
  have hN0 : (0 : ℝ) ≤ N := by linarith
  -- `1 + 24 N r⁴ M² + 4N² ≤ 29 N² r⁴ M² ≤ r · r² · r⁴ · r = r⁸`.
  have hA : 1 + 2 * R1 D ^ 2 + 4 * N ^ 2 ≤ 29 * (N ^ 2 * r ^ 4 * M ^ 2) := by
    rw [hR]
    have hNM : 1 ≤ N ^ 2 * r ^ 4 * M ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN2 hr4) (one_le_pow₀ hM1)
    have hNN : N ≤ N ^ 2 := by nlinarith
    have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM1
    have e1 : 24 * N * r ^ 4 * M ^ 2 ≤ 24 * (N ^ 2 * r ^ 4 * M ^ 2) := by
      have := mul_le_mul_of_nonneg_right hNN (by positivity : (0 : ℝ) ≤ r ^ 4 * M ^ 2)
      nlinarith
    have e2 : 4 * N ^ 2 ≤ 4 * (N ^ 2 * r ^ 4 * M ^ 2) := by
      have : N ^ 2 * 1 ≤ N ^ 2 * (r ^ 4 * M ^ 2) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hr4 hM2) (by positivity)
      nlinarith
    nlinarith
  have hB : 29 * (N ^ 2 * r ^ 4 * M ^ 2) ≤ r ^ 8 := by
    have hN2r : N ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hN0 hNr 2
    have : 29 * (N ^ 2 * r ^ 4 * M ^ 2) ≤ r * (r ^ 2 * r ^ 4 * r) := by
      have h0 : 0 ≤ r ^ 4 := by positivity
      have hM0 : 0 ≤ M ^ 2 := by positivity
      have a1 : N ^ 2 * r ^ 4 ≤ r ^ 2 * r ^ 4 := mul_le_mul_of_nonneg_right hN2r h0
      have a2 : N ^ 2 * r ^ 4 * M ^ 2 ≤ r ^ 2 * r ^ 4 * r :=
        mul_le_mul a1 hMr hM0 (by positivity)
      exact mul_le_mul h29 a2 (by positivity) (by linarith)
    calc _ ≤ r * (r ^ 2 * r ^ 4 * r) := this
      _ = r ^ 8 := by ring
  linarith

/-- **The recentred offset factor is `≤ ρ¹⁶`**: `1 + 50(12ϱ² + 3R_ω² + 3R_c²) ≤ ρ¹⁶`. -/
lemma one_add_BnearP_le : 1 + 50 * BnearP D ≤ ρ D ^ 16 := by
  have hk := kappa_le_b D
  have hbρ := b_le_ρ D
  have hρ := one_le_ρ D
  have hn1 : (1 : ℝ) ≤ n D := by exact_mod_cast one_le_n D
  have hM1 : (1 : ℝ) ≤ Nhat D + 1 := by linarith [Nhat_nonneg D]
  set M := Nhat D + 1
  set N : ℝ := (n D : ℝ)
  set r := ρ D
  have hM6 : (1 : ℝ) ≤ M ^ 6 := one_le_pow₀ hM1
  have hN2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hn1
  have hk' : 1000 * N ^ 2 * M ^ 6 ≤ r := hk.trans hbρ
  have hNM : 1 ≤ N ^ 2 * M ^ 6 := one_le_mul_of_one_le_of_one_le hN2 hM6
  have hNr : N ≤ r := by nlinarith
  have hM2 : M ^ 2 ≤ M ^ 6 := pow_le_pow_right₀ hM1 (by norm_num)
  have hMr : M ^ 2 ≤ r := by nlinarith
  have h1000 : (1000 : ℝ) ≤ r := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hr0 : (0 : ℝ) ≤ r := by linarith
  -- `R₁² ≤ r⁷`.
  have hR1 : R1 D ^ 2 ≤ r ^ 7 := by
    rw [R1_sq D]
    have a1 : (12 : ℝ) * N ≤ r * r := by nlinarith
    have a2 : 12 * N * r ^ 4 * M ^ 2 ≤ (r * r) * r ^ 4 * r := by
      have := mul_le_mul a1 hMr (by positivity) (by positivity)
      have e1 : 12 * N * r ^ 4 * M ^ 2 = (12 * N * M ^ 2) * r ^ 4 := by ring
      have e2 : (r * r) * r ^ 4 * r = (r * r * r) * r ^ 4 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    calc _ ≤ (r * r) * r ^ 4 * r := a2
      _ = r ^ 7 := by ring
  have hR := R1_nonneg D
  -- `b_{m̂} ≤ R₁`, so `R_ω ≤ 4R₁²`.
  have hbm0 : 0 ≤ bm D := by unfold bm; have := bR_pos D; positivity
  have hb0 := bR_pos D
  have hab : bR D ≤ aR D + bR D := by unfold aR; have := Rhat_nonneg D; linarith
  have hbm : bm D ≤ R1 D := by
    have h2 : bm D ^ 2 ≤ R1 D ^ 2 := by
      rw [show R1 D ^ 2 = 2 * (aR D + bR D) ^ 2 by
        rw [R1, Real.sq_sqrt (by positivity), aR_add_bR_sq]]
      have : bm D ^ 2 = 2 * bR D ^ 2 := by unfold bm; rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [this]; nlinarith
    exact (pow_le_pow_iff_left₀ hbm0 hR two_ne_zero).1 h2
  have hRω : Romega D ≤ 4 * R1 D ^ 2 := by unfold Romega; nlinarith
  have hRω0 : 0 ≤ Romega D := by unfold Romega; positivity
  have hRω2 : Romega D ^ 2 ≤ 16 * r ^ 14 := by
    have := pow_le_pow_left₀ hRω0 hRω 2
    have h7 := pow_le_pow_left₀ (sq_nonneg _) hR1 2
    nlinarith
  have hRc2 : Rc D ^ 2 ≤ 64 * r ^ 14 := by
    unfold Rc
    have h7 := pow_le_pow_left₀ (sq_nonneg _) hR1 2
    nlinarith
  have hϱ : (D.shape.ϱ : ℝ) ^ 2 ≤ r ^ 14 := by
    have : (D.shape.ϱ : ℝ) ≤ N := ϱ_le_n D
    have h0 : (0 : ℝ) ≤ D.shape.ϱ := by positivity
    have h2 : (D.shape.ϱ : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 (this.trans hNr) 2
    exact h2.trans (pow_le_pow_right₀ hρ (by norm_num))
  have hr14 : (1 : ℝ) ≤ r ^ 14 := one_le_pow₀ hρ
  have hsum : 1 + 50 * BnearP D ≤ 12601 * r ^ 14 := by unfold BnearP; nlinarith
  have hr2 : (12601 : ℝ) ≤ r ^ 2 := by nlinarith
  calc _ ≤ 12601 * r ^ 14 := hsum
    _ ≤ r ^ 2 * r ^ 14 := mul_le_mul_of_nonneg_right hr2 (by positivity)
    _ = r ^ 16 := by ring

/-- **`N_σ^P ≤ N_σ·ρ^{32n²}`.** -/
lemma NsigBoundP_le (γ : D.shape.G₁) (hT : 1 ≤ T D γ) :
    NsigBoundP D γ ≤ NsigBound D γ * ρ D ^ (32 * n D ^ 2) := by
  have hρ := one_le_ρ D
  have hR := R1_nonneg D
  have h8 := one_add_R1_add_sq_le D
  have hq : (1 : ℝ) ≤ 1 + R1 D ^ 2 / D.shape.ϱ := by
    have : 0 ≤ R1 D ^ 2 / D.shape.ϱ := by positivity
    linarith
  have hC : C3hatP D ≤ C3hat D * ρ D ^ 32 := by
    have h16 := one_add_BnearP_le D
    have hsq : (1 + (R1 D + √2 * n D) ^ 2) ^ 2 ≤ (1 + R1 D ^ 2 / D.shape.ϱ) ^ 2 * ρ D ^ 16 := by
      have : (1 + (R1 D + √2 * n D) ^ 2) ^ 2 ≤ (ρ D ^ 8) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h8 2
      have h1 : (1 : ℝ) ≤ (1 + R1 D ^ 2 / D.shape.ϱ) ^ 2 := one_le_pow₀ hq
      calc _ ≤ (ρ D ^ 8) ^ 2 := this
        _ = 1 * ρ D ^ 16 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hbm : 0 ≤ bm D := by unfold bm; have := bR_pos D; positivity
    have hX : (1 : ℝ) ≤ (1 + 96 * (D.shape.ϱ : ℝ) ^ 2) * (1 + 12 * R1 D ^ 2 * (bm D + R1 D) ^ 2) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (D.shape.ϱ : ℝ)])
        (by nlinarith [sq_nonneg (R1 D * (bm D + R1 D))])
    have hB16 : 1 + 50 * BnearP D ≤
        (1 + 96 * (D.shape.ϱ : ℝ) ^ 2) * (1 + 12 * R1 D ^ 2 * (bm D + R1 D) ^ 2) * ρ D ^ 16 :=
      h16.trans (le_mul_of_one_le_left (by positivity) hX)
    have h91 : 0 ≤ 1 + 91 * ρ D ^ 8 := by positivity
    have h4 : 0 ≤ (1 + ρ D ^ 4) ^ 2 := by positivity
    have hBn : 0 ≤ 1 + 50 * BnearP D := by have := BnearP_nonneg D; linarith
    unfold C3hatP C3hat
    calc (1 + 91 * ρ D ^ 8) * (1 + 50 * BnearP D) * (1 + (R1 D + √2 * n D) ^ 2) ^ 2 *
          (1 + ρ D ^ 4) ^ 2
        ≤ (1 + 91 * ρ D ^ 8) * ((1 + 96 * (D.shape.ϱ : ℝ) ^ 2) *
            (1 + 12 * R1 D ^ 2 * (bm D + R1 D) ^ 2) * ρ D ^ 16) *
            ((1 + R1 D ^ 2 / D.shape.ϱ) ^ 2 * ρ D ^ 16) * (1 + ρ D ^ 4) ^ 2 := by
          gcongr
      _ = _ := by ring
  have hD : DhatP D γ ≤ Dhat D γ * ρ D ^ (32 * D.shape.ϱ) := by
    unfold DhatP Dhat
    have : C3hatP D ^ D.shape.ϱ ≤ C3hat D ^ D.shape.ϱ * ρ D ^ (32 * D.shape.ϱ) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (C3hatP_nonneg D) hC _
    have hT0 : 0 ≤ T D γ := by linarith
    calc _ ≤ C3hat D ^ D.shape.ϱ * ρ D ^ (32 * D.shape.ϱ) * ρ D ^ 8 * T D γ ^ 2 := by gcongr
      _ = _ := by ring
  have hϱn : D.shape.ϱ * D.shape.ϱ ≤ n D ^ 2 := by
    have : n D = D.shape.ϱ + 1 := rfl
    rw [this, sq]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hDP0 : 0 ≤ DhatP D γ := by linarith [one_le_DhatP D γ hT]
  unfold NsigBoundP NsigBound
  have hpow : DhatP D γ ^ D.shape.ϱ ≤ Dhat D γ ^ D.shape.ϱ * ρ D ^ (32 * n D ^ 2) := by
    calc DhatP D γ ^ D.shape.ϱ ≤ (Dhat D γ * ρ D ^ (32 * D.shape.ϱ)) ^ D.shape.ϱ :=
          pow_le_pow_left₀ hDP0 hD _
      _ = Dhat D γ ^ D.shape.ϱ * ρ D ^ (32 * (D.shape.ϱ * D.shape.ϱ)) := by
          rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by omega))
          (pow_nonneg (by linarith [one_le_Dhat D γ hT]) _)
  calc _ ≤ Real.pi ^ (D.shape.ϱ * D.shape.ϱ) * (Dhat D γ ^ D.shape.ϱ * ρ D ^ (32 * n D ^ 2)) := by
        gcongr
    _ = _ := by ring

variable {D} {γ : D.shape.G₁} {ρ' : ℝ}

/-- **The determinant step near the chart point at the widened chart bound** (copy of
`detW_le_of_near` with `det(1 + QᴴQ) ≤ (1 + (R₁ + √2·n)²)^ϱ`, concluding `detW y ≤ 𝒟̂^P`). -/
theorem detW_le_of_nearP (b : SliceBase D γ) (hρ1 : 1 ≤ ρ') (hρ : ρ' ≤ ρ D)
    (Q : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ)
    (hQ : (1 + Qᴴ * Q).det.re ≤ (1 + (R1 D + √2 * n D) ^ 2) ^ D.shape.ϱ)
    {z : D.shape.G₁} (hz : z ∈ frameBox ρ') (hl : besselLength (γ * z) ≤ ρ')
    (y : CellIdx D → ℝ) (hy : ∑ q, (y - chartS D Q (b.k₀ * z)) q ^ 2 ≤ BnearP D) :
    detW y ≤ DhatP D γ := by
  obtain ⟨α, hαh, hS₀, hα⟩ := exists_slice_form b hρ1 hz hl
  obtain ⟨C, hC⟩ : ∃ C, C = canonS (b.k₀ * z) := ⟨_, rfl⟩
  obtain ⟨αm, hαm⟩ : ∃ M : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ, M = α := ⟨_, rfl⟩
  obtain ⟨αi, hαi'⟩ : ∃ M : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ,
    M = ((α⁻¹ : GL (Fin D.shape.ϱ) ℂ) : Matrix (Fin D.shape.ϱ) (Fin D.shape.ϱ) ℂ) := ⟨_, rfl⟩
  have hi1 : αi * αm = 1 := by rw [hαi', hαm]; exact Units.inv_mul α
  have hi2 : αmᴴ * αiᴴ = 1 := by rw [← conjTranspose_mul, hi1, conjTranspose_one]
  have hc : αi = αm⁻¹ := by rw [hαi', hαm]; exact Matrix.coe_units_inv α
  rw [← hαm] at hαh hS₀ hα
  rw [← hC] at hS₀
  obtain ⟨s, hsdef⟩ : ∃ s, s = chartS D Q (b.k₀ * z) := ⟨_, rfl⟩
  rw [← hsdef] at hy
  obtain ⟨S', hS'def⟩ : ∃ S', S' = Q * C * Qᴴ := ⟨_, rfl⟩
  have hs : skewOf s = S' := by
    rw [hsdef, hS'def, hC]; exact skewOf_skewCoords (skew_conj_canonS Q _)
  obtain ⟨E, hE⟩ : ∃ E, E = skewOf (y - s) := ⟨_, rfl⟩
  have hy_eq : skewOf y = S' + E := by rw [← hs, hE, ← skewOf_add, add_sub_cancel]
  obtain ⟨S₀, hS₀def⟩ : ∃ S₀, S₀ = αm * C * αmᴴ := ⟨_, rfl⟩
  rw [← hS₀def] at hS₀
  obtain ⟨N, hN⟩ : ∃ N, N = Q * αi := ⟨_, rfl⟩
  have hNS : N * S₀ * Nᴴ = S' := by
    rw [hN, hS₀def, hS'def, conjTranspose_mul]
    calc Q * αi * (αm * C * αmᴴ) * (αiᴴ * Qᴴ) = Q * (αi * αm) * C * (αmᴴ * αiᴴ) * Qᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Q * C * Qᴴ := by rw [hi1, hi2, Matrix.mul_one, Matrix.mul_one]
  have hA' : (21 / 20 : ℂ) • S' = N * ((21 / 20 : ℂ) • S₀) * Nᴴ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hNS]
  have hαi : αiᴴ * αi = (αmᴴ * αm)⁻¹ := by
    rw [hc, conjTranspose_nonsing_inv, hαh, Matrix.mul_inv_rev]
  -- The bounds.
  have hρ0 : 0 ≤ ρ' := by linarith
  have hT := b.detZ
  have hZ0 : 0 < ‖b.Z.det‖ := norm_pos_iff.2 (det_ne_zero_of_mem_openCell b.hZ)
  have dq := hQ
  have da : (1 + αiᴴ * αi).det.re ≤ (1 + ρ D ^ 4) ^ D.shape.ϱ * ρ D ^ 4 * T D γ := by
    rw [hαi]
    refine hα.trans ?_
    calc (1 + ρ' ^ 4) ^ D.shape.ϱ * ρ' ^ 4 / ‖b.Z.det‖ ^ 2
        = (1 + ρ' ^ 4) ^ D.shape.ϱ * ρ' ^ 4 * ‖b.Z.det‖⁻¹ ^ 2 := by rw [div_eq_mul_inv, inv_pow]
      _ ≤ (1 + ρ D ^ 4) ^ D.shape.ϱ * ρ D ^ 4 * T D γ := by gcongr
  have dN : (1 + Nᴴ * N).det.re ≤ (1 + (R1 D + √2 * n D) ^ 2) ^ D.shape.ϱ * ((1 + ρ D ^ 4) ^ D.shape.ϱ * ρ D ^ 4 * T D γ) :=
    hN ▸ (re_det_gram_mul_le Q αi).trans (mul_le_mul dq da (re_det_nonneg (psd_one_add_gram _))
      (by have := one_le_re_det_gram Q; linarith))
  have d0 : (1 + ((21 / 20 : ℂ) • S₀)ᴴ * ((21 / 20 : ℂ) • S₀)).det.re ≤ (1 + 91 * ρ D ^ 8) ^ D.shape.ϱ := by
    refine (re_det_gram_le_norm _).trans ?_
    rw [Fintype.card_fin]
    gcongr
    rw [norm_smul]
    have hn : ‖(21 / 20 : ℂ)‖ = 21 / 20 := by norm_num
    rw [hn]
    have h9 : ‖S₀‖ ≤ 9 * ρ D ^ 4 := hS₀.trans (by gcongr)
    have h0 := norm_nonneg S₀
    nlinarith [pow_nonneg (zero_le_one.trans (one_le_ρ D)) 4]
  have dA : (1 + ((21 / 20 : ℂ) • S')ᴴ * ((21 / 20 : ℂ) • S')).det.re ≤
      (1 + Nᴴ * N).det.re ^ 2 * (1 + 91 * ρ D ^ 8) ^ D.shape.ϱ := by
    rw [hA']
    refine (re_det_gram_conj_le N _).trans ?_
    have hN0 := re_det_nonneg (psd_one_add_gram N)
    gcongr
  have dE : (1 + ((5 : ℂ) • E)ᴴ * ((5 : ℂ) • E)).det.re ≤ (1 + 50 * BnearP D) ^ D.shape.ϱ := by
    rw [hE]
    refine (det_le_one_add_trace_pow (posSemidef_conjTranspose_mul_self _)).trans ?_
    rw [Fintype.card_fin]
    have ht0 : 0 ≤ (((5 : ℂ) • skewOf (y - s))ᴴ * ((5 : ℂ) • skewOf (y - s))).trace.re := by
      simpa using re_le_of_le (posSemidef_conjTranspose_mul_self ((5 : ℂ) • skewOf (y - s))).trace_nonneg
    refine pow_le_pow_left₀ (by linarith) ?_ _
    suffices h : (((5 : ℂ) • skewOf (y - s))ᴴ * ((5 : ℂ) • skewOf (y - s))).trace.re ≤
      50 * BnearP D by linarith
    have e : ((5 : ℂ) • skewOf (y - s))ᴴ * ((5 : ℂ) • skewOf (y - s)) = (25 : ℂ) • ((skewOf (y - s))ᴴ * skewOf (y - s)) := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [e, trace_smul, smul_eq_mul, show ∀ t : ℂ, ((25 : ℂ) * t).re = 25 * t.re from fun t => by simp [Complex.mul_re]]
    have h1 := trace_skewOf_le (y - s)
    have h2 := hy
    linarith
  -- Assemble.
  show detW y ≤ DhatP D γ
  rw [detW_eq, hy_eq]
  have hmain := re_det_add_le S' E
  have hA0 := re_det_nonneg (psd_one_add_gram ((21 / 20 : ℂ) • S'))
  have hE0 := re_det_nonneg (psd_one_add_gram ((5 : ℂ) • E))
  have hN0 := re_det_nonneg (psd_one_add_gram N)
  have hB : 0 ≤ (1 + (R1 D + √2 * n D) ^ 2) ^ D.shape.ϱ * ((1 + ρ D ^ 4) ^ D.shape.ϱ * ρ D ^ 4 * T D γ) := by
    have := b.one_le_T; have := R1_nonneg D; positivity
  calc _ ≤ _ := hmain
    _ ≤ ((1 + Nᴴ * N).det.re ^ 2 * (1 + 91 * ρ D ^ 8) ^ D.shape.ϱ) * (1 + 50 * BnearP D) ^ D.shape.ϱ :=
        mul_le_mul dA dE hE0 (by positivity)
    _ ≤ (((1 + (R1 D + √2 * n D) ^ 2) ^ D.shape.ϱ * ((1 + ρ D ^ 4) ^ D.shape.ϱ * ρ D ^ 4 * T D γ)) ^ 2 *
          (1 + 91 * ρ D ^ 8) ^ D.shape.ϱ) * (1 + 50 * BnearP D) ^ D.shape.ϱ := by
        have := BnearP_nonneg D
        gcongr
    _ = DhatP D γ := by
        unfold DhatP C3hatP
        simp only [mul_pow, ← pow_mul]
        ring


end New.Strip34.Cover
