module

public import Strip.New.Strip.Cover.LetterPattern
public import Strip.New.Strip.Cover.LetterEigen

set_option autoImplicit false

/-! # Merge item 1, batch 1: `LetterData.ofEigen`

The eigen/index/budget half of `LetterData` filled from a PSD letter matrix `Q`:
`U = eigenvectorUnitary`, `lam = eigenvalues`, `idx = letterIdx`, `k = 2ϱ`, `xξ = letterXi`
(`card_letterIdx_fiber`, `letterIdx_last`, `letterXi_budget`). What remains are the analytic
fields: the radii `ym, yp` (`R_sq_le` and the envelope bounds, stated against `lamOf hQ`),
the non-letter split `xη` (`abs_𝔵_le`, `xη_small`) and the last row `XP`.
-/

@[expose] public section

noncomputable section

open Matrix Fintype
open scoped ComplexOrder MatrixOrder

namespace New.RealPlace

variable {𝔰 : Shape}

/-- The eigenvalues of the letter matrix. -/
abbrev lamOf {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef) : Fin 𝔰.ϱ → ℝ :=
  hQ.isHermitian.eigenvalues

/-- **`LetterData` from the eigen frame of a PSD `Q`**. -/
def LetterData.ofEigen {ρ RA : ℝ} (hρ : 1 ≤ ρ) {R : 𝔰.ConvolutionDerivIndex → ℝ}
    {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef)
    (ym yp : 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ)
    (ym_nonneg : ∀ a d', 0 ≤ ym a d') (yp_nonneg : ∀ c b, 0 ≤ yp c b)
    (R_sq_le : ∀ l : 𝔰.ConvolutionDerivIndex, R l ^ 2 ≤ ym l.1.1 l.2.2 * yp l.2.1 l.1.2)
    (ym_le : ∀ a d', ym a d' ≤ RA) (yp_le : ∀ c b, yp c b ≤ RA)
    (ym_sq_le : ∀ a d', ym a d' ^ 2 ≤ colEnvSq ρ RA (lamOf hQ) d')
    (yp_sq_le : ∀ c b, yp c b ^ 2 ≤ rowEnvSq ρ RA (lamOf hQ) c)
    (xη : 𝔰.FrameCoord → ℝ) (xη_nonneg : ∀ d, 0 ≤ xη d)
    (abs_𝔵_le : ∀ d d' c, |𝔵 d d' c| ≤ xη d + letterXi d d' c)
    (xη_small : ∀ d, ¬ lastRow 𝔰 d →
      (card 𝔰.ConvolutionDerivIndex : ℝ) * (xη d * RA ^ 2) ^ 2 ≤ 1)
    (XP : ℝ) (x_last : ∀ d, lastRow 𝔰 d → ∀ d' c, |𝔵 d d' c| ≤ XP) :
    LetterData ρ RA R 𝔵 where
  Q := Q
  U := hQ.isHermitian.eigenvectorUnitary
  lam := lamOf hQ
  idx := letterIdx
  k := 2 * 𝔰.ϱ
  unitary := (eigenFrame hQ.isHermitian).1
  unitary' := (eigenFrame hQ.isHermitian).2.1
  eigen := (eigenFrame hQ.isHermitian).2.2
  card_fiber := card_letterIdx_fiber
  idx_last := letterIdx_last
  lam_nonneg := eigenFrame_lam_nonneg hQ
  ym := ym
  yp := yp
  ym_nonneg := ym_nonneg
  yp_nonneg := yp_nonneg
  R_sq_le := R_sq_le
  ym_le := ym_le
  yp_le := yp_le
  ym_sq_le := ym_sq_le
  yp_sq_le := yp_sq_le
  xη := xη
  xξ := letterXi
  xη_nonneg := xη_nonneg
  xξ_nonneg := letterXi_nonneg
  abs_𝔵_le := abs_𝔵_le
  xη_small := xη_small
  xξ_budget := fun d hd ↦ letterXi_budget hρ (eigenFrame_lam_nonneg hQ) d hd
  XP := XP
  x_last := x_last

@[simp] lemma LetterData.ofEigen_Q {ρ RA : ℝ} (hρ : 1 ≤ ρ) {R : 𝔰.ConvolutionDerivIndex → ℝ}
    {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef) (ym yp) (h1 h2 h3 h4 h5 h6 h7)
    (xη) (h8 h9 h10) (XP) (h11) :
    (LetterData.ofEigen (R := R) (𝔵 := 𝔵) (RA := RA) hρ hQ ym yp h1 h2 h3 h4 h5 h6 h7 xη h8 h9 h10
      XP h11).Q = Q := rfl

@[simp] lemma LetterData.ofEigen_XP {ρ RA : ℝ} (hρ : 1 ≤ ρ) {R : 𝔰.ConvolutionDerivIndex → ℝ}
    {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef) (ym yp) (h1 h2 h3 h4 h5 h6 h7)
    (xη) (h8 h9 h10) (XP) (h11) :
    (LetterData.ofEigen (R := R) (𝔵 := 𝔵) (RA := RA) hρ hQ ym yp h1 h2 h3 h4 h5 h6 h7 xη h8 h9 h10
      XP h11).XP = XP := rfl

/-! ### The radii at the envelopes (item 1, batch 2) -/

/-- Column radius `√colEnvSq`. -/
def ymEnv (ρ RA : ℝ) (lam : Fin 𝔰.ϱ → ℝ) (_a d' : 𝔰.BesselIndex) : ℝ :=
  min √(colEnvSq ρ RA lam d') RA
/-- Row radius `√rowEnvSq`. -/
def ypEnv (ρ RA : ℝ) (lam : Fin 𝔰.ϱ → ℝ) (c _b : 𝔰.BesselIndex) : ℝ :=
  min √(rowEnvSq ρ RA lam c) RA
/-- The radii `R_l = √(ym·yp)`. -/
def REnv (ρ RA : ℝ) (lam : Fin 𝔰.ϱ → ℝ) (l : 𝔰.ConvolutionDerivIndex) : ℝ :=
  √(ymEnv ρ RA lam l.1.1 l.2.2 * ypEnv ρ RA lam l.2.1 l.1.2)

/-- **`LetterData` at the envelope radii** (only `xη` and `XP` remain): `ym = min(√colEnvSq, RA)`,
`yp = min(√rowEnvSq, RA)`, `R = √(ym·yp)`. -/
def LetterData.ofEnv {ρ RA : ℝ} (hρ : 1 ≤ ρ) (hRA : 0 ≤ RA)
    {𝔵 : 𝔰.FrameCoord → 𝔰.BesselIndex → 𝔰.BesselIndex → ℝ}
    {Q : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) ℂ} (hQ : Q.PosSemidef)
    (xη : 𝔰.FrameCoord → ℝ) (xη_nonneg : ∀ d, 0 ≤ xη d)
    (abs_𝔵_le : ∀ d d' c, |𝔵 d d' c| ≤ xη d + letterXi d d' c)
    (xη_small : ∀ d, ¬ lastRow 𝔰 d →
      (card 𝔰.ConvolutionDerivIndex : ℝ) * (xη d * RA ^ 2) ^ 2 ≤ 1)
    (XP : ℝ) (x_last : ∀ d, lastRow 𝔰 d → ∀ d' c, |𝔵 d d' c| ≤ XP) :
    LetterData ρ RA (REnv ρ RA (lamOf hQ)) 𝔵 :=
  have hl := eigenFrame_lam_nonneg hQ
  have hc : ∀ d, 0 ≤ colEnvSq ρ RA (lamOf hQ) d := colEnvSq_nonneg hl
  have hr : ∀ d, 0 ≤ rowEnvSq ρ RA (lamOf hQ) d := rowEnvSq_nonneg hl
  LetterData.ofEigen hρ hQ (ymEnv ρ RA (lamOf hQ)) (ypEnv ρ RA (lamOf hQ))
    (fun _ _ ↦ le_min (Real.sqrt_nonneg _) hRA) (fun _ _ ↦ le_min (Real.sqrt_nonneg _) hRA)
    (fun _ ↦ (Real.sq_sqrt (mul_nonneg (le_min (Real.sqrt_nonneg _) hRA)
      (le_min (Real.sqrt_nonneg _) hRA))).le)
    (fun _ _ ↦ min_le_right _ _) (fun _ _ ↦ min_le_right _ _)
    (fun _ d' ↦ (pow_le_pow_left₀ (le_min (Real.sqrt_nonneg _) hRA) (min_le_left _ _) 2).trans
      (Real.sq_sqrt (hc d')).le)
    (fun c _ ↦ (pow_le_pow_left₀ (le_min (Real.sqrt_nonneg _) hRA) (min_le_left _ _) 2).trans
      (Real.sq_sqrt (hr c)).le)
    xη xη_nonneg abs_𝔵_le xη_small XP x_last

/-- **`A_rad` at the envelope radii** from entrywise column/row envelopes of `y′⁻¹`, `y′`
and the entry bound `≤ RA`. -/
lemma A_rad_of_env {G : Type*} {A : Set G} (inv val : G → 𝔰.BesselIndex → 𝔰.BesselIndex → ℂ)
    {ρ RA : ℝ} {lam : Fin 𝔰.ϱ → ℝ} (hRA : 0 ≤ RA)
    (hinv : ∀ y ∈ A, ∀ a d', ‖inv y a d'‖ ^ 2 ≤ colEnvSq ρ RA lam d')
    (hval : ∀ y ∈ A, ∀ c b, ‖val y c b‖ ^ 2 ≤ rowEnvSq ρ RA lam c)
    (hinvRA : ∀ y ∈ A, ∀ a d', ‖inv y a d'‖ ≤ RA) (hvalRA : ∀ y ∈ A, ∀ c b, ‖val y c b‖ ≤ RA) :
    ∀ y ∈ A, ∀ l : 𝔰.ConvolutionDerivIndex,
      ‖inv y l.1.1 l.2.2‖ * ‖val y l.2.1 l.1.2‖ ≤ REnv ρ RA lam l ^ 2 := by
  intro y hy l
  rw [REnv, Real.sq_sqrt (by unfold ymEnv ypEnv; positivity)]
  unfold ymEnv ypEnv
  exact mul_le_mul (le_min (Real.le_sqrt_of_sq_le (hinv y hy _ _)) (hinvRA y hy _ _))
    (le_min (Real.le_sqrt_of_sq_le (hval y hy _ _)) (hvalRA y hy _ _))
    (norm_nonneg _) (le_min (Real.sqrt_nonneg _) hRA)

end New.RealPlace
