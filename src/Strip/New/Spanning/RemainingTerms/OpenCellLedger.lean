module

public import Strip.New.Spanning.RemainingTerms.OrbitSize
public import Strip.New.Spanning.Bessel.OpenCellPairing
public import Strip.New.Spanning.Bessel.CellCover

/-!
# The open-cell ledger: a fork between the `n⁴` and the `n³` paths

The consumer of the open-cell bound (`New.Filling.enorm_integral_besselKernel_le` in `Size.lean`)
needs two things at the infinite places `v`: a local constant `pairingSq v γ` that bounds the
squared Hilbert–Schmidt norm of one pairing of cut Bessel kernels (`HasOpenCellPairing`), and the
bound of the product of these constants at a rational `γ` by the orbit bound (`prod_le`). The class
`New.Filling.OpenCellLedger` carries both.

* **Old path** (`New.Filling.openCellLedger_of_isQuartic`): under the old size condition
  `New.Filling.IsQuartic` (`10¹⁸ m⁴ ≤ k`), the constant is `New.pairingBoundSq`, with the exponent
  `11000 n²`, the pairing is `New.BesselSystem.enorm_integral_pairKernel_cut_le`, and the product
  bound is `New.Filling.prod_pairingBoundSq_le`. Nothing of the old proofs changes, and every profile
  but `strip34` has this instance (`New.Data.isQuartic_filling`).
* **New path** (`New.Filling.OpenCellLedger.ofPairing₃`): from a pairing bound with the `n³`
  constant `New.pairingBoundSq₃` (exponent `10¹⁵ n` on `ρ^(12n)/𝗀`, and `ρ^(10¹⁵ n²)`), the product
  bound `New.Filling.prod_pairingBoundSq₃_le` is proved here with the `n³` error unit `uexp₃`; it
  needs only `pow_three_le_k`, which also holds at `strip34`.

The pairing bound with `pairingBoundSq₃` is Theorem C of the paper argument with
the local open-cell constant; at `strip34` it enters as a named hypothesis
(`New.Strip34.OpenCellHypothesis`).
-/

@[expose] public section

noncomputable section

namespace New

open Real Finset Fintype RealPlace

variable {𝔰 : Shape}

/-- The `n³` open-cell constant:
`(ρ^(12n)/𝗀)^(e n) · ρ^(e n²) · d²/(deg·c_G·(𝗀/2)^(k−1))` with `e = 10¹⁵`, `n = ϱ + 1`, `k = |κ|`,
`c_G = New.Shape.openCellConst` and `𝗀 = gramDiscReal (realFrameGram y)`. Compare
`New.pairingBoundSq`, which has `(ρ^(12n)/𝗀)^(11000 n²)`. The exponent of `1/𝗀` is `e n + (k − 1)`
at every place, and the constant costs `b ^ ((564 + 37) e n³)` per place, below the `n³` budget
`10⁵ uexp₃ = 10¹⁸ n³` of `New.Filling.pow_le_tailScale₃`. -/
def pairingBoundSq₃ (y : 𝔰.G₁) (deg ρ d : ℝ) : ℝ :=
  (ρ ^ (12 * 𝔰.n) / gramDiscReal (realFrameGram y)) ^ (10 ^ 15 * 𝔰.n) * ρ ^ (10 ^ 15 * 𝔰.n ^ 2) *
    (d ^ 2 / (deg * 𝔰.openCellConst * (gramDiscReal (realFrameGram y) / 2) ^ (𝔰.k - 1)))

namespace Filling

variable {E : Type} [Field E] [CMType E] (S : Filling E 𝔰)

open scoped Classical in
open MeasureTheory in
/-- **One pairing, with local constants `pairingSq`.** For `γ` with `0 < gramDiscReal` at every
place, a point `y'` with `y'` and `γ⁻¹ y'` in the boxes of radius `ρ = S.frameBoxRadius`, and a
weight `φ` that is measurable, of modulus at most `1`, left invariant under the fixer of the frame
and zero off the boxes where the cut kernel lives, the Hilbert–Schmidt norm of
`∫ φ(y) W♭(y) ⊗ W♭(γ⁻¹ y)^*` is at most `(∏_v pairingSq v (γ v))^(1/2)` plus the integral of `‖φ‖`
times the norm of the difference of the uncut and the cut kernels. This is the conclusion of
`New.BesselSystem.enorm_integral_pairKernel_cut_le` with `pairingBoundSq` replaced by `pairingSq`,
and of Theorem C of the paper argument -/
def HasOpenCellPairing (pairingSq : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ) : Prop :=
  ∀ {γ y' : NumberField.InfinitePlace E → 𝔰.G₁},
    (∀ v, 0 < gramDiscReal (realFrameGram (γ v))) →
    (∀ v, y' v ∈ frameBox S.frameBoxRadius) → (∀ v, (γ v)⁻¹ * y' v ∈ frameBox S.frameBoxRadius) →
    ∀ {φ : (NumberField.InfinitePlace E → 𝔰.G₁) → ℂ}, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
    (∀ s y : NumberField.InfinitePlace E → 𝔰.G₁, (∀ v, s v ∈ besselFixer) → φ (s * y) = φ y) →
    (∀ y, φ y • BesselSystem.pairKernel S.besselSystem .cut γ y ≠ 0 →
      ∀ v, y v ∈ frameBox S.frameBoxRadius) →
    ‖∫ y, φ y • BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ ≤
      .ofReal √(∏ v, pairingSq v (γ v)) +
        ∫⁻ y, ‖φ y‖ₑ * ‖BesselSystem.pairKernel S.besselSystem .full γ y -
          BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ

/-- **The one-pairing bound with error factor and remainder** (the consumer form of the averaged
Theorem C, `New.Filling.HasOpenCellPairingAvg`): as `HasOpenCellPairing`, with the error term
multiplied by `∏_v Λ v (γ v)` and a remainder term, the integral of `φ · R γ` against the cut kernel.
At `Λ = 1`, `R = 0` it is `HasOpenCellPairing` (`HasOpenCellPairing.hasOpenCellPairingRem`). -/
def HasOpenCellPairingRem (pairingSq Λ : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ)
    (R : (NumberField.InfinitePlace E → 𝔰.G₁) → (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ) :
    Prop :=
  ∀ {γ y' : NumberField.InfinitePlace E → 𝔰.G₁},
    (∀ v, 0 < gramDiscReal (realFrameGram (γ v))) →
    (∀ v, y' v ∈ frameBox S.frameBoxRadius) → (∀ v, (γ v)⁻¹ * y' v ∈ frameBox S.frameBoxRadius) →
    ∀ {φ : (NumberField.InfinitePlace E → 𝔰.G₁) → ℂ}, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
    (∀ s y : NumberField.InfinitePlace E → 𝔰.G₁, (∀ v, s v ∈ besselFixer) → φ (s * y) = φ y) →
    (∀ y, φ y • BesselSystem.pairKernel S.besselSystem .cut γ y ≠ 0 →
      ∀ v, y v ∈ frameBox S.frameBoxRadius) →
    ‖∫ y, φ y • BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ ≤
      .ofReal √(∏ v, pairingSq v (γ v)) +
        .ofReal (∏ v, Λ v (γ v)) * (∫⁻ y, ‖φ y‖ₑ * ‖BesselSystem.pairKernel S.besselSystem .full γ y -
          BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ) +
      ‖∫ y, (φ y * R γ y) • BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ

/-- **The outer-tail bound on the remainder**: for the weights of `HasOpenCellPairing`, the remainder
term `‖∫ φ · R γ · K_cut‖` is at most half of `(∏_v pairingSq v (γ v))^(1/2)`. On paper this is the
`SchurLeOn` tail bound of the outer piece (`κ⋆ᵗ`); here it is an
input of the ledger. -/
def HasRemainderBound (pairingSq : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ)
    (R : (NumberField.InfinitePlace E → 𝔰.G₁) → (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ) :
    Prop :=
  ∀ {γ y' : NumberField.InfinitePlace E → 𝔰.G₁},
    (∀ v, 0 < gramDiscReal (realFrameGram (γ v))) →
    (∀ v, y' v ∈ frameBox S.frameBoxRadius) → (∀ v, (γ v)⁻¹ * y' v ∈ frameBox S.frameBoxRadius) →
    ∀ {φ : (NumberField.InfinitePlace E → 𝔰.G₁) → ℂ}, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
    (∀ s y : NumberField.InfinitePlace E → 𝔰.G₁, (∀ v, s v ∈ besselFixer) → φ (s * y) = φ y) →
    (∀ y, φ y • BesselSystem.pairKernel S.besselSystem .cut γ y ≠ 0 →
      ∀ v, y v ∈ frameBox S.frameBoxRadius) →
    ‖∫ y, (φ y * R γ y) • BesselSystem.pairKernel S.besselSystem .cut γ y‖ₑ ≤
      .ofReal (√(∏ v, pairingSq v (γ v)) / 2)

/-- The old pairing bound is the one with error factor `1` and no remainder. -/
lemma HasOpenCellPairing.hasOpenCellPairingRem {pairingSq : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ}
    (h : S.HasOpenCellPairing pairingSq) :
    S.HasOpenCellPairingRem pairingSq (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  intro γ y h_disc hy hγy φ hφ_meas hφ_le hφ_inv hφ_box
  simpa using h h_disc hy hγy hφ_meas hφ_le hφ_inv hφ_box

/-- No remainder satisfies the remainder bound. -/
lemma hasRemainderBound_zero (pairingSq : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ) :
    S.HasRemainderBound pairingSq (fun _ _ ↦ 0) := by
  intro γ y _ _ _ φ _ _ _ _
  simp

/-- **The open-cell ledger** of filling data: local constants `pairingSq v γ` with the pairing
bound with error factor `∏_v lam v` and remainder `rem` (`HasOpenCellPairingRem`), the outer-tail
bound on the remainder (`HasRemainderBound`), the bound `0 ≤ lam ≤ b ^ (k²)` (absorbed by the slack
`b ^ (k³ f)` of the cut error), and the product bound by
the orbit bound that `Size.lean` consumes. Instances: `openCellLedger_of_isQuartic` (old path, `n⁴`),
`OpenCellLedger.ofPairing₃` (new path, `n³`, `lam = 1`, no remainder) and
`OpenCellLedger.ofPairingRem₃` (averaged path). -/
class OpenCellLedger where
  /-- The squared local bound for one pairing at the place `v`. -/
  pairingSq : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ
  /-- The local error factor (`Λ_abs`). -/
  lam : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ
  /-- The remainder weight (outer pieces). -/
  rem : (NumberField.InfinitePlace E → 𝔰.G₁) → (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ
  /-- The pairing bound. -/
  hasOpenCellPairingRem : S.HasOpenCellPairingRem pairingSq lam rem
  /-- The outer-tail bound. -/
  hasRemainderBound : S.HasRemainderBound pairingSq rem
  lam_nonneg (v : NumberField.InfinitePlace E) (g : 𝔰.G₁) : 0 ≤ lam v g
  lam_le (v : NumberField.InfinitePlace E) (g : 𝔰.G₁) : lam v g ≤ S.b ^ (𝔰.k ^ 2)
  /-- The product of the local constants at a rational `γ` with `1 ≤ termDiscNorm γ` is at most
  `(ν σ / 2)²`, `ν = unipotentCovolume`, `σ = orbitBound ⊤ (termDiscNorm γ)`. -/
  prod_le [S.IsAdmissible] {γ : S.G E} (h_one_le : 1 ≤ S.termDiscNorm γ) :
    ∏ v, pairingSq v (S.ratToInf γ v) ≤
      (S.unipotentCovolume * S.orbitBound ⊤ (S.termDiscNorm γ) / 2) ^ 2

/-- A ledger from a pairing bound without error factor or remainder. -/
def OpenCellLedger.ofPairing (pairingSq : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ)
    (h : S.HasOpenCellPairing pairingSq)
    (prod_le : ∀ [S.IsAdmissible] {γ : S.G E}, 1 ≤ S.termDiscNorm γ →
      ∏ v, pairingSq v (S.ratToInf γ v) ≤
        (S.unipotentCovolume * S.orbitBound ⊤ (S.termDiscNorm γ) / 2) ^ 2) :
    S.OpenCellLedger where
  pairingSq := pairingSq
  lam _ _ := 1
  rem _ _ := 0
  hasOpenCellPairingRem := h.hasOpenCellPairingRem
  hasRemainderBound := S.hasRemainderBound_zero pairingSq
  lam_nonneg _ _ := zero_le_one
  lam_le _ _ := one_le_pow₀ S.one_le_b
  prod_le h_one_le := prod_le h_one_le

/-- The radius of the boxes is at least `b ^ (6 n + 2)`. -/
lemma pow_le_frameBoxRadius : S.b ^ (6 * 𝔰.n + 2) ≤ S.frameBoxRadius :=
  pow_right_mono₀ S.one_le_b (by linarith [S.ten_pow_five_le_varrho])

/-- The old pairing bound, with the constants `pairingBoundSq`. -/
lemma hasOpenCellPairing_pairingBoundSq :
    S.HasOpenCellPairing fun v γ ↦ pairingBoundSq γ (S.besselSystem v).deg S.frameBoxRadius
      (card (S.besselSystem v).Index) := by
  intro γ y' h_disc hy hγy φ hφ_meas hφ_le hφ_inv hφ_box
  classical
  exact (BesselSystem.enorm_integral_pairKernel_cut_le S.besselSystem h_disc hy hγy
    (fun _ ↦ S.pow_le_frameBoxRadius) hφ_meas hφ_le hφ_inv hφ_box).2

/-- **Old path.** Under the old size condition the open-cell ledger is the one of the source. -/
instance openCellLedger_of_isQuartic [S.IsQuartic] : S.OpenCellLedger :=
  OpenCellLedger.ofPairing S (fun v γ ↦ pairingBoundSq γ (S.besselSystem v).deg S.frameBoxRadius
    (card (S.besselSystem v).Index)) S.hasOpenCellPairing_pairingBoundSq fun h_one_le ↦
    prod_pairingBoundSq_le h_one_le

/-! ### The `n³` product bound -/

variable {S} {γ : S.G E}

variable (S) in
/-- The factor of the product of the `pairingBoundSq₃` at `S.ratToInf γ v` that does not depend on
`γ` (compare `pairingBoundConst`). -/
def pairingBoundConst₃ : ℝ :=
  ∏ v : NumberField.InfinitePlace E,
    (S.frameBoxRadius ^ (12 * 𝔰.n) / (∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2) ^ (10 ^ 15 * 𝔰.n) *
      S.frameBoxRadius ^ (10 ^ 15 * 𝔰.n ^ 2) *
      ((card (S.besselSystem v).Index : ℝ) ^ 2 / ((S.besselSystem v).deg * 𝔰.openCellConst *
        ((∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2 / 2) ^ (𝔰.k - 1)))

/-- The product of the `pairingBoundSq₃` is `pairingBoundConst₃ / x ^ (10¹⁵ n + (k - 1))` with
`x = termDiscNorm γ` (compare `prod_pairingBoundSq_eq`). -/
lemma prod_pairingBoundSq₃_eq :
    ∏ v : NumberField.InfinitePlace E,
        pairingBoundSq₃ (S.ratToInf γ v) (S.besselSystem v).deg S.frameBoxRadius
          (card (S.besselSystem v).Index) =
      S.pairingBoundConst₃ / S.termDiscNorm γ ^ (10 ^ 15 * 𝔰.n + (𝔰.k - 1)) := by
  rw [pairingBoundConst₃, termDiscNorm, ← prod_pow, ← prod_div_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [pairingBoundSq₃, gramDiscReal_realFrameGram_ratToInf]
  simp only [div_eq_mul_inv, mul_inv, mul_pow, pow_add, inv_pow]
  ring

/-- The exponent of `b` in one factor of `pairingBoundConst₃` is within the `n³` budget. -/
private lemma exponent₃_mul_le {n m : ℕ} (hn : 1 ≤ n) :
    (564 * n ^ 2 * (10 ^ 15 * n) + 37 * n * (10 ^ 15 * n ^ 2) + (92 * n ^ 2 + 184 * n ^ 3)) * m ≤
      10 ^ 5 * (10 ^ 13 * n ^ 3) * m := by
  have h_two : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have h1 : 564 * n ^ 2 * (10 ^ 15 * n) = 564 * 10 ^ 15 * n ^ 3 := by ring
  have h2 : 37 * n * (10 ^ 15 * n ^ 2) = 37 * 10 ^ 15 * n ^ 3 := by ring
  refine Nat.mul_le_mul_right _ ?_
  rw [h1, h2]
  omega

/-- One factor of `pairingBoundConst₃` (compare `pairingBoundConst_factor_le`). -/
private lemma pairingBoundConst₃_factor_le [S.IsAdmissible] (v : NumberField.InfinitePlace E) :
    (S.frameBoxRadius ^ (12 * 𝔰.n) / (∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2) ^ (10 ^ 15 * 𝔰.n) *
      S.frameBoxRadius ^ (10 ^ 15 * 𝔰.n ^ 2) *
      ((card (S.besselSystem v).Index : ℝ) ^ 2 / ((S.besselSystem v).deg * 𝔰.openCellConst *
        ((∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2 / 2) ^ (𝔰.k - 1))) ≤
    2 ^ 𝔰.k * S.b ^ (564 * 𝔰.n ^ 2 * (10 ^ 15 * 𝔰.n) + 37 * 𝔰.n * (10 ^ 15 * 𝔰.n ^ 2) +
        (92 * 𝔰.n ^ 2 + 184 * 𝔰.n ^ 3)) *
      (card (S.besselSystem v).Index ^ 2 / ((S.besselSystem v).deg * 𝔰.openCellConst *
        (∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (𝔰.k + 2 * (𝔰.ϱ - a))) ^ 2)) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_const : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  have h_radius : 0 < S.frameBoxRadius := pow_pos b_pos _
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 𝔰.k = k₀ + 1 := ⟨𝔰.k - 1, by grind [S.pow_three_le_k]⟩
  obtain ⟨h_lower, h_upper, h_local⟩ := prod_frameScaleSq_bounds (S := S) v
  set s : ℝ := ∏ a : Fin 𝔰.n, S.frameScaleSq v a
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h_lower
  have h_deg : 0 < (S.besselSystem v).deg := (S.besselSystem v).deg_pos
  have h_pos : 0 < ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (𝔰.k + 2 * (𝔰.ϱ - a)) :=
    prod_pos fun a _ ↦ pow_pos (div_pos ((even_two_mul _).pow_pos (by simp))
      (Nat.cast_pos.2 S.N_prime.pos)) _
  have h_box : S.frameBoxRadius ^ (12 * 𝔰.n) / s ^ 2 ≤ S.b ^ (564 * 𝔰.n ^ 2) := by
    grw [← h_lower, frameBoxRadius]
    exact le_of_eq (by field)
  have h_rad : S.frameBoxRadius ^ (10 ^ 15 * 𝔰.n ^ 2) = S.b ^ (37 * 𝔰.n * (10 ^ 15 * 𝔰.n ^ 2)) := by
    rw [frameBoxRadius, ← pow_mul]
  grw [h_box, h_local]
  rw [h_rad]
  calc
    _ = 2 ^ k₀ * (S.b ^ (564 * 𝔰.n ^ 2)) ^ (10 ^ 15 * 𝔰.n) *
        S.b ^ (37 * 𝔰.n * (10 ^ 15 * 𝔰.n ^ 2)) * s ^ 2 *
        (card (S.besselSystem v).Index ^ 2 /
          ((S.besselSystem v).deg * 𝔰.openCellConst * (s ^ 𝔰.k) ^ 2)) := by
      rw [hk₀, Nat.add_sub_cancel, div_pow]
      field
    _ ≤ 2 ^ 𝔰.k * (S.b ^ (564 * 𝔰.n ^ 2)) ^ (10 ^ 15 * 𝔰.n) *
        S.b ^ (37 * 𝔰.n * (10 ^ 15 * 𝔰.n ^ 2)) * (S.b ^ (46 * 𝔰.n ^ 2)) ^ 2 *
        (card (S.besselSystem v).Index ^ 2 /
          ((S.besselSystem v).deg * 𝔰.openCellConst * (s ^ 𝔰.k) ^ 2)) := by
      gcongr
      exacts [one_le_two, k₀.le_succ.trans_eq hk₀.symm]
    _ = _ := by
      simp only [pow_add, ← pow_mul]
      field

/-- `pairingBoundConst₃ ≤ 2 ^ (k f) τ d² / (deg c_G ^ f Λ²)` (compare `pairingBoundConst_le_mul`),
with the `n³` budget `pow_le_tailScale₃`. -/
lemma pairingBoundConst₃_le_mul [S.IsAdmissible] :
    S.pairingBoundConst₃ ≤ 2 ^ (𝔰.k * numInfPlaces E) * S.tailScale * (card S.BesselCoord ^ 2 /
      (S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E * S.frameScaleProd ^ 2)) := by
  have h_const : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  have h_radius : 0 < S.frameBoxRadius := pow_pos b_pos _
  have h_degree : 0 < ∏ v : NumberField.InfinitePlace E, (S.besselSystem v).deg :=
    S.besselDegree_pos
  let e : ℕ := 564 * 𝔰.n ^ 2 * (10 ^ 15 * 𝔰.n) + 37 * 𝔰.n * (10 ^ 15 * 𝔰.n ^ 2) +
    (92 * 𝔰.n ^ 2 + 184 * 𝔰.n ^ 3)
  have h_exponent : e * numInfPlaces E ≤ 10 ^ 5 * 𝔰.uexp₃ * numInfPlaces E :=
    exponent₃_mul_le 𝔰.ϱ.succ_pos
  refine (prod_le_prod₀ (fun v _ ↦ by
    have h_deg : 0 < (S.besselSystem v).deg := (S.besselSystem v).deg_pos
    positivity) fun v _ ↦ pairingBoundConst₃_factor_le v).trans ?_
  simp only [prod_mul_distrib, prod_div_distrib, prod_const, prod_pow, card_univ, ← pow_mul]
  rw [← Nat.cast_prod, ← Fintype.card_pi]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_tailScale₃ h_exponent) (by positivity))
      (div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg h_degree.le (by positivity)) (sq_nonneg _)))

/-- Compare `pairingBoundConst_le`. -/
lemma pairingBoundConst₃_le [S.IsAdmissible] :
    S.pairingBoundConst₃ ≤ (S.unipotentCovolume * S.tailScale ^ 2 / 2) ^ 2 *
      (S.mainSecondMoment / (S.pairCountScale * S.M ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k))) := by
  have hτ : 2 ≤ S.tailScale := two_le_tailScale
  have h_scale : 0 < S.frameScaleProd := S.frameScaleProd_pos
  have h_degree : 0 < S.besselDegree := S.besselDegree_pos
  have h_const : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  have h_volume : (0 : ℝ) < volÔ E := by rw [volÔ_eq]; positivity [rootDiscr_pos E]
  have h_moment : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_pairs : 0 < S.pairCountScale := pairCountScale_pos
  have hM : 2 ≤ S.M := two_le_M
  have hb : 0 < S.b := b_pos
  have h_small : S.b⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ S.one_le_b)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ S.tailScale * (card S.BesselCoord ^ 2 /
        (S.besselDegree * 𝔰.openCellConst ^ numInfPlaces E * S.frameScaleProd ^ 2)) *
        (2 ^ (𝔰.k * numInfPlaces E) *
          (S.pairCountScale * S.M ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k))) := by
      grw [pairingBoundConst₃_le_mul]
      exact le_of_eq (by ring)
    _ ≤ 2 * S.tailScale ^ 2 * S.unipotentCovolume ^ 2 * S.mainSecondMoment := by
      grw [two_pow_mul_pairCountScale_mul_le, IsAdmissible.scaledSiegelConst_le, h_small]
      exact le_of_eq (by field)
    _ ≤ _ := by
      have h_eight : 8 ≤ S.tailScale ^ 2 := by
        grw [← pow_le_tailScale₃ (S := S) (e := 1) one_le_tailScale_exponent, pow_one]
        nlinarith only [S.thousand_le_b]
      rw [div_pow, mul_pow, pow_right_comm]
      gcongr
      linarith [mul_le_mul_of_nonneg_left h_eight
        (by positivity : 0 ≤ S.tailScale ^ 2 * S.unipotentCovolume ^ 2)]

/-- **The `n³` product bound** (compare `prod_pairingBoundSq_le`): for `1 ≤ x = termDiscNorm γ`,
the product of the `pairingBoundSq₃` at `S.ratToInf γ v` is at most `(ν σ / 2)²`. Needs only
`pow_three_le_k`. -/
lemma prod_pairingBoundSq₃_le [S.IsAdmissible] (h_one_le : 1 ≤ S.termDiscNorm γ) :
    ∏ v : NumberField.InfinitePlace E,
        pairingBoundSq₃ (S.ratToInf γ v) (S.besselSystem v).deg S.frameBoxRadius
          (card (S.besselSystem v).Index) ≤
      (S.unipotentCovolume * S.orbitBound ⊤ (S.termDiscNorm γ) / 2) ^ 2 := by
  have h_const : 0 ≤ S.mainSecondMoment /
    (S.pairCountScale * S.M ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k)) :=
    div_nonneg mainSecondMoment_nonneg (mul_nonneg pairCountScale_pos.le (by positivity))
  have h_exponent : 𝔰.k ≤ 10 ^ 15 * 𝔰.n + (𝔰.k - 1) := by
    grind [𝔰.ϱ.succ_pos]
  calc
    _ ≤ (S.unipotentCovolume * S.tailScale ^ 2 / 2) ^ 2 *
        (S.mainSecondMoment / (S.pairCountScale * S.M ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k))) /
          S.termDiscNorm γ ^ 𝔰.k := by
      rw [prod_pairingBoundSq₃_eq]
      exact div_le_div₀ (by positivity) pairingBoundConst₃_le (by positivity)
        (pow_le_pow_right₀ h_one_le h_exponent)
    _ = _ := by
      rw [orbitBound_top, ← mul_assoc S.pairCountScale, ← div_div S.mainSecondMoment (_ * _),
        div_pow, div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg h_const (by positivity))]
      ring

/-! ### Theorem C: the pairing from covers by cut pieces -/

/-- `gramDiscReal` of the frame Gram matrix is unchanged by inversion. -/
lemma gramDiscReal_realFrameGram_inv (γ : 𝔰.G₁) :
    gramDiscReal (realFrameGram γ⁻¹) = gramDiscReal (realFrameGram γ) := by
  rw [realFrameGram, Filling.frameGram_inv]
  simp [gramDiscReal, frameDisc, leadingMinor, ← Matrix.conjTranspose_submatrix]

lemma pairingBoundSq₃_inv (γ : 𝔰.G₁) (deg ρ d : ℝ) :
    pairingBoundSq₃ γ⁻¹ deg ρ d = pairingBoundSq₃ γ deg ρ d := by
  simp only [pairingBoundSq₃, gramDiscReal_realFrameGram_inv]

variable (S) in
/-- **Averaged path.** A pairing bound with the `n³` constants `pairingBoundSq₃`, error factor `lam`
with `0 ≤ lam ≤ b ^ (k²)` and a remainder `rem` with the outer-tail bound gives an open-cell
ledger. -/
def OpenCellLedger.ofPairingRem₃ (lam : NumberField.InfinitePlace E → 𝔰.G₁ → ℝ)
    (rem : (NumberField.InfinitePlace E → 𝔰.G₁) → (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ)
    (h : S.HasOpenCellPairingRem (fun v γ ↦ pairingBoundSq₃ γ (S.besselSystem v).deg
      S.frameBoxRadius (card (S.besselSystem v).Index)) lam rem)
    (h_rem : S.HasRemainderBound (fun v γ ↦ pairingBoundSq₃ γ (S.besselSystem v).deg
      S.frameBoxRadius (card (S.besselSystem v).Index)) rem)
    (h_nonneg : ∀ v g, 0 ≤ lam v g) (h_le : ∀ v g, lam v g ≤ S.b ^ (𝔰.k ^ 2)) :
    S.OpenCellLedger where
  pairingSq v γ := pairingBoundSq₃ γ (S.besselSystem v).deg S.frameBoxRadius
    (card (S.besselSystem v).Index)
  lam := lam
  rem := rem
  hasOpenCellPairingRem := h
  hasRemainderBound := h_rem
  lam_nonneg := h_nonneg
  lam_le := h_le
  prod_le h_one_le := prod_pairingBoundSq₃_le h_one_le

/-- The error factor is absorbed by the slack of the cut error: for `γ` near with
`1 ≤ x = termDiscNorm γ`, `2 b ^ (k² f) · b ^ (-k³ f) ≤ orbitBound ⊤ x`. Compare
`IsNear.inv_pow_le_orbitBound`. -/
lemma IsNear.two_mul_pow_mul_inv_pow_le_orbitBound [S.IsAdmissible] (h_near : S.IsNear γ)
    (h_one_le : 1 ≤ S.termDiscNorm γ) :
    2 * S.b ^ (𝔰.k ^ 2 * numInfPlaces E) * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ ≤
      S.orbitBound ⊤ (S.termDiscNorm γ) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have hb4 : 4 ≤ S.b := by linarith [S.thousand_le_b]
  have hM : 2 ≤ S.M := two_le_M
  have h_pairs : 0 < S.pairCountScale := pairCountScale_pos
  have h_exponent : 1 + 2 * (𝔰.k ^ 2 * numInfPlaces E) + (23 * (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) +
      270 * 𝔰.n ^ 2 * numInfPlaces E * 𝔰.k) ≤ 𝔰.k ^ 3 * numInfPlaces E * 2 := by
    have hf : 1 ≤ numInfPlaces E := le_trans (by grind [S.pow_three_le_k]) S.k_le_f
    obtain ⟨k₀, hk₀ : 10 ^ 18 * (2 * 𝔰.ϱ + 2) ^ 3 + k₀ = 𝔰.k⟩ := S.pow_three_le_k.dest
    rw [← hk₀]
    lia
  grw [orbitBound_top, ← pairCountScale_le_mainSecondMoment, ← one_le_tailScale, one_pow, one_mul]
  refine le_sqrt_of_sq_le ?_
  have h_den : (S.M : ℝ) ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) * S.termDiscNorm γ ^ 𝔰.k ≤
      S.b ^ (23 * (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) + 270 * 𝔰.n ^ 2 * numInfPlaces E * 𝔰.k) := by
    grw [M_le_b_pow, h_near.termDiscNorm_le, ← pow_mul, ← pow_mul, ← pow_add]
  have h_den_pos : 0 < (S.M : ℝ) ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) * S.termDiscNorm γ ^ 𝔰.k := by
    positivity
  rw [div_mul_cancel_left₀ h_pairs.ne',
    ← one_div ((S.M : ℝ) ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) * S.termDiscNorm γ ^ 𝔰.k),
    le_div_iff₀ h_den_pos]
  have hbpos : 0 < S.b := by linarith
  calc (2 * S.b ^ (𝔰.k ^ 2 * numInfPlaces E) * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹) ^ 2 *
        ((S.M : ℝ) ^ (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) * S.termDiscNorm γ ^ 𝔰.k)
      ≤ (S.b * S.b ^ (2 * (𝔰.k ^ 2 * numInfPlaces E)) * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E * 2))⁻¹) *
          S.b ^ (23 * (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) + 270 * 𝔰.n ^ 2 * numInfPlaces E * 𝔰.k) := by
        rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (𝔰.k ^ 2 * _) 2]
        gcongr
        nlinarith
    _ = S.b ^ (1 + 2 * (𝔰.k ^ 2 * numInfPlaces E) + (23 * (2 * 𝔰.ϱ * numInfPlaces E * 𝔰.k) +
          270 * 𝔰.n ^ 2 * numInfPlaces E * 𝔰.k)) / S.b ^ (𝔰.k ^ 3 * numInfPlaces E * 2) := by
        rw [div_eq_mul_inv]; ring
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ hb h_exponent

end Filling

end New

end
