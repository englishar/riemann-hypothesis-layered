module

import Mathlib.Topology.Sheaves.Presheaf
public import Twist.New.Spanning.Frames.ShellsD
public import Strip.New.Spanning.Frames.BesselVector
public import Strip.New.Spanning.Unfolding.BesselLevelStructure
import Strip.New.Spanning.Frames.FiniteDepth
import Strip.New.Spanning.Frames.Gains
import Strip.New.Spanning.Frames.QuadricPlancherel
public import Strip.New.Spanning.Frames.FiniteShells
public import Twist.New.Spanning.Frames.FiniteDepth
public import Twist.New.Spanning.Frames.BesselVector
public import Twist.New.Spanning.Unfolding.BesselLevelStructure
public import Twist.New.Spanning.Frames.Densities
public import Twist.New.Spanning.Frames.Gains

/-! # `Strip.New.Spanning.Frames.FiniteShells`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Frames.FiniteShells`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Frames.FiniteShells` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ENNReal Fintype FloorGroups InnerProductSpace Subgroup
  IntegralPlace Place Set PlaceData Size SemilocalField QuotientGroup Finset

variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]

variable {F : PlaceData ι T (m + 1)} {x y : T.G} (Z : F.IntermediateGroup)

namespace IntegralPlace.IsLargeLatticeData

variable [h : IsLargeLatticeData F]

variable {j K : ℕ} (r t : ℕ) {p q : ℕ → Aˣ} {ξ : Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
  (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k)

/-- **The linear depth relation at the finite places.** As at ℂ (`New.Floors.RealPlaceLinearDepth`):
the dyadic shell of height `2 ^ t` is a shell with depth exponents `D = 100 n`, `Λ = 1000 n` (the
depth lemma `isShell_dyadicShell` has `(400 n², 1200 n²)`). Proved in
`Twist.New.Spanning.Frames.FiniteLinearDepth` (`New.Floors.finitePlaceLinearDepth`). -/
def _root_.New.Floors.FinitePlaceLinearDepth : Prop :=
  ∀ {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
    [Fintype ι] [DecidableEq ι] {m : ℕ} {T : 𝔰.Form A} [IsHermitianUnit T.splitGram]
    {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {j : ℕ}
    {p q : ℕ → Aˣ} {Γ : Gauge F} {α : Aˣ} {hα : (α : A) ∈ integers}
    {hα_star : star (α : A) = (α : A)},
    Γ = h.gauge α hα hα_star → Γ.IsHead j p → Γ.IsHead j q →
    (j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) → ∀ t : ℕ,
      Γ.IsShellD (100 * 𝔰.n) (1000 * 𝔰.n) j p q Z.besselVector (F.dyadicShell t) (2 ^ t)

/-- The linear depth relation at the finite places as a class (the name is historical). Its
instance `New.Floors.instFiniteSharpDepth` is declared in `Twist.New.Spanning.Frames.FiniteLinearDepth`,
from `New.Floors.finitePlaceLinearDepth`. -/
class _root_.New.Floors.FiniteSharpDepth : Prop where
  out : New.Floors.FinitePlaceLinearDepth

/-- The sum over the shells at the finite places. Let `F` be a large lattice datum with level unit
`g = F.levelUnit`, let `Γ = h.gauge α` be the gauge of scale `α`, let `p`, `q` be heads of length
`j ≤ 𝔰.ϱ` for `Γ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Let `f` lie below
the majorant `F.formMajorant` of `p`, `q` and the Bessel vector of `Z` and, if `e < 1`, have a
square at most `(e ^ s)²` times `Γ.weightedSquareProduct` at every position, where
`s = F.volumeExponent`. Under the linear depth
relation at the finite places (`New.Floors.FiniteSharpDepth`): `F.headDensity j p q` times the
integral of `f` is at most `min 1 e ^ r · Z.massRatio · Γ.loss ^ (10⁹ 𝔰.n³)`. -/
theorem lintegral_shells_le_sharp [FiniteSharpDepth] {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} (r : ℕ) {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) {α : Aˣ} {hα : (α : A) ∈ integers}
    {hα_star : star (α : A) = (α : A)} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {f : T.G → ℝ≥0∞} {e : ℝ≥0∞}
    (hf : ∀ {x : T.G}, f x ≤ F.formMajorant j p q Z.besselVector x)
    (he : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q Z.besselVector x) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 3) := by
  obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
  have h_exp4 : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent := by
    have h_card : 𝔰.k + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F.card_eq
    simp only [volumeExponent, blockRank, Fintype.card_fin]
    lia
  have h_exp : 2 * (100 * 𝔰.n) * (1 + 10 ^ 5 * 𝔰.n ^ 2) + r ≤ F.volumeExponent :=
    linear_volume_le _ _ _ 𝔰.ϱ.succ_pos h_exp4
  -- Each position lies in the dyadic shell of the denominator ideal of `(x - 1) / g`.
  have h_cover : f.support ⊆ ⋃ t : ℕ, F.dyadicShell t := by
    intro x hx
    obtain ⟨c, J, -, hJ_finite, -, -, h_den⟩ := exists_denominator_ideal (F := F) x
    have h_pos : x ∈ F.positions :=
      mem_positions_of_formMajorant_ne_zero Z (ne_bot_of_le_ne_bot hx hf)
    have hxJ : x ∈ F.idealShell J := ⟨h_pos, h_den⟩
    exact Set.mem_iUnion.2 ⟨Nat.clog 2 J.cardQuot, Set.mem_iUnion₂.2 ⟨J, ⟨hJ_finite, rfl⟩, hxJ⟩⟩
  -- The mass of floor `j`, bounded in the gauge of scale `1`, where the loss is `2`.
  have h_mass : F.FloorMassLe j (2 ^ (99 * (𝔰.n * 13))) 1 := by
    simpa [SemilocalField.volume_O, mul_assoc] using
      h.gauge.floorMassLe_one ⟨j, by lia⟩
  have one_le_mass : (1 : ℝ≥0∞) ≤ 2 ^ (99 * (𝔰.n * 13)) := one_le_pow₀ one_le_two
  have h_gain (he_lt : e < 1) (x : T.G) (hx : x ∈ F.positions) : f x ^ 2 ≤
      (2 ^ (99 * (𝔰.n * 13)) * e ^ F.volumeExponent) ^ 2 *
        Γ.weightedSquareProduct j p q Z.besselVector x := by
    grw [he he_lt x hx, ← one_le_mass, one_mul]
  have h_unit : F.shellNormalization Z.besselVector ≤ Z.massRatio := by
    simpa [shellNormalization, data_normalised, mul_comm] using pairingNormSq_mul_le_massRatio Z
  calc F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure
      ≤ 2 ^ (99 * (𝔰.n * 13)) * min 1 e ^ r *
          Γ.loss ^ (2 * (1000 * 𝔰.n) * (1 + 10 ^ 5 * 𝔰.n ^ 2) + 2 * 10 ^ 6 * 𝔰.n ^ 3 + 1) *
          F.shellNormalization Z.besselVector :=
        Γ.lintegral_le_of_shellsD (Nat.mul_pos (by norm_num) 𝔰.ϱ.succ_pos)
          (FiniteSharpDepth.out Z hΓ hp_head hq_head hg_size) h_cover
          (isCut_besselVector Z) hj hp_head hq_head h_mass one_le_mass (fun _ ↦ hf) h_gain h_exp
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (99 * (𝔰.n * 13) +
          (2 * (1000 * 𝔰.n) * (1 + 10 ^ 5 * 𝔰.n ^ 2) + 2 * 10 ^ 6 * 𝔰.n ^ 3 + 1)) := by
        grw [h_unit, Γ.two_le_loss]
        exact le_of_eq (by ring)
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 3) := by
        have hE := linear_loss_exponent_le_finite 𝔰.n 𝔰.ϱ.succ_pos
        gcongr
        all_goals first | exact Γ.one_le_loss | exact hE

/-- Let `F` be a large lattice datum, let `Z` be a group with `F.congruenceSubgroup` ≤ `Z` ≤ K,
where K is the integral unitary group, let `p`, `q` be any sequences of units of `A`, and let
`j ≤ 𝔰.ϱ`. Suppose `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k` for some `r`, so the rank `𝔰.k` is large. Then the majorant
`F.formMajorant j p q Z.besselVector` of the form of floor `j` has a finite integral over the group
`T.G` for `F.groupMeasure`. -/
theorem lintegral_formMajorant_ne_top {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} (r : ℕ) {p q : ℕ → Aˣ} (hj : j ≤ 𝔰.ϱ)
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G, F.formMajorant j p q Z.besselVector x ∂F.groupMeasure ≠ ∞ := by
  -- If the majorant is not identically zero, `exists_gauge_of_formMajorant_ne_zero` gives a gauge
  -- to which `lintegral_shells_le` applies with `e = 1`. Its bound is finite and
  -- `F.headDensity j p q ≠ 0`.
  by_cases! h_ne : ∀ x : T.G, F.formMajorant j p q Z.besselVector x = 0
  · simp [h_ne]
  obtain ⟨α, hα, hα_star, hp_head, hq_head, hg_size, -⟩ :=
    exists_gauge_of_formMajorant_ne_zero Z hj 0 p q h_ne
  set Γ : Gauge F := h.gauge α hα hα_star
  have h_bound : F.headDensity j p q *
      ∫⁻ x : T.G, F.formMajorant j p q Z.besselVector x ∂F.groupMeasure ≤
        min 1 (1 : ℝ≥0∞) ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) :=
    lintegral_shells_le Z r hj hr rfl hp_head hq_head hg_size le_rfl (by simp)
  have h_density : F.headDensity j p q ≠ 0 := by simp [headDensity, prod_eq_zero_iff]
  have h_finite : min 1 (1 : ℝ≥0∞) ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) ≠ ∞ := by
    simp [massRatio_ne_zero_and_ne_top, mul_eq_top, Γ.loss_ne_top]
  exact (lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top h_finite h_bound) h_density).ne

/-- Two units `ξ`, `β` of `A` have a common divisor `η` over the ring `R = P.integers` of integers.
That is, `ξ η⁻¹ ∈ R` and `η⁻¹ β ∈ R`. This `η` is a unit of `A` and is congruent to `ξ` modulo
`β R`: `η = ξ + c β` for some `c ∈ R`. -/
theorem exists_unit_common_divisor (ξ β : Aˣ) :
    ∃ η : Aˣ,
      ξ * η⁻¹.val ∈ P.integers ∧
      η⁻¹ * β.val ∈ P.integers ∧
      ∃ c ∈ P.integers, η = ξ + c * β := by
  -- For some integral idempotent `e`, `d = ξ - e (ξ - β)` divides `ξ = d x` and `β = d y`.
  obtain ⟨e, he_idem, ⟨x, hx, hξ⟩, he, y, hy, hβ⟩ :
      ∃ e : A, e * e = e ∧ (∃ x ∈ P.integers, ξ = (ξ - e * (ξ - β)) * x) ∧
        e ∈ P.integers ∧ ∃ y ∈ P.integers, β = (ξ - e * (ξ - β)) * y := by
    simpa using isValuationPair ξ.val β
  -- Since `e d = e β`, one has `d = ξ + (e - x e) β`, with inverse `ξ⁻¹ x`.
  have h_ed : e * (ξ - e * (ξ - β) : A) = e * β := by
    linear_combination (β - ξ : A) * he_idem
  have hd_eq : (ξ + (e - x * e) * β : A) = ξ - e * (ξ - β) := by
    linear_combination e * hξ + x * h_ed
  have hd_inv : (ξ - e * (ξ - β) : A) * (ξ⁻¹.val * x) = 1 := by
    linear_combination ξ.mul_inv - ξ⁻¹.val * hξ
  let η : Aˣ := .mkOfMulEqOne (ξ + (e - x * e) * β) (ξ⁻¹.val * x) (by rw [hd_eq, hd_inv])
  have hη_inv : η⁻¹.val = ξ⁻¹.val * x := rfl
  refine ⟨η, ?_, ?_, e - x * e, sub_mem he (mul_mem hx he), rfl⟩
  · rwa [hη_inv, Units.mul_inv_cancel_left]
  · have hy_eq : ξ⁻¹.val * x * β = y := by
      linear_combination (ξ⁻¹.val * x) * hβ + y * hd_inv
    rwa [hη_inv, hy_eq]

/-- The unit that gives the gain for the weights of `enorm_floorForm_le`. Let `F` be a large lattice
datum with level unit `g = F.levelUnit`, let `α` be a unit of `A` that is integral and fixed by the
involution, and measure sizes in the gauge `Γ = h.gauge α` of scale `α`. Let `p` be a head of length
`j ≤ ϱ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `1 / p i - 1 / q i` have size 1 for `i < j`. Let
the weight `ω` and the unit `ξ` be of one of two kinds: (a) `ω x = ψ (ξ h(f_j, x f_j))` for the
frame vector `f_j`, or (b) `ω = 1`, `j = i + 1` and `ξ = (1 / p i - 1 / q i) / g`. Then there are
units `η` and `w` such that `w`, `ξ w` and `ξ / η` are integral, at every position the square of
`F.formIntegrandL1Norm` for the Bessel vector of `Z` is at most
`(kernelBound / modulus η) ^ card F.FreeIndex` times `Γ.weightedSquareProduct`, and
`min 1 √(genIndex η) ^ 2` is at most `modulus w / modulus (α ^ (200 n²))`. Here `genIndex η` is the
inverse of the modulus of `η` and `kernelBound` is the constant in Plancherel's formula. -/
theorem exists_unit_formIntegrandL1Norm_sq_le {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {ξ : Aˣ} (hj : j ≤ 𝔰.ϱ) {α : Aˣ}
    (hα : (α : A) ∈ integers) (hα_star : star (α : A) = (α : A)) {ω : T.G → ℂ}
    (hp_head : (h.gauge α hα hα_star).IsHead j p)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ (h.gauge α hα hα_star).ofSize 1)
    (h_close : ∀ i < j, (p i)⁻¹.val - (q i)⁻¹.val ∈ (h.gauge α hα hα_star).ofSize 1)
    (hω :
      (ω = fun x : T.G ↦ P.ψ (ξ * (T.frameGram x.val.val).diag ⟨j, Nat.lt_succ_of_le hj⟩)) ∨
      ∃ i : ℕ, j = i + 1 ∧ ω = 1 ∧ ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) :
    ∃ η w : Aˣ,
      w.val ∈ integers ∧
      ξ * w.val ∈ integers ∧
      ξ * η⁻¹.val ∈ integers ∧
      (∀ x ∈ F.positions,
        F.formIntegrandL1Norm j p q Z.besselVector x ω ^ 2 ≤
          (P.kernelBound / P.modulus η) ^ card F.FreeIndex *
            (h.gauge α hα hα_star).weightedSquareProduct j p q Z.besselVector x) ∧
      min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2 ≤
        P.modulus w * P.modulus (α ^ (200 * 𝔰.n ^ 2))⁻¹.val := by
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  set Γ : Gauge F := h.gauge α hα hα_star
  set β : Aˣ := α ^ (200 * 𝔰.n ^ 2)
  have hβ : β.val ∈ integers := pow_mem hα _
  obtain rfl | ⟨i, hi, rfl, hξ⟩ := hω
  · -- Free head: `η ≡ ξ` modulo `β R`, so `ψ(ξ z) = ψ(η z)` whenever `β z ∈ R`; `w = β / η`.
    obtain ⟨η, hξη, hηβ, c, hc, hη⟩ :
        ∃ η : Aˣ, ξ * η⁻¹.val ∈ P.integers ∧ η⁻¹ * β.val ∈ P.integers ∧
          ∃ c ∈ P.integers, η = ξ + c * β :=
      exists_unit_common_divisor ξ β
    have hψ (z : A) (hz : z ∈ Γ.ofSize (200 * 𝔰.n ^ 2)) : P.ψ (ξ * z) = P.ψ (η * z) := by
      have hβz : P.ψ (c * (β * z)) = 1 := by
        simpa [mul_comm] using (self_dual (β * z)).2 hz c hc
      rw [hη, add_mul, P.ψ.map_add_eq_mul, mul_assoc, hβz, mul_one]
    have hwξ : ξ * (η⁻¹ * β).val ∈ integers := by simpa [mul_assoc] using mul_mem hξη hβ
    refine ⟨η, η⁻¹ * β, hηβ, hwξ, hξη,
      fun x hx ↦ Γ.formIntegrandL1Norm_sq_le_of_char h_cut hj hp_head hx hψ, ?_⟩
    grw [min_le_right, ← inv_modulus_eq_sqrt_genIndex_sq, ← map_mul]
    simp
  · -- Summed head: `η = ξ` and `w = β`, as `ξ` has size `2 ≤ 200 * 𝔰.n ^ 2`.
    have hξ_size : ξ.val ∈ Γ.ofSize (200 * 𝔰.n ^ 2) := by
      rw [hξ]
      exact mem_ofSize_mono (Γ.mul_mem_ofSize (hg_size (by lia)) (h_close i hi.ge))
    refine ⟨ξ, β, hβ, ?_, by simp,
      fun x hx ↦ Γ.formIntegrandL1Norm_sq_le_of_heads h_cut hj hp_head hx hi hξ, ?_⟩
    · have hβξ : β.val * ξ ∈ integers := hξ_size
      rwa [mul_comm]
    · simp [ENNReal.mul_inv_cancel, pow_le_one']

/-- If `ξ`, `w` are units of `A` with `w` and `ξ w` in `R = P.integers`, then `P.modulus w` is at
most the inverse of `denomIndex R ξ = [R : R ∩ ξ⁻¹ R]`. -/
theorem modulus_le_inv_denomIndex {ξ w : Aˣ} (hw : w.val ∈ P.integers)
    (hξw : ξ * w.val ∈ P.integers) :
    P.modulus w ≤ (denomIndex P.integers ξ.val : ℝ≥0∞)⁻¹ := by
  -- `w R` lies in `R ∩ ξ⁻¹ R`, whose volume is the inverse of its index in `R`.
  let L : AddSubgroup A := P.integers.toAddSubgroup.comap (AddMonoidHom.mulLeft ξ.val)
  have h_volume : volume ((L : Set A) ∩ P.integers.toAddSubgroup) =
      (denomIndex P.integers ξ.val : ℝ≥0∞)⁻¹ :=
    measure_inter_eq_inv_relIndex_add isCompact_O (isOpen_O.preimage (continuous_const_mul ξ.val))
      volume SemilocalField.volume_O
  rw [← h_volume]
  refine modulus_le_volume fun a ha ↦ ⟨?_, P.integers.mul_mem hw ha⟩
  change ξ.val * (w.val * a) ∈ integers
  rw [← mul_assoc]
  exact mul_mem hξw ha

/-- Let `ξ`, `η`, `w` be units of `A` with `w`, `ξ w` and `ξ / η` in `R`, and put
`e = √(genIndex η)`. If `min 1 e ^ 2 ≤ modulus w · L`, then `min 1 e ^ (t + 12)` is at most
`√(genIndex ξ) ^ t` times the sixth power of `L / denomIndex R ξ`, where
`denomIndex R ξ = [R : R ∩ ξ⁻¹ R]`. -/
theorem min_sqrt_genIndex_pow_le {ξ η w : Aˣ} {L : ℝ≥0∞} (t : ℕ) (hw : w.val ∈ P.integers)
    (hξw : ξ * w.val ∈ P.integers) (hξη : ξ * η⁻¹.val ∈ P.integers)
    (h_sq : min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2 ≤ P.modulus w * L) :
    min 1 (ENNReal.ofReal √(genIndex η.val)) ^ (t + 12) ≤
      ENNReal.ofReal √(genIndex ξ.val) ^ t * ((denomIndex P.integers ξ.val : ℝ≥0∞)⁻¹ * L) ^ 6 := by
  -- `ξ / η` is integral, so its index is at least 1.
  have h_index : genIndex η.val ≤ genIndex ξ.val :=
    calc genIndex η.val ≤ genIndex (ξ * η⁻¹.val) * genIndex η.val :=
        le_mul_of_one_le_left (genIndex_pos η).le (one_le_genIndex hξη (by simp))
      _ = genIndex ξ.val := by rw [← map_mul, η.inv_mul_cancel_right]
  calc _ = min 1 (ENNReal.ofReal √(genIndex η.val)) ^ t *
        (min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2) ^ 6 := by ring
    _ ≤ _ := by grw [h_sq, modulus_le_inv_denomIndex hw hξw, min_le_right, h_index]

/-- The bound for the form of floor `j ≤ 𝔰.ϱ`. Let `F` be a large lattice datum with level unit
`g = F.levelUnit`, let `Z` be an integral group that contains the congruence subgroup
K(g) = `F.congruenceSubgroup`, let `R` = `integers` be the ring of integers of `A`, let `p`, `q` be
sequences of units of `A`, and let `t + 10¹⁰ 𝔰.n⁴ ≤ 𝔰.k` and `10¹⁰ 𝔰.n⁴ ≤ K`. The weight `ω` and the
unit `ξ` are of one of two kinds: (a) `ω x = P.ψ (ξ ⟨f_j, x f_j⟩)` for the hermitian form of `T` and
the frame vector `f_j`, or (b) `ω = 1`, `j = i + 1` and `ξ = (1 / p i - 1 / q i) / g`. Then the form
`F.floorForm` of `p`, `q` and the Bessel vector of `Z` has norm at most the product of
`Z.massRatio = vol(Z) vol(K(g)) / F.unipotentMass ^ 2`, of `√(genIndex ξ) ^ t`, of the sixth power
of the inverse of `denomIndex R ξ = [R : R ∩ ξ⁻¹ R]`, of `(2 / P.modulus g) ^ K` and of the weights
`New.finHeadWeight K j` of `p` and `q`. -/
theorem enorm_floorForm_le [FiniteSharpDepth] {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
  (Z : F.IntermediateGroup)
    {j K : ℕ} (t : ℕ) {p q : ℕ → Aˣ} {ξ : Aˣ} (hj : j ≤ 𝔰.ϱ)
    (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k) {ω : T.G → ℂ} (hK : 10 ^ 10 * 𝔰.n ^ 3 ≤ K)
    (hω :
      -- free head: the weight is the character `ψ(ξ ·)` of the diagonal Gram entry of index `j`
      (ω = fun x : T.G ↦ P.ψ (ξ * (T.frameGram x.val.val).diag ⟨j, Nat.lt_succ_of_le hj⟩)) ∨
      -- summed head: no weight, and `ξ` is read off the last entries of the heads
      ∃ i : ℕ, j = i + 1 ∧ ω = 1 ∧ ξ.val = F.levelUnit⁻¹.val * ((p i)⁻¹.val - (q i)⁻¹.val)) :
    ‖F.floorForm j p q Z.besselVector ω‖ₑ ≤
      Z.massRatio *
        (ENNReal.ofReal √(genIndex ξ.val) ^ t * (denomIndex integers ξ.val : ℝ≥0∞)⁻¹ ^ 6 *
          (2 / P.modulus F.levelUnit) ^ K *
          ENNReal.ofReal (finHeadWeight K j p * finHeadWeight K j q)) := by
  -- Apply `lintegral_shells_le` in the gauge of `exists_gauge_of_formMajorant_ne_zero`, with the
  -- gain `e = √(genIndex η)` that the local theorems give for a suitable unit `η` dividing `ξ`;
  -- then trade `min 1 e ^ 12` for `(denomIndex R ξ)⁻¹ ^ 6`.
  have h_major {x : T.G} :
      F.formIntegrandL1Norm j p q Z.besselVector x ω ≤ F.formMajorant j p q Z.besselVector x :=
    (isCut_besselVector Z).formIntegrandL1Norm_le_formMajorant (by bound)
  by_cases! h_ne : ∀ x : T.G, F.formMajorant j p q Z.besselVector x = 0
  · grw [PlaceData.enorm_floorForm_le, h_major]
    simp [h_ne]
  obtain ⟨α, hα_mem, hα_star, hp_head, hq_head, hg_size, h_close, h_Lambda_pow⟩ :
      ∃ (α : Aˣ) (hα_mem : α.val ∈ integers) (hα_star : star α.val = α.val),
        let Γ : Gauge F := h.gauge α hα_mem hα_star
        Γ.IsHead j p ∧ Γ.IsHead j q ∧ (j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) ∧
        (∀ i : ℕ, i < j → (p i)⁻¹.val - (q i)⁻¹.val ∈ Γ.ofSize 1) ∧
        ∀ E : ℕ, 4 * E ≤ K → Γ.loss ^ E ≤
          (2 / P.modulus F.levelUnit) ^ K * ENNReal.ofReal
            (finHeadWeight K j p * finHeadWeight K j q) :=
    exists_gauge_of_formMajorant_ne_zero Z hj K p q h_ne
  set Γ : Gauge F := h.gauge α hα_mem hα_star
  let β : Aˣ := α ^ (200 * 𝔰.n ^ 2)
  obtain ⟨η, w, hw, hξw, hξη, h_local, h_md⟩ :
      ∃ η w : Aˣ, w.val ∈ integers ∧ ξ * w.val ∈ integers ∧ ξ * η⁻¹.val ∈ integers ∧
        (∀ x ∈ F.positions, F.formIntegrandL1Norm j p q Z.besselVector x ω ^ 2 ≤
          (P.kernelBound / P.modulus η) ^ card F.FreeIndex *
            Γ.weightedSquareProduct j p q Z.besselVector x) ∧
        min 1 (ENNReal.ofReal √(genIndex η.val)) ^ 2 ≤ P.modulus w * P.modulus β⁻¹.val :=
    exists_unit_formIntegrandL1Norm_sq_le Z hj hα_mem hα_star hp_head hg_size h_close hω
  set e : ℝ≥0∞ := ENNReal.ofReal √(genIndex η.val) with he
  set s : ℝ≥0∞ := ENNReal.ofReal √(genIndex ξ.val)
  set d : ℝ≥0∞ := (denomIndex integers ξ.val : ℝ≥0∞)⁻¹
  -- `P.kernelBound = 1`, so `P.kernelBound / modulus η = e ^ 2`.
  have h_gain (he_lt : e < 1) (x : T.G) (hx : x ∈ F.positions) :
      F.formIntegrandL1Norm j p q Z.besselVector x ω ^ 2 ≤
        (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q Z.besselVector x := by
    have h_kernel : P.kernelBound = 1 := by simp [data_normalised]
    have h_exp : F.volumeExponent ≤ card F.FreeIndex := tsub_le_self
    grw [h_local x hx, h_kernel, one_div, inv_modulus_eq_sqrt_genIndex_sq, pow_right_comm, ← he,
      pow_le_pow_right_of_le_one' he_lt.le h_exp]
  have hβ_md : P.modulus β⁻¹.val ≤ Γ.loss ^ (200 * 𝔰.n ^ 2) := by
    have h_one : β.val * β⁻¹.val ∈ integers := by simp
    exact Γ.modulus_le (200 * 𝔰.n ^ 2) β⁻¹ h_one
  have h_pow : min 1 e ^ (t + 12) ≤ s ^ t * (d * Γ.loss ^ (200 * 𝔰.n ^ 2)) ^ 6 :=
    min_sqrt_genIndex_pow_le t hw hξw hξη (h_md.trans (by grw [hβ_md]))
  -- The exponents of `Γ.loss` add up to at most `K / 4`.
  let E : ℕ := 200 * 𝔰.n ^ 2 * 6 + 10 ^ 9 * 𝔰.n ^ 3
  have hE : 4 * E ≤ K := by
    have h_sq : 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num)
    omega
  calc ‖F.floorForm j p q Z.besselVector ω‖ₑ
      ≤ F.headDensity j p q * ∫⁻ x : T.G,
        F.formIntegrandL1Norm j p q Z.besselVector x ω ∂F.groupMeasure :=
        PlaceData.enorm_floorForm_le ω
    _ ≤ min 1 e ^ (t + 12) * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 3) :=
        lintegral_shells_le_sharp Z (t + 12) hj (by lia) rfl hp_head hq_head hg_size h_major h_gain
    _ ≤ s ^ t * (d * Γ.loss ^ (200 * 𝔰.n ^ 2)) ^ 6 * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 3) := by
        grw [h_pow]
    _ = Z.massRatio * (s ^ t * d ^ 6 * Γ.loss ^ E) := by ring
    _ ≤ Z.massRatio * (s ^ t * d ^ 6 * (2 / P.modulus F.levelUnit) ^ K *
          ENNReal.ofReal (finHeadWeight K j p * finHeadWeight K j q)) := by
        grw [h_Lambda_pow E hE, ← mul_assoc (s ^ t * d ^ 6)]

/-- Let `R = P.integers` be the ring of integers of `A`. For a unit `c` of `A` with `c ∈ R` and
`c⁻¹ ∉ R`, the ideal `c R` consists of non-units of `R`, so the modulus of `c` is at most the volume
of the set of non-units. -/
theorem modulus_le_volume_nonunits {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
    (c : Aˣ) (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) :
    P.modulus c ≤ volume (P.integers \ P.intUnits) := by
  refine modulus_le_volume fun a ha ↦ ⟨mul_mem hc ha, ?_⟩
  rintro ⟨-, v, hv : v⁻¹.val ∈ integers, hcv : (v : A) = c * a⟩
  have h_inv : c⁻¹.val = a * v⁻¹.val := by grind [Units.mul_inv]
  have h_mem : a * v⁻¹.val ∈ integers := mul_mem ha hv
  exact hc_inv (by rwa [h_inv])

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
