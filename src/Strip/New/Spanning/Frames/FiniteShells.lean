module

import Mathlib.Topology.Sheaves.Presheaf
public import Strip.New.Spanning.Frames.Shells
public import Strip.New.Spanning.Frames.BesselVector
public import Strip.New.Spanning.Unfolding.BesselLevelStructure
import Strip.New.Spanning.Frames.FiniteDepth
import Strip.New.Spanning.Frames.Gains
import Strip.New.Spanning.Frames.QuadricPlancherel

/-!
# Shells, decay and mass at the finite places

The positions `x` are sorted by the ideal of the denominators of `(x - 1) / g`, and into dyadic
shells by its index. The sum over the shells gives the decay of the forms in the frequency and the
mass. Here `R = P.integers` is the ring of integers of `A`, `g = F.levelUnit` is the level unit of
the place datum `F`, `ϱ = 𝔰.ϱ`, `n = 𝔰.n = ϱ + 1` and `k = 𝔰.k`.

Notions from other files:
* `New.Floors.IntegralPlace.IsLargeLatticeData.gauge`: the gauge of scale `α`, for a unit `α` of `A`
  that is integral and fixed by the involution; size `j` means `α ^ j * x ∈ R`, and the loss is
  `2 / modulus α`.
* `New.Floors.Size.IsHead`: `p` is a head of length `j` if the inverses of the products
  `p 0 ⋯ p (l - 1)`, `l ≤ j`, have size 1.
* `New.Floors.PlaceData.HasDeepVector`: at a given position, every active point has a vector after
  the head of at least the given depth.
* `New.Floors.PlaceData.formIntegrandL1Norm`, `New.Floors.PlaceData.formMajorant`: the modulus of
  the integrand of the form of floor `j` at a position, and a majorant of it that does not depend on
  the weight.
* `New.Floors.PlaceData.IntermediateGroup`: an integral group `Z` that contains the congruence group
  `K(g) = F.congruenceSubgroup`.

## Main definitions and results

* `New.Floors.PlaceData.dyadicShell`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.isShell_dyadicShell`: the shells; each collects few
  ideals.
* `New.Floors.IntegralPlace.IsLargeLatticeData.lintegral_shells_le`: the sum over the shells.
* `New.Floors.IntegralPlace.IsLargeLatticeData.enorm_floorForm_le`: the decay in the frequency.
* `New.Floors.IntegralPlace.IsLargeLatticeData.setLIntegral_compl_congruenceSubgroup_le`,
  `New.Floors.IntegralPlace.IsLargeLatticeData.massIntegral_le_main_add_error`: the positions
  outside `K(g)` contribute little to the mass.

## Relation to the literature

See `Twist.New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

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

omit h in
/-- The shell of an ideal `J` of `R = P.integers`: the positions `x` for which `J` is the set of the
common denominators in `R` of the entries of `(x - 1) / g`, where `g = F.levelUnit`. -/
def _root_.New.Floors.PlaceData.idealShell (F : PlaceData ι T (m + 1)) (J : Ideal P.integers) :
    Set T.G :=
  {x ∈ F.positions |
    {ε : A | ε ∈ integers ∧
      ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers} =
    integers.subtype '' J}

omit h in
/-- For `x` in the group `T.G` and `g = F.levelUnit`, the common denominators in `R = P.integers` of
the entries of `(x - 1) / g` form a principal ideal `J = c R`, where `c ∈ R` is a unit of `A`, and
`J` has finite index `(modulus c)⁻¹`. -/
theorem exists_denominator_ideal (x : T.G) :
    ∃ (c : Aˣ) (J : Ideal P.integers),
      c.val ∈ integers ∧
      J.cardQuot ≠ 0 ∧
      J.cardQuot = (P.modulus c)⁻¹ ∧
      integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} ∧
      {ε : A | ε ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers} =
          integers.subtype '' J := by
  -- Take `c = t⁻¹` for the content `t` of the vector `D` that lists `1` and these entries.
  classical
  let D (i : Option (𝔰.BesselIndex × 𝔰.BesselIndex)) : A :=
    i.elim 1 (F.levelUnit⁻¹.val • (x.val.val - 1)).uncurry
  obtain ⟨t, -, -, -, ht⟩ :
      ∃ t : Aˣ, ∃ r ∈ intVectors integers _, r ⬝ᵥ D = t ∧
        ∀ ε : A, (∀ i, ε * D i ∈ integers) ↔ t * ε ∈ integers :=
    exists_content (i := none) isUnit_one
  have hc : t⁻¹.val ∈ integers := by simpa [D] using (ht t⁻¹.val).2 (by simp) none
  obtain ⟨J, hJ_ne, hJ, hJ_card⟩ :
      ∃ J : Ideal P.integers, J.cardQuot ≠ 0 ∧
        integers.subtype '' J = {ε : A | t⁻¹⁻¹.val * ε ∈ integers} ∧
        J.cardQuot = (P.modulus t⁻¹.val)⁻¹ :=
    exists_ideal_cardQuot_eq t⁻¹ hc
  -- A common denominator of `1` and the entries is an `ε` with `t ε` integral.
  have h_den (ε : A) :
      (ε ∈ integers ∧
        ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) ↔
      t * ε ∈ integers := by
    rw [← ht ε, Option.forall, Prod.forall]
    simp only [D, Option.elim, Function.uncurry, mul_one]
  refine ⟨t⁻¹, J, hc, hJ_ne, hJ_card, hJ, ?_⟩
  rw [hJ, inv_inv]
  exact Set.ext h_den

omit h in
/-- If the shell `F.idealShell J` has a point `x`, then `J = c R` for a unit `c` of `A` that lies in
`R = P.integers`, and the index of `J` is `(modulus c)⁻¹`. -/
theorem exists_generator_of_mem_idealShell {J : Ideal P.integers} {x : T.G}
    (hx : x ∈ F.idealShell J) :
    ∃ c : Aˣ,
      c.val ∈ integers ∧
      J.cardQuot = (P.modulus c)⁻¹ ∧
      integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} := by
  obtain ⟨c, J', hc, -, h_card, hJ', h_den'⟩ := exists_denominator_ideal (F := F) x
  obtain ⟨-, h_den⟩ := hx
  have h_image : integers.subtype '' (J' : Set P.integers) =
      integers.subtype '' (J : Set P.integers) := h_den'.symm.trans h_den
  obtain rfl : J' = J :=
    SetLike.coe_injective (integers.subtype_injective.image_injective h_image)
  exact ⟨c, hc, h_card, hJ'⟩

/-- An ideal of denominators of large index forces a deep vector. Let `F` be a large lattice datum
with level unit `g = F.levelUnit`, and let `Γ = h.gauge α` be the gauge of scale `α`. Let `p`, `q`
be heads of length `j` for `Γ`, and let `g⁻¹` have size 1 if `j ≠ 0`. Let `x` lie in the shell
`F.idealShell J` of the ideal `J` of `R = P.integers`. Suppose `σ < 1` and
`Γ.loss ^ (990 𝔰.n²) ≤ σ ^ (400 𝔰.n²) · J.cardQuot`. Then
`F.HasDeepVector j p q Z.besselVector x (σ²)⁻¹` holds: at every point `y` that is active at `x` for
the Bessel vector of `Z`, the depth `F.depth a y x` is at least `σ⁻²` for some index `a ≥ j`. -/
theorem hasDeepVector_of_mem_idealShell {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F}
    {α : Aˣ} {hα : α.val ∈ integers} {hα_star : star α.val = α} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1)
    {J : Ideal P.integers} {x : T.G} (hx : x ∈ F.idealShell J) {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ : Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) :
    F.HasDeepVector j p q Z.besselVector x (σ ^ 2)⁻¹ := by
  obtain ⟨c, -, h_card, hJ_eq⟩ :
      ∃ c : Aˣ, c.val ∈ integers ∧ J.cardQuot = (P.modulus c)⁻¹ ∧
        integers.subtype '' J = {ε : A | c⁻¹.val * ε ∈ integers} :=
    exists_generator_of_mem_idealShell hx
  obtain ⟨-, hx_den⟩ := hx
  have h_root : P.modulus c * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) := by
    obtain ⟨hc_ne_zero, hc_ne_top⟩ := modulus_ne_zero_and_ne_top c
    grw [hσ, h_card, mul_left_comm, ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, mul_one]
  have h_dvd (ε : A) (hε : ε ∈ integers)
      (h_den : ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) :
      c⁻¹.val * ε ∈ integers :=
    (hx_den.trans hJ_eq).subset ⟨hε, h_den⟩
  exact hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦
    exists_volume_stableProducts_le Z hΓ hp_head hq_head hg_size hσ_lt h_root h_dvd hy h_near_p
      h_near_q

/-- Let `F` be a large lattice datum, `Γ` a gauge and `J` an ideal of finite index of
`R = P.integers`. Then some gauge `Γ'` contains the shell `F.idealShell J` in `Γ'.positionsOfSize`:
for every position `x` in it, the matrix `(x - 1) / F.levelUnit` has size 1 for `Γ'`. Moreover
`Γ'.loss ≤ Γ.loss · J.cardQuot²`, where `J.cardQuot = [R : J]`. -/
theorem exists_gauge_idealShell_subset {F : PlaceData ι T (m + 1)} [h : IsLargeLatticeData F]
    (Γ : Gauge F) {J : Ideal P.integers} (hJ : J.cardQuot ≠ 0) :
    ∃ Γ' : Gauge F, F.idealShell J ⊆ Γ'.positionsOfSize ∧ Γ'.loss ≤ Γ.loss * J.cardQuot ^ 2 := by
  obtain h_empty | ⟨x₀, hx₀⟩ := (F.idealShell J).eq_empty_or_nonempty
  · exact ⟨Γ, by simp [h_empty], le_mul_of_one_le_right' (one_le_pow₀ (by exact_mod_cast hJ.pos))⟩
  -- In the gauge of scale `star c * c` the matrices `(x - 1) / F.levelUnit` have size 1, and its
  -- `loss` is `2 / modulus c ^ 2 = 2 [R : J] ^ 2`.
  obtain ⟨c, hc, h_card, hJ_eq⟩ := exists_generator_of_mem_idealShell hx₀
  have hc_star : star c.val ∈ integers := isAdelic.toIsStarStable.star_mem hc
  refine ⟨h.gauge (star c * c) (mul_mem hc_star hc),
    fun x ⟨hx_pos, hx_den⟩ ↦ ⟨hx_pos, fun i k ↦ ?_⟩, ?_⟩
  · simpa [mul_assoc] using
      mul_mem hc_star (((hx_den.trans hJ_eq).superset (by simp : c.val ∈ _)).2 i k)
  · grw [h_card, ← Γ.two_le_loss]
    simp [div_eq_mul_inv, sq, ENNReal.mul_inv]

omit h in
/-- The dyadic shell of height `2 ^ t`: the positions for which `2 ^ t` is the least of `1, 2, 4, …`
that bounds the index of the ideal of the common denominators of the entries of `(x - 1) / g`. -/
def _root_.New.Floors.PlaceData.dyadicShell (F : PlaceData ι T (m + 1)) (t : ℕ) : Set T.G :=
  ⋃ J ∈ {J : Ideal P.integers | J.cardQuot ≠ 0 ∧ Nat.clog 2 J.cardQuot = t}, F.idealShell J

/-- For `N ≠ 0`, the least power of two that is at least `N` is at most `2 N`. -/
theorem two_pow_clog_le_two_mul {N : ℕ} (hN : N ≠ 0) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  obtain rfl | h_one := (Nat.one_le_iff_ne_zero.2 hN).eq_or_lt
  · simp
  · have h_pred : 2 ^ (Nat.clog 2 N).pred < N := Nat.pow_pred_clog_lt_self 2 h_one
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h_one), pow_succ']
    omega

variable (Γ) in
/-- Let `F` be a large lattice datum and `Γ` a gauge. Then the dyadic shell `F.dyadicShell t` lies
in the union of `Γ'.positionsOfSize` over at most `2 (2 ^ t) ^ (9 n)` gauges `Γ'`, each with
`Γ'.loss ≤ Γ.loss (2 ^ t)²`. -/
private theorem exists_cover_dyadicShell :
    ∃ 𝒢 : Finset (Gauge F), (#𝒢 : ℝ≥0∞) ≤ 2 * (2 ^ t) ^ (9 * 𝔰.n) ∧
      F.dyadicShell t ⊆ ⋃ Γ' ∈ 𝒢, Γ'.positionsOfSize ∧
      ∀ Γ' ∈ 𝒢, Γ'.loss ≤ Γ.loss * (2 ^ t) ^ 2 := by
  classical
  have h_one_le : (1 : ℝ≥0∞) ≤ 2 ^ t := one_le_pow₀ one_le_two
  -- Take one gauge `G J` for each of the finitely many ideals of index at most `2 ^ t`.
  obtain ⟨h_zeta, hm : m < 9 * 𝔰.n, -⟩ := h.zeta_le_and_le_card
  -- As `idealZeta P.integers m ≤ 2`, at most `2 (2 ^ t) ^ m` ideals have index at most `2 ^ t`.
  have h_zeta_two : idealZeta P.integers m ≤ 2 := le_two_of_pow_le_ofReal h_zeta
  have h_ne_zero : ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m ≠ 0 := by simp
  obtain ⟨h_finite, h_card⟩ :
      ∃ h_finite : {J : {J : Ideal P.integers // J.cardQuot ≠ 0} |
          ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m ≤ (J.val.cardQuot : ℝ≥0∞)⁻¹ ^ m}.Finite,
        (#h_finite.toFinset : ℝ≥0∞) ≤ 2 / ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m :=
    ENNReal.finset_card_const_le_le_of_tsum_le ofNat_ne_top h_zeta_two h_ne_zero
  have h_gauge (J : {J : Ideal P.integers // J.cardQuot ≠ 0}) :
      ∃ Γ' : Gauge F, F.idealShell J.val ⊆ Γ'.positionsOfSize ∧
        Γ'.loss ≤ Γ.loss * J.val.cardQuot ^ 2 :=
    exists_gauge_idealShell_subset Γ J.prop
  choose G hG_subset hG_scale using h_gauge
  let S : Finset {J : Ideal P.integers // J.cardQuot ≠ 0} :=
    {J ∈ h_finite.toFinset | J.val.cardQuot ≤ 2 ^ t}
  have hS_card : (#S : ℝ≥0∞) ≤ 2 * (2 ^ t) ^ m :=
    calc (#S : ℝ≥0∞) ≤ #h_finite.toFinset := Nat.cast_le.2 (card_filter_le _ _)
      _ ≤ 2 / ((2 : ℝ≥0∞) ^ t)⁻¹ ^ m := h_card
      _ = 2 * (2 ^ t) ^ m := by rw [div_eq_mul_inv, ← ENNReal.inv_pow, inv_inv]
  have hS_cover : F.dyadicShell t ⊆ ⋃ Γ' ∈ S.image G, Γ'.positionsOfSize := by
    intro x hx
    obtain ⟨J, ⟨hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
    have h_le : J.cardQuot ≤ 2 ^ Nat.clog 2 J.cardQuot := Nat.le_pow_clog one_lt_two _
    have h_mem : (⟨J, hJ⟩ : {J : Ideal P.integers // J.cardQuot ≠ 0}) ∈ h_finite.toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      gcongr
      exact_mod_cast h_le
    exact Set.mem_biUnion (mem_image_of_mem G (mem_filter.2 ⟨h_mem, h_le⟩))
      (hG_subset ⟨J, hJ⟩ hxJ)
  have hS_scale (Γ' : Gauge F) (hΓ' : Γ' ∈ S.image G) : Γ'.loss ≤ Γ.loss * (2 ^ t) ^ 2 := by
    obtain ⟨J, hJ, rfl⟩ := mem_image.1 hΓ'
    have h_le : (J.val.cardQuot : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast (mem_filter.1 hJ).2
    grw [hG_scale J, h_le]
  have h_few : (#(S.image G) : ℝ≥0∞) ≤ 2 * (2 ^ t) ^ (9 * 𝔰.n) := by
    grw [card_image_le, hS_card, pow_le_pow_right₀ h_one_le hm.le]
  exact ⟨S.image G, h_few, hS_cover, hS_scale⟩

/-- Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Γ = h.gauge α` be the
gauge of scale `α`, let `p`, `q` be heads of length `j` for `Γ`, and let `g⁻¹` have size 1
unless `j = 0`. Then `F.dyadicShell t` is a shell of height `2 ^ t` for the Bessel vector of `Z`: it
is covered by the position balls of few gauges `Γ'` with `Γ'.loss ≤ Γ.loss (2 ^ t)²`, and a large
height forces a deep vector. -/
theorem isShell_dyadicShell {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F} {α : Aˣ}
    {hα : α.val ∈ integers} {hα_star : star α.val = α} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) (t : ℕ) :
    Γ.IsShell j p q Z.besselVector (F.dyadicShell t) (2 ^ t) := by
  classical
  have h_one_le : (1 : ℝ≥0∞) ≤ 2 ^ t := one_le_pow₀ one_le_two
  refine ⟨h_one_le, by finiteness, exists_cover_dyadicShell t Γ,
    fun x hx σ hσ_lt hσ ↦ ?deep_vector⟩
  case deep_vector =>
    -- The index of the ideal is at least half the height; one factor `Γ.loss ≥ 2` pays for this.
    obtain ⟨J, ⟨hJ, rfl⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
    have h_half : (2 : ℝ≥0∞) ^ Nat.clog 2 J.cardQuot ≤ 2 * J.cardQuot := by
      exact_mod_cast two_pow_clog_le_two_mul hJ
    have h_double : 2 * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) :=
      calc _ ≤ Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n) + 1) := by grw [Γ.two_le_loss, pow_succ']
        _ ≤ Γ.loss ^ (1200 * 𝔰.n ^ 2) := pow_le_pow_right₀ Γ.one_le_loss (by lia)
        _ ≤ 2 * (σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot) := by grw [hσ, h_half, mul_left_comm]
    have h_large : Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) * J.cardQuot := by
      rwa [ENNReal.mul_le_mul_iff_right two_ne_zero ofNat_ne_top] at h_double
    exact hasDeepVector_of_mem_idealShell Z hΓ hp_head hq_head hg_size hxJ hσ_lt h_large

/-- The sum over the shells at the finite places. Let `F` be a large lattice datum with level unit
`g = F.levelUnit`, let `Γ = h.gauge α` be the gauge of scale `α`, let `p`, `q` be heads of length
`j ≤ 𝔰.ϱ` for `Γ`, let `g⁻¹` have size 1 if `j ≠ 0`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Let `f` lie below
the majorant `F.formMajorant` of `p`, `q` and the Bessel vector of `Z` and, if `e < 1`, have a
square at most `(e ^ s)²` times `Γ.weightedSquareProduct` at every position, where
`s = F.volumeExponent`. Then `F.headDensity j p q` times the integral of `f` is at most
`min 1 e ^ r · Z.massRatio · Γ.loss ^ (10⁹ 𝔰.n⁴)`. -/
theorem lintegral_shells_le {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {j : ℕ} (r : ℕ) {p q : ℕ → Aˣ} {Γ : Gauge F} (hj : j ≤ 𝔰.ϱ)
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) {α : Aˣ} {hα : (α : A) ∈ integers}
    {hα_star : star (α : A) = (α : A)} (hΓ : Γ = h.gauge α hα hα_star)
    (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {f : T.G → ℝ≥0∞} {e : ℝ≥0∞}
    (hf : ∀ {x : T.G}, f x ≤ F.formMajorant j p q Z.besselVector x)
    (he : e < 1 → ∀ x ∈ F.positions,
      f x ^ 2 ≤ (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct j p q Z.besselVector x) :
    F.headDensity j p q * ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
  obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
  have h_exp : 9 * 10 ^ 7 * 𝔰.n ^ 4 + r ≤ F.volumeExponent := by
    have h_card : 𝔰.k + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F.card_eq
    simp only [volumeExponent, blockRank, Fintype.card_fin]
    lia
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
      ≤ 2 ^ (99 * (𝔰.n * 13)) * min 1 e ^ r * Γ.loss ^ (4 * 10 ^ 8 * 𝔰.n ^ 4) *
          F.shellNormalization Z.besselVector :=
        Γ.lintegral_le_of_shells (isShell_dyadicShell Z hΓ hp_head hq_head hg_size) h_cover
          (isCut_besselVector Z) hj hp_head hq_head h_mass one_le_mass (fun _ ↦ hf) h_gain h_exp
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (99 * (𝔰.n * 13) + 4 * 10 ^ 8 * 𝔰.n ^ 4) := by
        grw [h_unit, Γ.two_le_loss]
        exact le_of_eq (by ring)
    _ ≤ min 1 e ^ r * Z.massRatio * Γ.loss ^ (10 ^ 9 * 𝔰.n ^ 4) := by
        gcongr
        · exact Γ.one_le_loss
        · lia

/-- Let `Q` be at most the index of every proper ideal of finite index of the ring of integers `R`.
A unit `c` of `A` with `c ∈ R` and `c⁻¹ ∉ R` has modulus at most `Q⁻¹`: it generates a proper ideal
of index `(modulus c)⁻¹`. -/
theorem modulus_le_inv_of_le_cardQuot {A : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A]
    {Q : ℕ} (hQ_le : ∀ I : Ideal P.integers, I ≠ ⊤ → I.cardQuot ≠ 0 → Q ≤ I.cardQuot) (c : Aˣ)
    (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) : P.modulus c ≤ (Q : ℝ≥0∞)⁻¹ := by
  obtain ⟨I, hI_ne, hI_eq, hI_card⟩ : ∃ I : Ideal P.integers, I.cardQuot ≠ 0 ∧
      integers.subtype '' I = {x : A | c⁻¹.val * x ∈ integers} ∧ I.cardQuot = (P.modulus c)⁻¹ :=
    exists_ideal_cardQuot_eq c hc
  have h_proper : I ≠ ⊤ := by
    rintro rfl
    -- `1` lies in the image of the whole ring, which is the set of `x` with `c⁻¹ * x` integral.
    have h_one : (1 : A) ∈ {x : A | c⁻¹.val * x ∈ integers} := hI_eq.le ⟨1, Submodule.mem_top, rfl⟩
    exact hc_inv (by simpa using h_one)
  rw [ENNReal.le_inv_iff_le_inv, ← hI_card]
  exact_mod_cast hQ_le I h_proper hI_ne

/-- Let `R = P.integers` be the ring of integers of `A`. A unit `c` of `A` with `c ∈ R` and
`c⁻¹ ∉ R` has modulus at most `1 / 2`. -/
theorem modulus_le_half {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] (c : Aˣ)
    (hc : c.val ∈ P.integers) (hc_inv : c⁻¹.val ∉ P.integers) : P.modulus c ≤ 2⁻¹ := by
  have h_two (I : Ideal P.integers) (h_proper : I ≠ ⊤) (h_finite : I.cardQuot ≠ 0) :
      2 ≤ I.cardQuot :=
    (Nat.two_le_iff _).2 ⟨h_finite, mt Submodule.cardQuot_eq_one_iff.1 h_proper⟩
  exact_mod_cast modulus_le_inv_of_le_cardQuot h_two c hc hc_inv

/-- Let `F` be a large lattice datum with level unit `g` and congruence subgroup
K(g) = `F.congruenceSubgroup`, let `Z` be an integral group that contains K(g), and let `e` bound
the modulus of every integral unit of `A` whose inverse is not integral. If the point `x` of the
group `T.G` is not in K(g), every point `y` that is active at `x` has an index `a` with
`e⁻¹ ≤ F.depth a y x`. -/
theorem hasDeepVector_of_notMem_congruenceSubgroup {F : PlaceData ι T (m + 1)} {x : T.G}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {e : ℝ≥0∞}
    (he : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ e)
    (hx : x ∉ F.congruenceSubgroup) :
    F.HasDeepVector 0 1 1 Z.besselVector x e⁻¹ := by
  -- Otherwise each set `F.stableProducts a y x` contains a unit of `R`, and `(x - 1) / g` is
  -- integral.
  refine hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦ ?_
  by_contra! h_big : ∀ a : Fin 𝔰.ϱ, 0 ≤ a.val → e < volume (F.stableProducts a y x)
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  have h_unit (a : Fin 𝔰.ϱ) (ha : 0 ≤ a.val) :
      ∃ c : Aˣ, ↑c ∈ F.stableProducts a y x ∧ ↑c⁻¹ ∈ Γ.ofSize 1 := by
    obtain ⟨c, hc, hc_mem, hc_vol⟩ : ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a y x ∧
        volume (F.stableProducts a y x) ≤ P.modulus c :=
      exists_unit_mem_stableProducts Z a x hy
    have hc_inv : c⁻¹.val ∈ integers := by
      by_contra h_not
      exact (h_big a ha).not_ge (hc_vol.trans (he c hc h_not))
    exact ⟨c, hc_mem, by simpa [Γ] using hc_inv⟩
  have h_size : Γ.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ.hasMatrixSize_sub_one_of_stableProducts Γ h_head h_head (hM := by simp) (hS := by simp)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z hy) h_near_p h_near_q h_unit
  -- In the gauge of scale `1` every size means integral.
  have h_int : IsIntMatrix integers (F.levelUnit⁻¹.val • (x.val.val - 1)) := fun i k ↦ by
    have h_entry : (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ Γ.ofSize (99 * 𝔰.n) := h_size i k
    simpa [Γ] using h_entry
  obtain ⟨h_gram : IsUnimodular integers T.splitGram, -, hg : F.levelUnit.val ∈ integers, -⟩ :=
    h.integral_data
  exact hx (h_gram.mem_unitaryLevel hg h_int)

/-- Let `F` be a large lattice datum with congruence group K(g) = `F.congruenceSubgroup`, and let
`Z` be a group with K(g) ≤ `Z` ≤ K. Let `e` bound `P.modulus c` for every unit `c` of `A` in
`integers` whose inverse is not in `integers`, and let `r + 10⁸ 𝔰.n⁴ ≤ 𝔰.k`. Then the majorant
`F.formMajorant 0 1 1 Z.besselVector` has integral at most
`min 1 e ^ r · Z.massRatio · 2 ^ (10⁹ 𝔰.n⁴)` outside K(g). -/
theorem setLIntegral_compl_congruenceSubgroup_le_pow {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {e : ℝ≥0∞}
    (he : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ e) {r : ℕ}
    (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * 2 ^ (10 ^ 9 * 𝔰.n ^ 4) := by
  -- Sum over the shells in the gauge of scale `1`, where `Γ.loss = 2`. Outside K(g) there is a
  -- vector of depth at least `e⁻¹`, which gives the gain `e ^ F.volumeExponent`.
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  let f : T.G → ℝ≥0∞ :=
    (F.congruenceSubgroup : Set T.G)ᶜ.indicator (F.formMajorant 0 1 1 Z.besselVector)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  have h_gain (_ : e < 1) (x : T.G) (hx : x ∈ F.positions) :
      f x ^ 2 ≤ (e ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 Z.besselVector x := by
    by_cases hx_level : x ∈ F.congruenceSubgroup
    · simp [f, hx_level]
    · simpa [f, hx_level] using Γ.formMajorant_zero_sq_le_of_hasDeepVector (isCut_besselVector Z)
        hx (hasDeepVector_of_notMem_congruenceSubgroup Z he hx_level)
  have h_major {x : T.G} : f x ≤ F.formMajorant 0 1 1 Z.besselVector x :=
    Set.indicator_le_self _ _ x
  have h_shell : ∫⁻ x : T.G, f x ∂F.groupMeasure ≤
      min 1 e ^ r * Z.massRatio * 2 ^ (10 ^ 9 * 𝔰.n ^ 4) := by
    simpa [headDensity, Γ] using lintegral_shells_le Z r bot_le hr (Γ := Γ) rfl
      h_head h_head (fun h_ne ↦ absurd rfl h_ne) h_major h_gain
  have h_meas : MeasurableSet (F.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  rwa [lintegral_indicator h_meas.compl] at h_shell

/-- **Outside the congruence subgroup.** Let `F` be a large lattice datum with congruence group
K(g) = `F.congruenceSubgroup`, and let `Z` be a group with K(g) ≤ Z ≤ K, where K is the integral
unitary group. Let `Q ≥ 2` be such that every unit `c` of `A` with `c ∈ R` and `c⁻¹ ∉ R` has modulus
at most `Q⁻¹`. If `t + 2 · 10⁹ n⁴ ≤ k`, where n = `𝔰.n` and k = `𝔰.k`, then the integral of
`F.formMajorant 0 1 1 Z.besselVector` over the complement of K(g), against `F.groupMeasure`, is at
most `Q⁻¹ ^ t * Z.massRatio`. -/
theorem setLIntegral_compl_congruenceSubgroup_le {F : PlaceData ι T (m + 1)}
    (Z : F.IntermediateGroup) [h : IsLargeLatticeData F] {Q : ℝ≥0∞} {t : ℕ} (hQ_two : 2 ≤ Q)
    (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
      Q⁻¹ ^ t * Z.massRatio := by
  let N : ℕ := 10 ^ 9 * 𝔰.n ^ 4
  have h_shell : ∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
      F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
        min 1 Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N :=
    setLIntegral_compl_congruenceSubgroup_le_pow Z hQ (by lia)
  -- The spare powers of `Q⁻¹ ≤ 2⁻¹` absorb `2 ^ N`.
  have h_two : Q⁻¹ * 2 ≤ 1 := by grw [hQ_two, ENNReal.inv_mul_le_one]
  calc _ ≤ Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N := by grw [h_shell, min_le_right]
    _ = Q⁻¹ ^ t * Z.massRatio * (Q⁻¹ * 2) ^ N := by
      rw [pow_add, mul_pow, mul_right_comm (Q⁻¹ ^ t), mul_assoc]
    _ ≤ Q⁻¹ ^ t * Z.massRatio := by grw [h_two, one_pow, mul_one]

/-- Let `F` be a large lattice datum with congruence group K(g) = `F.congruenceSubgroup`, where
`g = F.levelUnit`, and let `Z` be a group with K(g) ≤ `Z` ≤ K. Let `vol` be the Haar measure
`F.groupMeasure`. Let `Q ≥ 2` be such that `Q⁻¹` bounds `P.modulus c` for every unit `c` of `A` in
`integers` whose inverse is not in `integers`, and let `t + 2 · 10⁹ 𝔰.n⁴ ≤ 𝔰.k`. Then
`F.massIntegral Z = ∫_G |∫_Z extendedBesselChar g (y x y⁻¹) dy|² dx` is at most `vol(Z) vol(K(g))`
times the sum of `vol(Z)`, which comes from K(g), and the error `Q⁻¹ ^ t`, which comes from its
complement. The function `extendedBesselChar g` is `New.Floors.IntegralPlace.extendedBesselChar
F.levelUnit`. -/
theorem massIntegral_le_main_add_error {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup)
    [h : IsLargeLatticeData F] {Q : ℝ≥0∞} {t : ℕ} (hQ_two : 2 ≤ Q)
    (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 2 * 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k) :
    F.massIntegral Z ≤
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
  have h_ker : F.IsPairingKernel 0 (frameCorrelation Z.besselVector 1) 1 :=
    h.gauge.isPairingKernel_frameCorrelation_one (isCut_besselVector Z) 0
  have h_meas : MeasurableSet (F.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  have h_integrand (x : T.G) :
      ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2 ≤
        F.formMajorant 0 1 1 Z.besselVector x * F.unipotentMass ^ 2 := by
    rw [formMajorant_zero_eq]
    grw [(enorm_integral_extendedBesselChar_eq_enorm_mul Z).le, h_ker.enorm_partialCorrelation_le,
      mul_pow]
  have h_cancel : Z.massRatio * F.unipotentMass ^ 2 =
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup := by
    rw [IntermediateGroup.massRatio, ENNReal.div_mul_cancel (by simp) (by simp)]
  calc F.massIntegral Z
      ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          (∫⁻ x : T.G in (F.congruenceSubgroup : Set T.G)ᶜ,
            F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure) * F.unipotentMass ^ 2 := by
        grw [massIntegral, ← lintegral_add_compl _ h_meas,
          setLIntegral_congruenceSubgroup_integral_sq,
          setLIntegral_mono' h_meas.compl fun x _ ↦ h_integrand x]
        rw [lintegral_mul_const' _ _ (by simp)]
    _ ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          Q⁻¹ ^ t * (Z.massRatio * F.unipotentMass ^ 2) := by
        grw [setLIntegral_compl_congruenceSubgroup_le Z hQ_two hQ ht, mul_assoc]
    _ = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
        rw [h_cancel]
        ring

/-! ### The shells inside the integral group, for a radical level (F1)

On the integral group `K = unitaryLevel integers 1 T.splitGram` the denominator ideal of
`(x - 1) / g` divides the level `g`. If the level is radical, so is this ideal, and Lemma R
(`exists_volume_stableProducts_le_of_isRadical`) gives a deep vector with root `8 n` instead of
`800 n²`. This brings the rank condition down to `t + 10⁷ n³ ≤ k`. -/

omit h in
/-- The level unit `g = F.levelUnit` generates a radical ideal of `R = integers`: if `ε ∈ R` and
`g⁻¹ ε ^ N ∈ R`, then `g⁻¹ ε ∈ R`. This holds when `g` is squarefree. -/
def _root_.New.Floors.PlaceData.IsRadicalLevel (F : PlaceData ι T (m + 1)) : Prop :=
  ∀ ε : A, ε ∈ integers → ∀ N : ℕ, F.levelUnit⁻¹.val * ε ^ N ∈ integers →
    F.levelUnit⁻¹.val * ε ∈ integers

omit h in
/-- A divisor `c` in `R` of a radical level generates a radical ideal. -/
theorem isRadical_of_dvd_levelUnit (hF : F.IsRadicalLevel) {c : Aˣ}
    (hc : c⁻¹.val * F.levelUnit.val ∈ integers) :
    ∀ ε : A, ε ∈ integers → ∀ N : ℕ, c⁻¹.val * ε ^ N ∈ integers → c⁻¹.val * ε ∈ integers := by
  intro ε hε N hN
  have hg : F.levelUnit⁻¹.val * F.levelUnit.val = 1 := by simp
  rcases N with _ | N
  · simpa using mul_mem hN hε
  -- `g⁻¹ (c' ε) ^ (N + 1) = c' ^ N · c⁻¹ ε ^ (N + 1)` for `c' = c⁻¹ g ∈ R`.
  have h_pow : F.levelUnit⁻¹.val * (c⁻¹.val * F.levelUnit.val * ε) ^ (N + 1) =
      (c⁻¹.val * F.levelUnit.val) ^ N * (c⁻¹.val * ε ^ (N + 1)) := by
    linear_combination (c⁻¹.val ^ (N + 1) * F.levelUnit.val ^ N * ε ^ (N + 1)) * hg
  have h_rad := hF _ (mul_mem hc hε) (N + 1) (by rw [h_pow]; exact mul_mem (pow_mem hc _) hN)
  have h_eq : F.levelUnit⁻¹.val * (c⁻¹.val * F.levelUnit.val * ε) = c⁻¹.val * ε := by
    linear_combination (c⁻¹.val * ε) * hg
  rwa [h_eq] at h_rad

/-- **Deep vector on a shell inside `K`.** Let `F` be a large lattice datum of radical level, and
let `x` be an integral point in the shell of the ideal `J` of `R = integers`. If `σ < 1` and
`[R : J]⁻¹ < σ ^ (4 n)`, then every active point has a vector of depth at least `σ⁻²`. -/
theorem hasDeepVector_of_mem_idealShell_of_mem_integral (hF : F.IsRadicalLevel)
    {J : Ideal P.integers} {x : T.G} (hx : x ∈ F.idealShell J)
    (hxK : x ∈ unitaryLevel integers 1 T.splitGram) {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ : (J.cardQuot : ℝ≥0∞)⁻¹ < σ ^ (4 * 𝔰.n)) :
    F.HasDeepVector 0 1 1 Z.besselVector x (σ ^ 2)⁻¹ := by
  obtain ⟨c, -, h_card, hJ_eq⟩ := exists_generator_of_mem_idealShell hx
  obtain ⟨-, hx_den⟩ := hx
  have h_dvd (ε : A) (hε : ε ∈ integers)
      (h_den : ∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) :
      c⁻¹.val * ε ∈ integers :=
    (hx_den.trans hJ_eq).subset ⟨hε, h_den⟩
  -- As `x - 1` is integral, `g` is a common denominator, so `c ∣ g`.
  have hc_g : c⁻¹.val * F.levelUnit.val ∈ integers := by
    refine h_dvd _ h.integral_data.2.2.1 fun i k ↦ ?_
    have h_int := (mem_unitaryLevel_def.1 hxK).2 i k
    simpa [Matrix.smul_apply, Units.smul_def, ← mul_assoc] using h_int
  have hσ_bound : P.modulus c < σ ^ (4 * 𝔰.n) := by rwa [h_card, inv_inv] at hσ
  refine hasDeepVector_inv_iff.2 fun y ⟨hy, h_near_p, h_near_q⟩ ↦ ?_
  obtain ⟨a, ha⟩ := exists_volume_stableProducts_le_of_isRadical Z hσ_lt
    (isRadical_of_dvd_levelUnit hF hc_g) hσ_bound h_dvd hy h_near_p h_near_q
  exact ⟨a, Nat.zero_le _, ha⟩

/-- Let `F` be a large lattice datum of radical level with congruence group
K(g) = `F.congruenceSubgroup`, let `Z` be a group with K(g) ≤ `Z` ≤ K, let `e ≤ 1` bound the
modulus of every integral unit of `A` whose inverse is not integral, and let `r + 10⁶ n³ ≤ k`. Then
the majorant `F.formMajorant 0 1 1 Z.besselVector` has integral at most
`e ^ r · Z.massRatio · 2 ^ (5 · 10⁶ n³)` over `K \ K(g)`. -/
theorem setLIntegral_diff_congruenceSubgroup_le_pow (hF : F.IsRadicalLevel) {e : ℝ≥0∞}
    (he_le : e ≤ 1) (he : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ e)
    {r : ℕ} (hr : r + 10 ^ 6 * 𝔰.n ^ 3 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (unitaryLevel integers 1 T.splitGram : Set T.G) \ F.congruenceSubgroup,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤
      e ^ r * Z.massRatio * 2 ^ (5 * 10 ^ 6 * 𝔰.n ^ 3) := by
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  set D : Set T.G := (unitaryLevel integers 1 T.splitGram : Set T.G) \ F.congruenceSubgroup
  have hD_meas : MeasurableSet D := measurableSet_unitaryLevel.diff measurableSet_unitaryLevel
  let f : T.G → ℝ≥0∞ := D.indicator (F.formMajorant 0 1 1 Z.besselVector)
  have hf {x : T.G} : f x ≤ F.formMajorant 0 1 1 Z.besselVector x := Set.indicator_le_self _ _ x
  have hn : 1 ≤ 𝔰.n := Nat.le_add_left 1 _
  have hn3 : 𝔰.n ≤ 𝔰.n ^ 3 := Nat.le_self_pow (by norm_num) _
  have hn2 : 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have h_exp : 9 * 10 ^ 5 * 𝔰.n ^ 3 + r ≤ F.volumeExponent := by
    obtain ⟨-, hm, h_rank⟩ := h.zeta_le_and_le_card
    have h_card : 𝔰.k + 1 = Fintype.card ι + 2 * (m + 1) + 2 := F.card_eq
    simp only [volumeExponent, blockRank, Fintype.card_fin]
    lia
  set a : ℕ := 10 ^ 5 * 𝔰.n ^ 2
  set B : ℝ≥0∞ := e ^ r * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * 2 ^ (2 + 2 * a) *
    F.shellNormalization Z.besselVector
  -- One shell of height `2 ^ i`.
  have h_shell (i : ℕ) : F.headDensity 0 1 1 * ∫⁻ x in F.dyadicShell i, f x ∂F.groupMeasure ≤
      ((2 : ℝ≥0∞) ^ i)⁻¹ * B := by
    have hS : Γ.IsShell 0 1 1 Z.besselVector (F.dyadicShell i) (2 ^ i) :=
      isShell_dyadicShell Z rfl h_head h_head (fun h_ne ↦ absurd rfl h_ne) i
    set hgt : ℝ≥0∞ := 2 ^ i
    have h_cancel : hgt⁻¹ * hgt = 1 := hS.inv_height_mul_height
    have hgt_ne : hgt ≠ 0 := (one_pos.trans_le hS.one_le_height).ne'
    let τ : ℝ≥0∞ := hgt⁻¹ ^ ((8 * 𝔰.n : ℕ) : ℝ)⁻¹
    have hτ : τ ^ (8 * 𝔰.n) = hgt⁻¹ := rpow_inv_natCast_pow (by positivity) _
    have hτ_le : τ ≤ 1 :=
      ENNReal.rpow_le_one (ENNReal.inv_le_one.2 hS.one_le_height) (by positivity)
    have hτ_pay : τ ^ (9 * 10 ^ 5 * 𝔰.n ^ 3) * hgt ^ (1 + a) ≤ 1 := by
      have h_le : 8 * 𝔰.n * (1 + a) ≤ 9 * 10 ^ 5 * 𝔰.n ^ 3 := by
        simp only [a]; nlinarith
      grw [pow_le_pow_right_of_le_one' hτ_le h_le, pow_mul, hτ, ← mul_pow, h_cancel, one_pow]
    -- It suffices to find a gain `g` with `g ^ s hgt ^ (1 + a) ≤ e ^ r 2 ^ (2 + 2 a)`.
    suffices h_gain : ∃ g : ℝ≥0∞, g ^ F.volumeExponent * hgt ^ (1 + a) ≤ e ^ r * 2 ^ (2 + 2 * a) ∧
        ∀ x ∈ F.dyadicShell i, f x ^ 2 ≤
          (g ^ F.volumeExponent) ^ 2 * Γ.weightedSquareProduct 0 1 1 Z.besselVector x by
      obtain ⟨g, hg_pay, hg_gain⟩ := h_gain
      calc F.headDensity 0 1 1 * ∫⁻ x in F.dyadicShell i, f x ∂F.groupMeasure
          ≤ g ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * hgt ^ a *
              F.shellNormalization Z.besselVector :=
            hS.setLIntegral_le (isCut_besselVector Z) (Nat.zero_le _) h_head hg_gain
        _ = hgt⁻¹ * (g ^ F.volumeExponent * hgt ^ (1 + a) * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) *
              F.shellNormalization Z.besselVector) := by
            conv_lhs => rw [← one_mul (g ^ F.volumeExponent * Γ.loss ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) *
              hgt ^ a * F.shellNormalization Z.besselVector), ← h_cancel]
            ring
        _ ≤ hgt⁻¹ * B := by
            grw [hg_pay]
            exact le_of_eq (by simp only [B]; ring)
    by_cases h_remote : 4 < hgt ∧ τ < e
    · -- Far shells: Lemma R with `σ = τ`, where `τ ^ (8 n) = hgt⁻¹`.
      refine ⟨τ ^ 2, ?_, fun x hx ↦ ?_⟩
      · have hτ_e : τ ≤ e := h_remote.2.le
        calc (τ ^ 2) ^ F.volumeExponent * hgt ^ (1 + a)
            ≤ τ ^ (9 * 10 ^ 5 * 𝔰.n ^ 3 + r) * hgt ^ (1 + a) := by
              have h1 : (τ ^ 2) ^ F.volumeExponent ≤ τ ^ (9 * 10 ^ 5 * 𝔰.n ^ 3 + r) :=
                (pow_le_pow_left' (by simpa [sq] using mul_le_of_le_one_left' hτ_le) _).trans
                  (pow_le_pow_right_of_le_one' hτ_le h_exp)
              grw [h1]
          _ ≤ e ^ r * (τ ^ (9 * 10 ^ 5 * 𝔰.n ^ 3) * hgt ^ (1 + a)) := by
              rw [pow_add]
              grw [show τ ^ r ≤ e ^ r from pow_le_pow_left' hτ_e r]
              exact le_of_eq (by ring)
          _ ≤ e ^ r * 2 ^ (2 + 2 * a) := by
              grw [hτ_pay, mul_one]
              exact le_mul_of_one_le_right' (one_le_pow₀ one_le_two)
      · by_cases hxD : x ∈ D
        swap
        · simp [f, hxD]
        simp only [f, Set.indicator_of_mem hxD]
        obtain ⟨J, ⟨hJ, hJi⟩, hxJ⟩ := Set.mem_iUnion₂.1 hx
        have h_half : hgt ≤ 2 * J.cardQuot := by
          simp only [hgt, ← hJi]
          exact_mod_cast two_pow_clog_le_two_mul hJ
        have h_inv : (J.cardQuot : ℝ≥0∞)⁻¹ ≤ 2 * hgt⁻¹ := by
          rw [ENNReal.inv_le_iff_inv_le, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ofNat_ne_top),
            inv_inv]
          calc 2⁻¹ * hgt ≤ 2⁻¹ * (2 * J.cardQuot) := by gcongr
            _ = J.cardQuot := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_mul]
        have h_four : 4 * hgt⁻¹ < 1 := by
          rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hgt_ne) (Or.inl hS.height_ne_top),
            one_mul]
          exact h_remote.1
        have h_lt : 2 * hgt⁻¹ < τ ^ (4 * 𝔰.n) := by
          refine lt_of_pow_lt_pow_left' 2 ?_
          calc (2 * hgt⁻¹) ^ 2 = 4 * hgt⁻¹ * hgt⁻¹ := by ring
            _ < 1 * hgt⁻¹ := ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.2 hS.height_ne_top)
                (ENNReal.inv_ne_top.2 hgt_ne) h_four
            _ = (τ ^ (4 * 𝔰.n)) ^ 2 := by rw [one_mul, ← pow_mul, ← hτ]; ring_nf
        have h_deep := hasDeepVector_of_mem_idealShell_of_mem_integral Z hF hxJ hxD.1
          (h_remote.2.trans_le he_le) (h_inv.trans_lt h_lt)
        exact Γ.formMajorant_zero_sq_le_of_hasDeepVector (isCut_besselVector Z)
          (hS.subset_positions hx) h_deep
    · -- Close shells, or `e ≤ τ`: the gain `e` of the points outside K(g).
      refine ⟨e, ?_, fun x hx ↦ ?_⟩
      · rcases not_and_or.1 h_remote with h_close | h_le
        · have h_four : hgt ≤ 4 := le_of_not_gt h_close
          calc e ^ F.volumeExponent * hgt ^ (1 + a) ≤ e ^ r * 4 ^ (1 + a) := by
                grw [pow_le_pow_right_of_le_one' he_le (show r ≤ F.volumeExponent by lia), h_four]
            _ = e ^ r * 2 ^ (2 + 2 * a) := by
                rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_mul]
                ring_nf
        · have hτ_e : e ≤ τ := le_of_not_gt h_le
          calc e ^ F.volumeExponent * hgt ^ (1 + a)
              ≤ e ^ (9 * 10 ^ 5 * 𝔰.n ^ 3 + r) * hgt ^ (1 + a) := by
                grw [pow_le_pow_right_of_le_one' he_le h_exp]
            _ ≤ e ^ r * (τ ^ (9 * 10 ^ 5 * 𝔰.n ^ 3) * hgt ^ (1 + a)) := by
                rw [pow_add]
                grw [show e ^ (9 * 10 ^ 5 * 𝔰.n ^ 3) ≤ τ ^ (9 * 10 ^ 5 * 𝔰.n ^ 3) from
                  pow_le_pow_left' hτ_e _]
                exact le_of_eq (by ring)
            _ ≤ e ^ r * 2 ^ (2 + 2 * a) := by
                grw [hτ_pay, mul_one]
                exact le_mul_of_one_le_right' (one_le_pow₀ one_le_two)
      · by_cases hxD : x ∈ D
        swap
        · simp [f, hxD]
        simp only [f, Set.indicator_of_mem hxD]
        exact Γ.formMajorant_zero_sq_le_of_hasDeepVector (isCut_besselVector Z)
          (hS.subset_positions hx) (hasDeepVector_of_notMem_congruenceSubgroup Z he hxD.2)
  -- Sum over the shells.
  have h_cover : f.support ⊆ ⋃ i : ℕ, F.dyadicShell i := by
    intro x hx
    obtain ⟨c, J, -, hJ_finite, -, -, h_den⟩ := exists_denominator_ideal (F := F) x
    have h_pos : x ∈ F.positions :=
      mem_positions_of_formMajorant_ne_zero Z (ne_bot_of_le_ne_bot hx hf)
    exact Set.mem_iUnion.2 ⟨Nat.clog 2 J.cardQuot,
      Set.mem_iUnion₂.2 ⟨J, ⟨hJ_finite, rfl⟩, h_pos, h_den⟩⟩
  have h_sum : ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ ≤ 2 := by
    simp [ENNReal.inv_pow, ENNReal.tsum_geometric]
  have h_unit : F.shellNormalization Z.besselVector ≤ Z.massRatio := by
    simpa [shellNormalization, data_normalised, mul_comm] using pairingNormSq_mul_le_massRatio Z
  have h_density : F.headDensity 0 1 1 = 1 := by simp [headDensity]
  calc ∫⁻ x in D, F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure
      = F.headDensity 0 1 1 * ∫⁻ x in ⋃ i, F.dyadicShell i, f x ∂F.groupMeasure := by
        rw [h_density, one_mul, setLIntegral_eq_of_support_subset h_cover, lintegral_indicator hD_meas]
    _ ≤ ∑' i : ℕ, F.headDensity 0 1 1 * ∫⁻ x in F.dyadicShell i, f x ∂F.groupMeasure := by
        grw [lintegral_iUnion_le, ENNReal.tsum_mul_left]
    _ ≤ ∑' i : ℕ, ((2 : ℝ≥0∞) ^ i)⁻¹ * B := tsum_le_tsum h_shell
    _ ≤ 2 * B := by grw [ENNReal.tsum_mul_right, h_sum]
    _ ≤ e ^ r * Z.massRatio * 2 ^ (5 * 10 ^ 6 * 𝔰.n ^ 3) := by
        have h_loss : Γ.loss = 2 := by simp [Γ]
        have h_two : (2 : ℝ≥0∞) * 2 ^ (2 * 10 ^ 6 * 𝔰.n ^ 3) * 2 ^ (2 + 2 * a) ≤
            2 ^ (5 * 10 ^ 6 * 𝔰.n ^ 3) := by
          rw [← pow_succ', ← pow_add]
          exact pow_le_pow_right₀ one_le_two (by simp only [a]; lia)
        simp only [B, h_loss]
        grw [h_unit, ← h_two]
        exact le_of_eq (by ring)

/-- **Outside the congruence subgroup, inside `K`, for a radical level.** Let `F` be a large
lattice datum of radical level with congruence group K(g) = `F.congruenceSubgroup`, and let `Z`
be a group with K(g) ≤ Z ≤ K. Let `Q ≥ 2` be such that every unit `c` of `A` with `c ∈ R` and
`c⁻¹ ∉ R` has modulus at most `Q⁻¹`. If `t + 10⁷ n³ ≤ k`, then the integral of
`F.formMajorant 0 1 1 Z.besselVector` over `K \ K(g)` is at most `Q⁻¹ ^ t * Z.massRatio`. -/
theorem setLIntegral_diff_congruenceSubgroup_le (hF : F.IsRadicalLevel) {Q : ℝ≥0∞} {t : ℕ}
    (hQ_two : 2 ≤ Q) (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 10 ^ 7 * 𝔰.n ^ 3 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (unitaryLevel integers 1 T.splitGram : Set T.G) \ F.congruenceSubgroup,
        F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure ≤ Q⁻¹ ^ t * Z.massRatio := by
  let N : ℕ := 5 * 10 ^ 6 * 𝔰.n ^ 3
  have hQ_le : Q⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (one_le_two.trans hQ_two)
  have h_shell := setLIntegral_diff_congruenceSubgroup_le_pow Z hF hQ_le hQ (r := t + N)
    (by simp only [N]; lia)
  have h_two : Q⁻¹ * 2 ≤ 1 := by grw [hQ_two, ENNReal.inv_mul_le_one]
  calc _ ≤ Q⁻¹ ^ (t + N) * Z.massRatio * 2 ^ N := h_shell
    _ = Q⁻¹ ^ t * Z.massRatio * (Q⁻¹ * 2) ^ N := by
      rw [pow_add, mul_pow, mul_right_comm (Q⁻¹ ^ t), mul_assoc]
    _ ≤ Q⁻¹ ^ t * Z.massRatio := by grw [h_two, one_pow, mul_one]

/-- **The mass over `K`, for a radical level.** Let `F` be a large lattice datum of radical level
with congruence group K(g) = `F.congruenceSubgroup`, let `Z` be a group with K(g) ≤ `Z` ≤ K, and
let `Q ≥ 2` bound as in `setLIntegral_diff_congruenceSubgroup_le`. If `t + 10⁷ n³ ≤ k`, then
`∫_K |∫_Z extendedBesselChar g (y x y⁻¹) dy|² dx ≤ vol(Z) vol(K(g)) (vol(Z) + Q⁻¹ ^ t)`. -/
theorem setLIntegral_integral_sq_le_main_add_error (hF : F.IsRadicalLevel) {Q : ℝ≥0∞} {t : ℕ}
    (hQ_two : 2 ≤ Q) (hQ : ∀ c : Aˣ, c.val ∈ integers → c⁻¹.val ∉ integers → P.modulus c ≤ Q⁻¹)
    (ht : t + 10 ^ 7 * 𝔰.n ^ 3 ≤ 𝔰.k) :
    ∫⁻ x : T.G in (unitaryLevel integers 1 T.splitGram : Set T.G),
        ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
          ∂F.groupMeasure ≤
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
  have h_ker : F.IsPairingKernel 0 (frameCorrelation Z.besselVector 1) 1 :=
    h.gauge.isPairingKernel_frameCorrelation_one (isCut_besselVector Z) 0
  have h_meas : MeasurableSet (F.congruenceSubgroup : Set T.G) := measurableSet_unitaryLevel
  have h_integrand (x : T.G) :
      ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2 ≤
        F.formMajorant 0 1 1 Z.besselVector x * F.unipotentMass ^ 2 := by
    rw [formMajorant_zero_eq]
    grw [(enorm_integral_extendedBesselChar_eq_enorm_mul Z).le, h_ker.enorm_partialCorrelation_le,
      mul_pow]
  have h_cancel : Z.massRatio * F.unipotentMass ^ 2 =
      F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup := by
    rw [IntermediateGroup.massRatio, ENNReal.div_mul_cancel (by simp) (by simp)]
  have h_inter : (unitaryLevel integers 1 T.splitGram : Set T.G) ∩ F.congruenceSubgroup =
      F.congruenceSubgroup :=
    Set.inter_eq_right.2 fun x hx ↦ unitaryLevel_le_unitaryLevel_one hx
  calc ∫⁻ x : T.G in (unitaryLevel integers 1 T.splitGram : Set T.G),
        ‖∫ y : T.G in Z, extendedBesselChar F.levelUnit (y * x * y⁻¹) ∂F.groupMeasure‖ₑ ^ 2
          ∂F.groupMeasure
      ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          (∫⁻ x : T.G in (unitaryLevel integers 1 T.splitGram : Set T.G) \ F.congruenceSubgroup,
            F.formMajorant 0 1 1 Z.besselVector x ∂F.groupMeasure) * F.unipotentMass ^ 2 := by
        rw [← lintegral_inter_add_diff _ _ h_meas, h_inter,
          setLIntegral_congruenceSubgroup_integral_sq]
        grw [setLIntegral_mono' (measurableSet_unitaryLevel.diff h_meas) fun x _ ↦ h_integrand x]
        rw [lintegral_mul_const' _ _ (by simp)]
    _ ≤ F.groupMeasure Z ^ 2 * F.groupMeasure F.congruenceSubgroup +
          Q⁻¹ ^ t * (Z.massRatio * F.unipotentMass ^ 2) := by
        grw [setLIntegral_diff_congruenceSubgroup_le Z hF hQ_two hQ ht, mul_assoc]
    _ = F.groupMeasure Z * F.groupMeasure F.congruenceSubgroup * (F.groupMeasure Z + Q⁻¹ ^ t) := by
        rw [h_cancel]
        ring


end IntegralPlace.IsLargeLatticeData

end New.Floors

end
