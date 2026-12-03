module

import Strip.New.Spanning.Frames.OneFrame
import Strip.New.Spanning.Frames.TwoGauges
public import Twist.New.Spanning.Frames.BesselVector
public import Twist.New.Spanning.Unfolding.BesselLevelStructure
public import Strip.New.Spanning.Frames.FiniteDepth
public import Twist.Lib.General.Measure.QuadricDisintegration
import all Strip.New.Spanning.Frames.FiniteDepth

/-! # `Strip.New.Spanning.Frames.FiniteDepth`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Frames.FiniteDepth`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Frames.FiniteDepth` for the overview. -/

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

/-- Let `F` be a large lattice datum, `Z` a group between the congruence subgroup K(g) and the
integral group K, `j ≤ ϱ`, and let `p`, `q` be sequences of units. If the majorant `F.formMajorant`
of their form of floor `j` (an integral of moduli of orbital integrals of the Bessel vector of `Z`)
is nonzero at a point `x`, then the products `p 0 ⋯ p (l - 1)` and `q 0 ⋯ q (l - 1)`, `l ≤ j`, lie
in the ring `integers`. -/
theorem prod_mem_of_formMajorant_ne_zero {j : ℕ} (hj : j ≤ 𝔰.ϱ) {p q : ℕ → Aˣ}
    (hx : F.formMajorant j p q Z.besselVector x ≠ 0) {l : ℕ} (hl : l ≤ j) :
    (∏ a ∈ Finset.range l, p a).val ∈ integers ∧ (∏ a ∈ Finset.range l, q a).val ∈ integers := by
  -- Where the integrand is not zero, the frames `y`, `y * x` and their translates by the inverses
  -- of the Weyl elements of `p` and of `q` respectively are near at `j`.
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_formMajorant_ne_zero Z hx
  have cut := isCut_besselVector Z
  obtain ⟨h_y, h_yx⟩ : F.IsNear j y ∧ F.IsNear j (y * x) := by
    simpa using cut.isNear_pair_of_pivot_ne_zero (d := 1) (by simp) (left_ne_zero_of_mul hy)
      (ρ := 1) (one_mem _)
  obtain ⟨h_py, h_qyx⟩ : F.IsNear j ((weylElem j p)⁻¹ * y) ∧
      F.IsNear j ((weylElem j q)⁻¹ * (y * x)) := by
    simpa [weylRatio, mul_assoc] using cut.isNear_pair_of_pivot_ne_zero
      (fun τ hτ ↦ (commute_weylRatio hτ).left_comm _)
      (right_ne_zero_of_mul hy) (ρ := 1) (one_mem _)
  -- In the gauge of scale `1` every size means integral.
  have h_minor {r : ℕ → Aˣ} {z : T.G} (hz : F.IsNear j z)
      (hrz : F.IsNear j ((weylElem j r)⁻¹ * z)) :
      (∏ a ∈ Finset.range l, r a).val ∈ integers := by
    obtain ⟨ξ, hξ⟩ : F.IsNear j z := hz
    simpa using head_products_mem_ofSize (h.gauge 1 (one_mem integers)
      (star_one A)).hasMatrixSize_boxSet hj hrz
      hξ l hl
  exact ⟨h_minor h_y h_py, h_minor h_yx h_qyx⟩

/-- Let `r` be a sequence of units of `A` all of whose products `r 0 ⋯ r (l - 1)`, `l ≤ j`, are
integral. Then some unit `β` of `A` lying in `integers` is an integral multiple of each of them and
of each `r i`, `i < j`, and the weight `finHeadWeight K j r` equals `√(genIndex β) ^ K`. Here
`genIndex β` is the inverse of the factor by which `β` scales Haar measure, and the weight is the
product of the numbers `√(genIndex (r 0 ⋯ r l)) ^ K` over `l < j`. -/
theorem exists_unit_multiple_of_prod_mem (j K : ℕ) (r : ℕ → Aˣ)
    (h_minor : ∀ l ≤ j, (∏ a ∈ Finset.range l, r a).val ∈ integers) :
    ∃ β : Aˣ, β.val ∈ integers ∧
      (∀ l ≤ j, (β / ∏ a ∈ Finset.range l, r a).val ∈ integers) ∧
      (∀ i < j, (β / r i).val ∈ integers) ∧
      finHeadWeight K j r = √(genIndex β.val) ^ K := by
  let β : Aˣ := ∏ l ∈ Finset.range (j + 1), ∏ a ∈ Finset.range l, r a
  have h_weight : finHeadWeight K j r = √(genIndex β.val) ^ K := by
    unfold β
    induction j with
    | zero => simp [finHeadWeight]
    | succ j ih =>
      have h_last : (∏ a ∈ Finset.range (j + 1), r a).val ∈ integers := h_minor (j + 1) le_rfl
      rw [finHeadWeight, prod_range_succ, ← finHeadWeight,
        ih fun l hl ↦ h_minor l (hl.trans j.le_succ), prod_range_succ _ (j + 1)]
      simp [h_last, ← Units.coe_prod, genIndex_pos, le_of_lt, mul_pow]
  have h_int (l : ℕ) (hl : l ∈ Finset.range (j + 1)) : (∏ a ∈ Finset.range l, r a).val ∈ integers :=
    h_minor l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
  have hβ : β.val ∈ integers := by
    rw [Units.coe_prod]
    exact prod_mem h_int
  have h_div (l : ℕ) (hl : l ≤ j) : (β / ∏ a ∈ Finset.range l, r a).val ∈ integers := by
    rw [← prod_erase_eq_div (Finset.mem_range.2 (Nat.lt_succ_iff.2 hl)), Units.coe_prod]
    exact prod_mem fun i hi ↦ h_int i (Finset.mem_of_mem_erase hi)
  refine ⟨β, hβ, h_div, fun i hi ↦ ?_, h_weight⟩
  have h_quot : β / r i = β / (∏ a ∈ Finset.range (i + 1), r a) * ∏ a ∈ Finset.range i, r a := by
    rw [prod_range_succ, div_mul_eq_div_div_swap, div_mul_cancel]
  rw [h_quot, Units.val_mul]
  exact mul_mem (h_div (i + 1) hi) (h_minor i hi.le)

/-- Let `g`, `β`, `γ` be units of `A` lying in `integers`, and `α` a unit with `modulus α = modulus
g * (modulus β * modulus γ) ^ 2`. If `4 E ≤ K`, then `(2 / modulus α) ^ E` is at most
`(2 / modulus g) ^ K` times `√(genIndex β) ^ K * √(genIndex γ) ^ K`. -/
theorem two_div_modulus_pow_le_mul_sqrt_genIndex_pow {α g β γ : Aˣ} (hg : g.val ∈ P.integers)
    (hβ : β.val ∈ P.integers) (hγ : γ.val ∈ P.integers)
    (h_modulus : P.modulus α = P.modulus g * (P.modulus β * P.modulus γ) ^ 2) {E K : ℕ}
    (hE : 4 * E ≤ K) :
    (2 / P.modulus α) ^ E ≤
      (2 / P.modulus g) ^ K * ENNReal.ofReal (√(genIndex β.val) ^ K * √(genIndex γ.val) ^ K) := by
  let b : ℝ≥0∞ := ENNReal.ofReal √(genIndex β.val)
  let c : ℝ≥0∞ := ENNReal.ofReal √(genIndex γ.val)
  have hb : (P.modulus β)⁻¹ = b ^ 2 := inv_modulus_eq_sqrt_genIndex_sq β
  have hc : (P.modulus γ)⁻¹ = c ^ 2 := inv_modulus_eq_sqrt_genIndex_sq γ
  have h_base : 2 / P.modulus α = 2 / P.modulus g * (b * c) ^ 4 :=
    calc 2 / P.modulus α
      _ = 2 / P.modulus g * ((P.modulus β)⁻¹ * (P.modulus γ)⁻¹) ^ 2 := by
        simp [h_modulus, div_eq_mul_inv, ENNReal.mul_inv, sq, mul_assoc]
      _ = 2 / P.modulus g * (b * c) ^ 4 := by rw [hb, hc, ← mul_pow, ← pow_mul]
  -- Compare powers base by base: each base is at least 1, and `4 * E ≤ K`.
  have hg_base : 1 ≤ 2 / P.modulus g := one_le_two.trans (two_le_two_div_modulus hg)
  have hb_base : 1 ≤ b := by simp [b, one_le_genIndex, hβ]
  have hc_base : 1 ≤ c := by simp [c, one_le_genIndex, hγ]
  have hE_le : E ≤ K := by lia
  calc (2 / P.modulus α) ^ E
    _ = (2 / P.modulus g) ^ E * (b * c) ^ (4 * E) := by rw [h_base, mul_pow, ← pow_mul]
    _ ≤ (2 / P.modulus g) ^ K * (b * c) ^ K :=
      mul_le_mul' (pow_le_pow_right₀ hg_base hE_le)
        (pow_le_pow_right₀ (one_le_mul hb_base hc_base) hE)
    _ = _ := by simp [b, c, mul_pow]

/-- Let `g`, `β`, `γ` be units of `A` lying in `integers`, with `g` fixed by the involution. Then
there is a unit `α` of `A` lying in `integers` and fixed by the involution, with
`modulus α = modulus g * (modulus β * modulus γ) ^ 2`, such that `α * u⁻¹ ∈ integers` whenever
`u = g` or `u` divides `β` or `γ` in `integers` (meaning `β / u ∈ integers` or
`γ / u ∈ integers`). -/
private lemma exists_star_eq_scale {g β γ : Aˣ} (hg : g.val ∈ integers)
    (hg_star : star g.val = g.val) (hβ : β.val ∈ integers) (hγ : γ.val ∈ integers) :
    ∃ α : Aˣ, α.val ∈ integers ∧ star α.val = α.val ∧
      (∀ u : Aˣ, (β / u).val ∈ integers → α.val * u⁻¹.val ∈ integers) ∧
      (∀ u : Aˣ, (γ / u).val ∈ integers → α.val * u⁻¹.val ∈ integers) ∧
      α.val * g⁻¹.val ∈ integers ∧
      P.modulus α = P.modulus g * (P.modulus β * P.modulus γ) ^ 2 := by
  have h_star : (star (β * γ)).val ∈ integers := isAdelic.toIsStarStable.star_mem (mul_mem hβ hγ)
  let α : Aˣ := g * star (β * γ) * β * γ
  have hα_mem : α.val ∈ integers := mul_mem (mul_mem (mul_mem hg h_star) hβ) hγ
  have hα_star : star α.val = α.val := by
    simp [α, hg_star, mul_comm, mul_left_comm, mul_assoc]
  -- A unit that divides `β` or `γ` divides `α`, and so does `g`.
  have h_dvd (v w u : Aˣ) (hvw : β * γ = v * w)
      (hw : w.val ∈ integers) (hu : (v / u).val ∈ integers) :
      α.val * u⁻¹.val ∈ integers := by
    have h_quot : α * u⁻¹ = g * star (β * γ) * w * (v / u) := by
      rw [show α = g * star (β * γ) * (β * γ) by simp [α, mul_assoc], hvw]
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm]
    rw [← Units.val_mul, h_quot]
    exact mul_mem (mul_mem (mul_mem hg h_star) hw) hu
  have h_dvd_left (u : Aˣ) := h_dvd β γ u rfl hγ
  have h_dvd_right (u : Aˣ) := h_dvd γ β u (mul_comm β γ) hβ
  have h_dvd_g : α.val * g⁻¹.val ∈ integers := by
    have h_quot : α * g⁻¹ = star (β * γ) * β * γ := by
      rw [mul_comm]
      simp only [α, mul_assoc, inv_mul_cancel_left]
    rw [← Units.val_mul, h_quot]
    exact mul_mem (mul_mem h_star hβ) hγ
  -- The involution keeps the modulus.
  have h_modulus : P.modulus α = P.modulus g * (P.modulus β * P.modulus γ) ^ 2 := by
    simp only [α, Units.val_mul, Units.coe_star, map_mul, modulus_star, sq, mul_assoc]
  exact ⟨α, hα_mem, hα_star, h_dvd_left, h_dvd_right, h_dvd_g, h_modulus⟩

section FloorMajorant

variable {j : ℕ}

/-- Let `F` be a large lattice datum with level unit `g = F.levelUnit`, let `Z` be a group between
the congruence subgroup of level `g` and the group of integral points, let `j ≤ 𝔰.ϱ`, and let `p`,
`q` be sequences of units of `A`. Suppose that the majorant `F.formMajorant` of their form of floor
`j`, for the Bessel vector of `Z`, is not zero at some point. Then there is a unit `α` of `A`, lying
in `integers` and fixed by the involution, with the following properties in the gauge `Γ` of scale
`α`. The inverses of the products `p 0 ⋯ p (l - 1)` and `q 0 ⋯ q (l - 1)`, `l ≤ j`, have size 1
(`Γ.IsHead`); so have `g⁻¹` if `j ≠ 0` and `1 / p i - 1 / q i` for `i < j`; and if `4 E ≤ K`, then
`Γ.loss ^ E` is at most `(2 / modulus g) ^ K` times the weights `New.finHeadWeight K j` of `p` and
`q`. -/
theorem exists_gauge_of_formMajorant_ne_zero (hj : j ≤ 𝔰.ϱ) (K : ℕ) (p q : ℕ → Aˣ)
    (h_ne : ∃ x : T.G, F.formMajorant j p q Z.besselVector x ≠ 0) :
    ∃ (α : Aˣ) (hα_mem : α.val ∈ integers) (hα_star : star α.val = α.val),
      let Γ : Gauge F := h.gauge α hα_mem hα_star
      Γ.IsHead j p ∧
      Γ.IsHead j q ∧
      (j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) ∧
      (∀ i : ℕ, i < j → (p i)⁻¹.val - (q i)⁻¹.val ∈ Γ.ofSize 1) ∧
      ∀ E : ℕ, 4 * E ≤ K →
        Γ.loss ^ E ≤
          (2 / P.modulus F.levelUnit) ^ K * ENNReal.ofReal
            (finHeadWeight K j p * finHeadWeight K j q) := by
  -- The leading products of `p` and `q` are integral. With common multiples `β` of those of `p`
  -- and `γ` of those of `q`, the scale `α = g * star (β * γ) * β * γ` has all the properties.
  have hg : F.levelUnit.val ∈ integers := by
    obtain ⟨-, -, hg, -⟩ := h.integral_data
    exact hg
  obtain ⟨x, hx⟩ : ∃ x : T.G, F.formMajorant j p q Z.besselVector x ≠ 0 := h_ne
  have h_minors (l : ℕ) (hl : l ≤ j) :
      (∏ a ∈ Finset.range l, p a).val ∈ integers ∧ (∏ a ∈ Finset.range l, q a).val ∈ integers :=
    prod_mem_of_formMajorant_ne_zero Z hj hx hl
  obtain ⟨β, hβ, hβ_minor, hβ_entry, hβ_weight⟩ : ∃ β : Aˣ, β.val ∈ integers ∧
      (∀ l ≤ j, (β / ∏ a ∈ Finset.range l, p a).val ∈ integers) ∧
        (∀ i < j, (β / p i).val ∈ integers) ∧
      finHeadWeight K j p = √(genIndex β.val) ^ K :=
    exists_unit_multiple_of_prod_mem j K p fun l hl ↦ (h_minors l hl).left
  obtain ⟨γ, hγ, hγ_minor, hγ_entry, hγ_weight⟩ : ∃ γ : Aˣ, γ.val ∈ integers ∧
      (∀ l ≤ j, (γ / ∏ a ∈ Finset.range l, q a).val ∈ integers) ∧
        (∀ i < j, (γ / q i).val ∈ integers) ∧
      finHeadWeight K j q = √(genIndex γ.val) ^ K :=
    exists_unit_multiple_of_prod_mem j K q fun l hl ↦ (h_minors l hl).right
  -- Form the scale `α` from `g = F.levelUnit` and the common multiples `β` and `γ`.
  obtain ⟨α, hα_mem, hα_star, h_dvd_left, h_dvd_right, h_dvd_g, h_modulus⟩ :=
    exists_star_eq_scale hg F.star_levelUnit hβ hγ
  let Γ : Gauge F := h.gauge α hα_mem hα_star
  have h_size (z : A) : z ∈ Γ.ofSize 1 ↔ α.val * z ∈ integers := by simp [Γ]
  have h_close (i : ℕ) (hi : i < j) : α.val * ((p i)⁻¹.val - (q i)⁻¹.val) ∈ integers := by
    rw [mul_sub]
    exact sub_mem (h_dvd_left (p i) (hβ_entry i hi)) (h_dvd_right (q i) (hγ_entry i hi))
  have hp_head : Γ.IsHead j p := fun l hl ↦ (h_size _).2 (h_dvd_left _ (hβ_minor l hl))
  have hq_head : Γ.IsHead j q := fun l hl ↦ (h_size _).2 (h_dvd_right _ (hγ_minor l hl))
  refine ⟨α, hα_mem, hα_star, hp_head, hq_head, fun _ ↦ (h_size _).2 h_dvd_g,
    fun i hi ↦ (h_size _).2 (h_close i hi), fun E hE ↦ ?_⟩
  change (2 / P.modulus α) ^ E ≤ _
  rw [hβ_weight, hγ_weight]
  exact two_div_modulus_pow_le_mul_sqrt_genIndex_pow hg hβ hγ h_modulus hE

end FloorMajorant

end IntegralPlace.IsLargeLatticeData

end New.Floors

end
