module

public import Strip.New.Spanning.Frames.BesselVector
public import Strip.New.Spanning.Unfolding.BesselLevelStructure
import Strip.New.Spanning.Frames.OneFrame
import Strip.New.Spanning.Frames.TwoGauges

/-!
# Depth, heads and far positions at the finite places

This file proves the facts about a large lattice datum at the finite places that bound the local
Bessel kernels: the sets 𝔡_a are fractional ideals, the heads of a nonvanishing form have integral
leading products, and a position far from the identity forces a small ideal. Here `R = integers` is
the ring of integers of `A`, K is the group of integral points of the unitary group (in statements,
`K : ℕ` is an exponent), K(g) is its principal congruence subgroup of level `g = F.levelUnit`, and
`n = 𝔰.n = ϱ + 1`. In the gauge `Γ` of scale `α` an element `a` has size `i` if `α ^ i * a ∈ R`, and
losses are powers of `Γ.loss = 2 / modulus α`.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.prod_mem_of_formMajorant_ne_zero`: the forms vanish
  unless the leading products of both heads are integral.
* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_gauge_of_formMajorant_ne_zero`: a scale
  adapted to two heads.
* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_volume_stableProducts_le`: a large denominator
  of `(x - 1) / g` forces a deep vector.

Notions from other files:
* `New.Floors.IntegralPlace.IsLargeLatticeData`: the place data is given by a lattice, in a
  unimodular unitary group of large rank; its box `F.boxSet` is K.
* `New.Floors.PlaceData.stableProducts`: the set 𝔡_a of the products of e_a with the vectors that
  are stable at two points `x` and `x * y`.
* `New.Floors.PlaceData.IsNear`: `x` is near at `j` if a translate of `x` by
  `T.partialUnitriangularGroup j` lies in the box.
* `New.Floors.PlaceData.IntermediateGroup.besselVector`: for a group `Z` with K(g) ≤ Z ≤ K, the
  vector whose coordinate at the coset K(g) z is `extendedBesselChar F.levelUnit (y * z⁻¹)`.
* `New.Floors.PlaceData.formMajorant`: an integral of moduli of orbital integrals that bounds the
  form of two heads.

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

private lemma exists_ne_zero_of_formMajorant_ne_zero
    {j : ℕ} {p q : ℕ → Aˣ} (hx : F.formMajorant j p q Z.besselVector x ≠ 0) :
    ∃ y ∈ floorGroup 0,
      F.pivotL1Norm j (frameCorrelation Z.besselVector 1) y (y * x) *
        F.pivotL1Norm j (frameCorrelation Z.besselVector (weylRatio j p q))
          ((weylElem j p)⁻¹ * y) ((weylElem j p)⁻¹ * y * x) ≠ 0 :=
  exists_ne_zero_of_ae ae_partialGroupMeasure_mem hx

variable [h : IsLargeLatticeData F]

/-- Let `F` be a large lattice datum, `R = integers` the ring of integers of `A` and `P.intUnits`
its set of units. The hypothesis `hB` has two parts: `B` is at least `2`, and the non-units of `R`
have volume at most `B⁻¹`. Then the group `K = unitaryLevel integers 1 T.splitGram` of integral
points of the unitary group has measure at least `2⁻¹ ^ 𝔰.n` for the measure `F.groupMeasure`. -/
theorem inv_two_pow_le_groupMeasure {B : ℝ≥0∞}
    (hB : 2 ≤ B ∧ volume ((P.integers : Set A) \ P.intUnits) ≤ B⁻¹) :
    2⁻¹ ^ 𝔰.n ≤ F.groupMeasure (unitaryLevel integers 1 T.splitGram) := by
  -- The non-units of `R` have volume at most `B⁻¹ ≤ 2⁻¹` and `R` has volume `1`.
  obtain ⟨hB_two, hB_volume⟩ := hB
  have h_units : 2⁻¹ ≤ volume P.intUnits :=
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := one_sub_inv_two.symm
      _ ≤ volume (P.integers : Set A) - volume (P.integers \ P.intUnits) := by
        rw [SemilocalField.volume_O]
        gcongr
        exact hB_volume.trans (ENNReal.inv_le_inv.2 hB_two)
      _ ≤ volume (P.integers \ (P.integers \ P.intUnits)) := le_measure_sdiff
      _ ≤ volume P.intUnits := measure_mono sdiff_sdiff_le
  -- The integral group is the box, of measure at least `volume P.intUnits ^ 𝔰.n`.
  grw [h_units, ← h.boxSet_eq]
  exact h.le_partialGroupMeasure_boxSet 𝔰.ϱ 0 (zero_add _)

/-- For a large lattice datum, the set 𝔡_a = `F.stableProducts a x y` (the coordinates at the dual
of e_a of the vectors that are stable, `F.IsStable a`, at the points x and x y) is c R for some unit
c of A, where R = `integers`. -/
theorem exists_stableProducts_eq_unit_mul_integers (a : Fin 𝔰.ϱ) (x y : T.G) :
    ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} := by
  -- A stable vector `w` with second lift `w + d` is a point `(w, d)` of the lattice on which `X`
  -- is integral. The weight `wt` makes the coordinate of `w` at `e*_a` the leading one: larger
  -- weights belong to the `e*_b`, `b < a`, and to the coordinates of `d` off the `e_b`, `b < a`.
  let M (z : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := z
  let X : Matrix (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) (𝔰.BesselIndex ⊕ 𝔰.BesselIndex) A :=
    fromBlocks (M x⁻¹) 0 (F.levelUnit⁻¹.val • (M x⁻¹ - M (x * y)⁻¹))
      (-F.levelUnit⁻¹.val • M (x * y)⁻¹)
  let wt : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex → ℕ :=
    BesselIndex.level ⊕ᵥ fun k ↦ if BesselIndex.level k < a then 0 else 2 * 𝔰.ϱ + 1
  have hX : HasLeftInv X := by
    refine ⟨fromBlocks (M x) 0 (M (x * y) - M x) (-F.levelUnit.val • M (x * y)), ?_⟩
    simp [X, M, fromBlocks_multiply, smul_smul, mul_sub, sub_mul, mul_assoc]
  have h_close (w d : 𝔰.BesselIndex → A) : X *ᵥ (w ⊕ᵥ d) ∈ intVectors P.integers _ ↔
      (M x⁻¹ *ᵥ w, M (x * y)⁻¹ *ᵥ (w + d)) ∈ F.closePairs := by
    simp [closePairs_eq, X, fromBlocks_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, mulVec_add,
      intVectors, mul_sub, sub_add_eq_sub_sub, ← sub_eq_add_neg]
  have h_zero (w d : 𝔰.BesselIndex → A) :
      (∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex, wt (.inl (eStar a)) < wt l → (w ⊕ᵥ d) l = 0) ↔
        IsOrthogonalBelow a w ∧ CongrBelow a w (w + d) := by
    simp only [wt, IsOrthogonalBelow, CongrBelow, BesselIndex.level, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply]
    grind
  have h_alone : ∀ l : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex,
      wt l = wt (.inl (eStar a)) → l = .inl (eStar a) := by
    simp only [wt, BesselIndex.level, Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq]
    grind
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, ∀ t : A,
      (∃ v : 𝔰.BesselIndex ⊕ 𝔰.BesselIndex → A, X *ᵥ v ∈ intVectors P.integers _ ∧
        (∀ l, wt (.inl (eStar a)) < wt l → v l = 0) ∧
        v (.inl (eStar a)) = t) ↔ c⁻¹.val * t ∈ integers :=
    exists_unit_leadingCoord_iff_mem_integers hX wt (.inl (eStar a)) h_alone
  refine ⟨c, Set.ext fun t ↦ Iff.trans ?_ (hc t)⟩
  constructor
  · rintro ⟨w, ⟨h_orth, w', h_congr, hw⟩, rfl⟩
    have h_add : w + (w' - w) = w' := add_sub_cancel w w'
    refine ⟨w ⊕ᵥ (w' - w), (h_close w (w' - w)).2 ?_, (h_zero w (w' - w)).2 ⟨h_orth, ?_⟩, rfl⟩
    · rwa [h_add]
    · rwa [h_add]
  · rintro ⟨v, hv_int, hv_zero, rfl⟩
    rw [← Sum.elim_comp_inl_inr v] at hv_int hv_zero
    obtain ⟨h_orth, h_congr⟩ :
        IsOrthogonalBelow a (v ∘ .inl) ∧ CongrBelow a (v ∘ .inl) (v ∘ .inl + v ∘ .inr) :=
      (h_zero (v ∘ .inl) (v ∘ .inr)).1 hv_zero
    exact ⟨v ∘ .inl,
      ⟨h_orth, v ∘ .inl + v ∘ .inr, h_congr, (h_close (v ∘ .inl) (v ∘ .inr)).1 hv_int⟩, rfl⟩

/-- For a large lattice datum, let x be near at a + 1. Then the set 𝔡_a = `F.stableProducts a x y`,
the coordinates at the dual of e_a of the vectors that are stable at x and x y, lies in the ring of
integers. -/
theorem stableProducts_subset {a : Fin 𝔰.ϱ} (h_near : F.IsNear (a + 1) x) :
    F.stableProducts a x y ⊆ P.integers := by
  -- If `ξ x` is integral, so is `ξ w = (ξ x) (x⁻¹ w)`, which has the same product with `e_a`.
  obtain ⟨ξ, hξ, h_box⟩ : ∃ ξ ∈ T.partialUnitriangularGroup (a + 1), ξ * x ∈ F.boxSet := h_near
  rintro _ ⟨w, ⟨h_orth, w', -, hw⟩, rfl⟩
  rw [closePairs_eq] at hw
  have hw_int : x⁻¹.val.val *ᵥ w ∈ intVectors integers 𝔰.BesselIndex := hw.left
  obtain ⟨hξx_int, -⟩ : ξ * x ∈ unitaryLevel integers 1 T.splitGram := boxSet_eq.le h_box
  have h_int : (ξ.val.val *ᵥ w) (eStar a) ∈ integers := by
    simpa [mul_assoc] using hξx_int.isIntMatrix.mulVec hw_int (eStar a)
  rwa [partialUnitriangularGroup_mulVec_eStar hξ a.val.lt_succ_self h_orth] at h_int

/-- For a large lattice datum and a group Z between the congruence subgroup K(g) and the integral
group K, if the finite Bessel vectors `Z.besselVector` at two points x and z are not orthogonal,
then for each a and each y the set 𝔡_a = `F.stableProducts a x y` contains a unit c of A lying in
the ring `integers`, and has volume at most the modulus of c. -/
theorem exists_unit_mem_stableProducts (a : Fin 𝔰.ϱ) {z : T.G} (y : T.G)
    (h_inner : ⟪Z.besselVector x, Z.besselVector z⟫_ℂ ≠ 0) :
    ∃ c : Aˣ, c.val ∈ integers ∧ c.val ∈ F.stableProducts a x y ∧
      volume (F.stableProducts a x y) ≤ P.modulus c := by
  obtain ⟨c, hc⟩ : ∃ c : Aˣ, F.stableProducts a x y = {t : A | c⁻¹.val * t ∈ integers} :=
    exists_stableProducts_eq_unit_mul_integers a x y
  obtain ⟨u, hu, v, hv, hux, -⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * z) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  have h_near : F.IsNear (a + 1) x := ⟨u, mem_partialUnitriangularGroup_of_mem_besselU hu,
    boxSet_eq.ge hux⟩
  have hc_mem : c.val ∈ F.stableProducts a x y := hc.ge (by simp)
  have h_volume : volume (F.stableProducts a x y) = P.modulus c := by
    rw [hc, volume_setOf_mul_mem, modulus_inv, inv_inv]
  exact ⟨c, stableProducts_subset h_near hc_mem, hc_mem, h_volume.le⟩

/-- Let `F` be a large lattice datum with level unit `F.levelUnit`. Let `Z` be a group between the
congruence subgroup K(g) and the integral group K. Let `Γ` be a gauge, a notion of size together
with a scale. If the finite Bessel vectors `Z.besselVector x` and `Z.besselVector y` are not
orthogonal, there are u, v in the Bessel unipotent group `besselU` with (a) u x and v y in the box
`F.boxSet` of integral points, and (b) `Γ.HasMatrixSize 2` holding for (v y − u
x) / `F.levelUnit`. -/
theorem exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero {Γ : Gauge F}
    (h_inner : ⟪Z.besselVector x, Z.besselVector y⟫_ℂ ≠ 0) :
    ∃ u ∈ besselU, ∃ v ∈ besselU,
      -- (a)
      u * x ∈ F.boxSet ∧ v * y ∈ F.boxSet ∧
      -- (b)
      Γ.HasMatrixSize 2 (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
  obtain ⟨u, hu, v, hv, hux, h_close⟩ : ∃ u ∈ besselU, ∃ v ∈ besselU,
      u * x ∈ unitaryLevel integers 1 T.splitGram ∧ (u * x)⁻¹ * (v * y) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_inner
  -- `(v y - u x) / g = u x · ((u x)⁻¹ v y - 1) / g` is a product of integral matrices.
  have h_int : IsIntMatrix integers (F.levelUnit⁻¹.val • ((v * y).val.val - (u * x).val.val)) := by
    obtain ⟨hux_int, -⟩ := hux
    obtain ⟨-, h_congr⟩ := h_close
    simpa [mul_sub, mul_assoc, Units.smul_def] using hux_int.isIntMatrix.mul h_congr
  have hvy : v * y ∈ unitaryLevel integers 1 T.splitGram := by
    simpa [mul_assoc] using mul_mem hux (unitaryLevel_le_unitaryLevel_one h_close)
  -- The box is the integral group, and an integral column `ω` has size `1`, as `(ω, ω)` is a
  -- close pair.
  have h_size (ω : 𝔰.BesselIndex → A) (hω : ω ∈ intVectors P.integers 𝔰.BesselIndex) :
      ω ∈ Γ.vecsOfSize 1 := by
    have h_pair : (ω, ω) ∈ F.closePairs := closePairs_eq.ge ⟨hω, by simp⟩
    exact (Γ.mem_vecsOfSize_of_mem_closePairs h_pair).1
  exact ⟨u, hu, v, hv, boxSet_eq.ge hux, boxSet_eq.ge hvy,
    fun i j ↦ mem_ofSize_mono (h_size _ (fun k ↦ h_int k j) i)⟩

section FloorMajorant

variable {j : ℕ}

/-- Let `F` be a large lattice datum with level unit `g`, let `Z` be a group between the congruence
subgroup K(g) = `F.congruenceSubgroup` and the group of integral points, and let `p`, `q` be any two
sequences of units. A point `x` at which the majorant `F.formMajorant` of their form of floor `j`,
for the Bessel vector of `Z`, does not vanish lies in `F.positions`, the set of products of a
conjugate of an element of the Bessel unipotent group `besselU` and an element of K(g). -/
theorem mem_positions_of_formMajorant_ne_zero {p q : ℕ → Aˣ}
    (hx : F.formMajorant j p q Z.besselVector x ≠ 0) :
    x ∈ F.positions := by
  -- Some frames `σ * y` and `σ * y * x` pair; by
  -- `PlaceData.exists_mem_congruenceSubgroup_of_inner_ne_zero`, `x` is then a conjugate by `σ * y`
  -- of an element of `besselU`, times an element of `F.congruenceSubgroup`, which is the form of a
  -- position.
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_formMajorant_ne_zero Z hx
  obtain ⟨σ, -, h_pair⟩ :
      ∃ σ ∈ floorGroup j, ⟪Z.besselVector (σ * y), Z.besselVector (1 * (σ * (y * x)))⟫_ℂ ≠ 0 :=
    exists_ne_zero_of_pivotL1Norm_ne_zero (left_ne_zero_of_mul hy)
  rw [one_mul] at h_pair
  obtain ⟨u, hu, v, hv, -, h_lev⟩ :
      ∃ u ∈ besselU, ∃ v ∈ besselU,
        u * (σ * y) ∈ unitaryLevel integers 1 T.splitGram ∧
        (u * (σ * y))⁻¹ * (v * (σ * (y * x))) ∈ F.congruenceSubgroup :=
    exists_mem_congruenceSubgroup_of_inner_ne_zero Z h_pair
  have h_positions (z : T.G) : z ∈ F.positions ↔
      ∃ a : T.G, (∃ s : T.G, ∃ w ∈ besselU, s⁻¹ * w * s = a) ∧ ∃ k ∈ F.congruenceSubgroup,
        a * k = z := by
    obtain ⟨-, -, -, -, h_eq⟩ := h.volume_le_and_boxSet_closePairs_positions_eq
    rw [h_eq]
    exact Set.mem_mul
  have h_factor :
      (σ * y)⁻¹ * (v⁻¹ * u) * (σ * y) * ((u * (σ * y))⁻¹ * (v * (σ * (y * x)))) = x := by
    simp [mul_assoc]
  exact (h_positions x).2 ⟨_, ⟨σ * y, v⁻¹ * u, mul_mem (inv_mem hv) hu, rfl⟩, _, h_lev, h_factor⟩

/-- Let `d i`, `i < ϱ`, be units of `A` lying in `integers`, and let `σ ≤ 1` satisfy `σ ^ 2 ≤ |d i|`
for `j ≤ i`. Then the `d i` with `j ≤ i` have a common multiple `C` in `integers`, a unit of `A`
fixed by the involution, of modulus at least `σ ^ (4 n)`. -/
theorem exists_star_eq_common_multiple {d : Fin 𝔰.ϱ → Aˣ}
    (hd_int : ∀ i : Fin 𝔰.ϱ, (d i).val ∈ P.integers) {σ : ℝ≥0∞} (hσ_le : σ ≤ 1)
    (hd_modulus : ∀ i : Fin 𝔰.ϱ, j ≤ i → σ ^ 2 ≤ P.modulus (d i)) :
    ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧
      σ ^ (4 * 𝔰.n) ≤ P.modulus C := by
  have hd_star (i : Fin 𝔰.ϱ) : star (d i).val ∈ P.integers :=
    isAdelic.toIsStarStable.star_mem (hd_int i)
  let C : Aˣ := ∏ i : Fin 𝔰.ϱ with j ≤ i.val, d i * star (d i)
  have hC : C.val ∈ P.integers := by simp [C, hd_int, hd_star, prod_mem, mul_mem]
  have hC_star : star C.val = C.val := by simp [C, mul_comm]
  have hC_div (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (C / d i).val ∈ P.integers := by
    have h_quot : C / d i = (∏ k ∈ ({k : Fin 𝔰.ϱ | j ≤ k.val} : Finset (Fin 𝔰.ϱ)).erase i, d k) *
        ∏ k : Fin 𝔰.ϱ with j ≤ k.val, star (d k) := by
      simp [C, hi, prod_mul_distrib, mul_div_right_comm, prod_erase_eq_div]
    simp [h_quot, hd_int, hd_star, prod_mem, mul_mem]
  have h_card : 2 * 2 * #{i : Fin 𝔰.ϱ | j ≤ i.val} ≤ 4 * 𝔰.n := by grind [card_finset_fin_le]
  refine ⟨C, hC, hC_star, hC_div, ?_⟩
  calc σ ^ (4 * 𝔰.n)
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, (σ ^ 2) ^ 2 := by
      simpa [← pow_mul] using pow_le_pow_right_of_le_one' hσ_le h_card
    _ ≤ ∏ i : Fin 𝔰.ϱ with j ≤ i.val, P.modulus (d i) ^ 2 :=
      prod_le_prod fun i hi ↦ pow_le_pow_left' (hd_modulus i (by simpa using hi)) 2
    _ = P.modulus C := by simp [C, sq]

end FloorMajorant

/-- The moduli of units `c`, `C` can not satisfy all of `σ ^ (4 n) ≤ modulus C`,
`modulus (c⁻¹ C ^ (99 n)) ≤ L ^ (10 n · 99 n)` and `modulus c * L ^ (10 n · 99 n) ≤ σ ^ (400 n²)`
for `σ < 1` and `n = 𝔰.n`: since `4 · 99 < 400`, they would give `X < X` for
`X = modulus (C ^ (99 n))`. -/
private lemma not_modulus_mul_pow_le_of_lt_one {c C : Aˣ} {σ L : ℝ≥0∞} (hσ_lt : σ < 1)
    (hC_md : σ ^ (4 * 𝔰.n) ≤ P.modulus C)
    (h_md : P.modulus (c⁻¹ * C ^ (99 * 𝔰.n)).val ≤ L ^ (10 * 𝔰.n * (99 * 𝔰.n))) :
    ¬P.modulus c * L ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2) := by
  intro hσ_bound
  let X : ℝ≥0∞ := P.modulus (C ^ (99 * 𝔰.n)).val
  have hX_zero : X ≠ 0 := by simp [X]
  have hX_top : X ≠ ∞ := by simp [X]
  have hX_lt : X < X :=
    calc X = P.modulus c * P.modulus (c⁻¹ * C ^ (99 * 𝔰.n)).val := by simp [X, ← map_mul]
      _ ≤ σ ^ (400 * 𝔰.n ^ 2) := by grw [h_md, hσ_bound]
      _ ≤ σ * (σ ^ (4 * 𝔰.n)) ^ (99 * 𝔰.n) := by
        simpa only [← pow_mul, ← pow_succ'] using pow_le_pow_right_of_le_one' hσ_lt.le (by lia)
      _ ≤ σ * X := by grw [hC_md, ← map_pow, ← C.val_pow_eq_pow_val]
      _ < X := by simpa using ENNReal.mul_lt_mul_left hX_zero hX_top hσ_lt
  exact hX_lt.false

/-- Let `F` be a large lattice datum with level unit `g`, let `Z` be a group between the congruence
subgroup of level `g` and the group of integral points, let `n = 𝔰.n`, and let `Γ` be the gauge of
scale `α`, in which size 1 means that `α` times the element lies in `integers` and
`Γ.loss = 2 / modulus α`. Let `c` divide every common denominator in `integers` of the entries of
`(x - 1) / g`, let `σ < 1` satisfy `modulus c * Γ.loss ^ (10 n · 99 n) ≤ σ ^ (400 n²)`, let `p`, `q`
be heads of length `j` for `Γ`, and let `g⁻¹` have size 1 if `j ≠ 0`. Suppose that the Bessel
vectors of `Z` at `y` and `y * x` are not orthogonal and that these two points, moved back by the
Weyl elements `weylElem j p` and `weylElem j q`, are near at `j`. Then for some `i ≥ j` the set
`F.stableProducts i y x`, the coordinates at the dual of e_i of the vectors that are stable at `y`
and `y * x`, has volume at most `σ ^ 2`. -/
theorem exists_volume_stableProducts_le {j : ℕ} {p q : ℕ → Aˣ} {Γ : Gauge F}
    {α : Aˣ} {hα_mem : α.val ∈ integers} {hα_star : star α.val = α.val}
    (hΓ : Γ = h.gauge α hα_mem hα_star) (hp_head : Γ.IsHead j p) (hq_head : Γ.IsHead j q)
    (hg_size : j ≠ 0 → F.levelUnit⁻¹.val ∈ Γ.ofSize 1) {c : Aˣ} {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hσ_bound : P.modulus c * Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) ≤ σ ^ (400 * 𝔰.n ^ 2))
    (h_den : ∀ ε : A, ε ∈ integers →
      (∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) →
        c⁻¹.val * ε ∈ integers)
    (h_pair : ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ≠ 0)
    (hp_near : F.IsNear j ((weylElem j p)⁻¹ * y))
    (hq_near : F.IsNear j ((weylElem j q)⁻¹ * (y * x))) :
    ∃ i : Fin 𝔰.ϱ, j ≤ i ∧ volume (F.stableProducts i y x) ≤ σ ^ 2 := by
  by_contra! h_large
  -- Each ideal holds a unit `d i` lying in `integers` whose modulus bounds the volume of the ideal.
  have h_units (i : Fin 𝔰.ϱ) : ∃ d : Aˣ, d.val ∈ integers ∧ d.val ∈ F.stableProducts i y x ∧
      volume (F.stableProducts i y x) ≤ P.modulus d :=
    exists_unit_mem_stableProducts Z i x h_pair
  choose d hd_int hd_mem hd_vol using h_units
  obtain ⟨C, hC, hC_star, hC_div, hC_md⟩ : ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, j ≤ i → (C / d i).val ∈ P.integers) ∧ σ ^ (4 * 𝔰.n) ≤ P.modulus C :=
    exists_star_eq_common_multiple hd_int hσ_lt.le fun i hi ↦
      (h_large i hi).le.trans (hd_vol i)
  -- In the gauge of scale `α ^ (10 * 𝔰.n) * C` every `(d i)⁻¹`, `j ≤ i`, has size 1, so by
  -- `Gauge.hasMatrixSize_sub_one_of_stableProducts` the matrix `(x - 1) / g` has size `99 * 𝔰.n`.
  have h_scale : (α ^ (10 * 𝔰.n) * C).val ∈ integers := mul_mem (pow_mem hα_mem _) hC
  let Γ' : Gauge F :=
    h.gauge (α ^ (10 * 𝔰.n) * C) h_scale (by simp [hα_star, hC_star])
  have h_subset : Γ.ofSize (10 * 𝔰.n) ⊆ Γ'.ofSize 1 := by
    intro b hb
    have hb_int : α.val ^ (10 * 𝔰.n) * b ∈ integers := by simpa [hΓ] using hb
    simpa [Γ', mul_left_comm C.val, mul_assoc] using mul_mem hC hb_int
  have hd_inv (i : Fin 𝔰.ϱ) (hi : j ≤ i) : (d i)⁻¹.val ∈ Γ'.ofSize 1 := by
    simpa [Γ', mul_assoc, div_eq_mul_inv] using mul_mem (pow_mem hα_mem _) (hC_div i hi)
  have h_size : Γ'.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ'.hasMatrixSize_sub_one_of_stableProducts Γ hp_head hq_head hg_size (fun _ ↦ h_subset)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z h_pair) hp_near hq_near
      fun i hi ↦ ⟨d i, hd_mem i, hd_inv i hi⟩
  -- That power of the scale is then a common denominator, so `c` divides it.
  have h_entries (i k : 𝔰.BesselIndex) :
      (α ^ (10 * 𝔰.n) * C).val ^ (99 * 𝔰.n) * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈
        integers :=
    h_size i k
  have h_dvd : c⁻¹.val * (α ^ (10 * 𝔰.n) * C).val ^ (99 * 𝔰.n) ∈ integers :=
    h_den _ (pow_mem h_scale _) h_entries
  have h_md : P.modulus (c⁻¹ * C ^ (99 * 𝔰.n)).val ≤ Γ.loss ^ (10 * 𝔰.n * (99 * 𝔰.n)) := by
    refine Γ.modulus_le _ _ ?_
    simpa [hΓ, ← pow_mul, mul_left_comm c⁻¹.val, mul_pow] using h_dvd
  -- Compare moduli (`not_modulus_mul_pow_le_of_lt_one`).
  exact not_modulus_mul_pow_le_of_lt_one hσ_lt hC_md h_md hσ_bound

/-- **Lemma R** (deep vector, radical case). Let `F` be a large lattice datum with level unit `g`,
and let `c` be a unit of `A` that divides every common denominator in `R = integers` of the entries
of `(x - 1) / g` and generates a radical ideal: `c⁻¹ ε ^ N ∈ R` with `ε ∈ R` forces `c⁻¹ ε ∈ R`.
Let `σ < 1` with `modulus c < σ ^ (4 n)`. If the Bessel vectors of `Z` at `y` and `y * x` are not
orthogonal and `y`, `y * x` are near at `0`, then some set `F.stableProducts i y x` has volume at
most `σ ^ 2`. Unlike `exists_volume_stableProducts_le`, no power of a loss and no root `400 n²`
enters: the common multiple `C` of the units of the sets (`exists_star_eq_common_multiple`) gives
`c ∣ C ^ (99 n)`, hence `c ∣ C` by radicality, hence `modulus C ≤ modulus c`. -/
theorem exists_volume_stableProducts_le_of_isRadical {c : Aˣ} {σ : ℝ≥0∞} (hσ_lt : σ < 1)
    (hc_rad : ∀ ε : A, ε ∈ integers → ∀ N : ℕ, c⁻¹.val * ε ^ N ∈ integers →
      c⁻¹.val * ε ∈ integers)
    (hσ_bound : P.modulus c < σ ^ (4 * 𝔰.n))
    (h_den : ∀ ε : A, ε ∈ integers →
      (∀ i k : 𝔰.BesselIndex, ε * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers) →
        c⁻¹.val * ε ∈ integers)
    (h_pair : ⟪Z.besselVector y, Z.besselVector (y * x)⟫_ℂ ≠ 0)
    (hp_near : F.IsNear 0 ((weylElem 0 1)⁻¹ * y))
    (hq_near : F.IsNear 0 ((weylElem 0 1)⁻¹ * (y * x))) :
    ∃ i : Fin 𝔰.ϱ, volume (F.stableProducts i y x) ≤ σ ^ 2 := by
  by_contra! h_large
  have h_units (i : Fin 𝔰.ϱ) : ∃ d : Aˣ, d.val ∈ integers ∧ d.val ∈ F.stableProducts i y x ∧
      volume (F.stableProducts i y x) ≤ P.modulus d :=
    exists_unit_mem_stableProducts Z i x h_pair
  choose d hd_int hd_mem hd_vol using h_units
  obtain ⟨C, hC, hC_star, hC_div, hC_md⟩ : ∃ C : Aˣ, C.val ∈ P.integers ∧ star C.val = C.val ∧
      (∀ i : Fin 𝔰.ϱ, 0 ≤ i.val → (C / d i).val ∈ P.integers) ∧ σ ^ (4 * 𝔰.n) ≤ P.modulus C :=
    exists_star_eq_common_multiple hd_int hσ_lt.le fun i _ ↦ (h_large i).le.trans (hd_vol i)
  -- The gauge of scale `1` carries the heads; in the gauge of scale `C` every `(d i)⁻¹` has size 1.
  let Γ : Gauge F := h.gauge 1 (one_mem integers) (star_one A)
  have h_head : Γ.IsHead 0 1 := by simp [IsHead, Γ]
  let Γ' : Gauge F := h.gauge C hC hC_star
  have hd_inv (i : Fin 𝔰.ϱ) : (d i)⁻¹.val ∈ Γ'.ofSize 1 := by
    simpa [Γ', div_eq_mul_inv] using hC_div i (Nat.zero_le _)
  have h_size : Γ'.HasMatrixSize (99 * 𝔰.n) (F.levelUnit⁻¹.val • (x.val.val - 1)) :=
    Γ'.hasMatrixSize_sub_one_of_stableProducts Γ h_head h_head (hM := by simp) (hS := by simp)
      (exists_mem_boxSet_hasMatrixSize_of_inner_ne_zero Z h_pair) hp_near hq_near
      fun i _ ↦ ⟨d i, hd_mem i, hd_inv i⟩
  have h_entries (i k : 𝔰.BesselIndex) :
      C.val ^ (99 * 𝔰.n) * (F.levelUnit⁻¹.val • (x.val.val - 1)) i k ∈ integers :=
    h_size i k
  -- So `c ∣ C ^ (99 n)`, hence `c ∣ C`, and `modulus C ≤ modulus c < σ ^ (4 n) ≤ modulus C`.
  have h_dvd : c⁻¹.val * C.val ∈ integers := hc_rad _ hC _ (h_den _ (pow_mem hC _) h_entries)
  have h_le : P.modulus C ≤ P.modulus c :=
    calc P.modulus C = P.modulus c * P.modulus (c⁻¹ * C).val := by simp [← map_mul]
      _ ≤ P.modulus c := by grw [modulus_le_one (c⁻¹ * C) (by simpa using h_dvd), mul_one]
  exact (hσ_bound.trans_le hC_md).not_ge h_le


end IntegralPlace.IsLargeLatticeData

end New.Floors

end
