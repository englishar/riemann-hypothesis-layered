import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# A nearest lattice point outside a dilated polytope

This is the geometric half of the interpolation lemma (OpenAI, *Uniform exclusion of
Landau–Siegel zeros*, proof of Lemma 3). Let `S ⊆ ℤ⁴` be finite and nonempty, `P` its convex hull
and `𝒦 = 4P`. Let `Z ⊆ ℤ⁴` be a nonempty set of lattice points outside `𝒦` (in the application,
the points where an auxiliary polynomial does not vanish). Choose `m ∈ Z` as close to `𝒦` as
possible, let `y` be the nearest point of `𝒦` and `h = m - y ≠ 0`. Then:

* `h · (x - y) ≤ 0` on `𝒦`, so `y / 4` lies on the face `G` of `P` where `h · v` is largest; by
  Carathéodory it is a convex combination of at most four vertices `u ∈ S ∩ G`, one with weight
  at least `1/4`, so `y - u ∈ 3P` (3.4);
* for `n ∈ S` off `G`, the point `m + n - u` is strictly closer to `𝒦` than `m` (3.5), so it is not
  in `Z` (3.6);
* the points of `S ∩ G` lie on an integer hyperplane `r · v = r · u`, `r ≠ 0`.

We work in `ℝ⁴ = Fin 4 → ℝ` with the dot product, and measure distances by its square.

## Main results

* `SiegelZeros.exists_int_orthogonal`: integer vectors orthogonal to a nonzero real vector are
  orthogonal to a nonzero integer vector.
* `SiegelZeros.exists_translate_off_face`: the nearest-point argument.
-/

namespace SiegelZeros

open Finset Matrix
open scoped Pointwise

/-- A lattice point of `ℤⁿ` as a point of `ℝⁿ`. -/
def toR {n : ℕ} (m : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (m i : ℝ)

@[simp] theorem toR_apply {n : ℕ} (m : Fin n → ℤ) (i : Fin n) : toR m i = m i := rfl

theorem toR_add {n : ℕ} (m m' : Fin n → ℤ) : toR (m + m') = toR m + toR m' := by
  ext i; simp

theorem toR_sub {n : ℕ} (m m' : Fin n → ℤ) : toR (m - m') = toR m - toR m' := by
  ext i; simp

/-! ### A rational hyperplane through integer points -/

/-- If the integer vectors `d ∈ T` are all orthogonal to a nonzero real vector `h`, they are all
orthogonal to a nonzero integer vector `r`. (Their `ℚ`-span is a proper subspace, since a
`ℚ`-linear combination of them is still orthogonal to `h`.) -/
theorem exists_int_orthogonal {n : ℕ} (T : Set (Fin n → ℤ)) {h : Fin n → ℝ} (hh : h ≠ 0)
    (hT : ∀ d ∈ T, ∑ i, h i * d i = 0) :
    ∃ r : Fin n → ℤ, r ≠ 0 ∧ ∀ d ∈ T, ∑ i, r i * d i = 0 := by
  classical
  let cast : (Fin n → ℤ) → (Fin n → ℚ) := fun d i ↦ d i
  let V := Submodule.span ℚ (cast '' T)
  -- `x ↦ h · x` is `ℚ`-linear on `ℚⁿ`, vanishes on `V`, and is not zero
  let ψ : (Fin n → ℚ) →ₗ[ℚ] ℝ :=
    { toFun := fun x ↦ ∑ i, h i * x i
      map_add' := fun x y ↦ by simp [mul_add, sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply, Rat.smul_def,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hV : V ≤ LinearMap.ker ψ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨d, hd, rfl⟩
    simpa [ψ, cast] using hT d hd
  have hψ : ψ ≠ 0 := by
    intro h0
    apply hh
    funext i
    have := LinearMap.congr_fun h0 (Pi.single i 1)
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at this
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)] at this
    simpa using this
  have hlt : V < ⊤ :=
    lt_of_le_of_lt hV (lt_top_iff_ne_top.2 fun hk ↦ hψ (LinearMap.ker_eq_top.1 hk))
  obtain ⟨f, hf, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  -- the coefficients of `f`
  let q : Fin n → ℚ := fun i ↦ f (Pi.single i 1)
  have hfq (x : Fin n → ℚ) : f x = ∑ i, q i * x i := by
    have hx : x = ∑ i, x i • Pi.single i (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [q, map_sum, mul_comm]
  have hq : q ≠ 0 := by
    intro h0
    apply hf
    ext x
    simp [hfq, h0]
  have hfd (d : Fin n → ℤ) (hd : d ∈ T) : f (cast d) = 0 := by
    have : f (cast d) ∈ V.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨d, hd, rfl⟩)
    simpa [hfV] using this
  -- clear denominators
  let D : ℕ := ∏ j, (q j).den
  let r : Fin n → ℤ := fun i ↦ (q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ)
  have hr (i : Fin n) : (r i : ℚ) = q i * D := by
    simp only [r, D, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Nat.cast_prod]
    rw [← mul_prod_erase univ (fun j ↦ ((q j).den : ℚ)) (mem_univ i), ← mul_assoc,
      Rat.mul_den_eq_num]
  have hD : (D : ℚ) ≠ 0 := by
    simp only [D, Nat.cast_prod]
    exact prod_ne_zero_iff.2 fun j _ ↦ by exact_mod_cast (q j).den_nz
  refine ⟨r, fun h0 ↦ hq (funext fun i ↦ ?_), fun d hd ↦ ?_⟩
  · have := hr i
    rw [h0, Pi.zero_apply, Int.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_right hD
  · have h1 : ((∑ i, r i * d i : ℤ) : ℚ) = D * f (cast d) := by
      push_cast
      rw [hfq, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hr]
      simp [cast]
      ring
    rw [hfd d hd, mul_zero] at h1
    exact_mod_cast h1

/-! ### Squared distances -/

/-- If `h · w > 0`, moving from `h` a little in the direction `-w` shortens it. -/
theorem exists_dot_sub_smul_lt {h w : Fin 4 → ℝ} (hw : 0 < h ⬝ᵥ w) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (h - η • w) ⬝ᵥ (h - η • w) < h ⬝ᵥ h := by
  have hQ : 0 < w ⬝ᵥ w := by
    have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    refine hnn.lt_of_ne fun h0 ↦ ?_
    have : w = 0 := dotProduct_self_eq_zero.1 h0.symm
    simp [this] at hw
  set B := h ⬝ᵥ w
  set Q := w ⬝ᵥ w
  refine ⟨min 1 (B / Q), lt_min one_pos (div_pos hw hQ), min_le_left _ _, ?_⟩
  set η := min 1 (B / Q)
  have hη : 0 < η := lt_min one_pos (div_pos hw hQ)
  have hηQ : η * Q ≤ B := by
    calc η * Q ≤ B / Q * Q := by gcongr; exact min_le_right _ _
      _ = B := div_mul_cancel₀ B hQ.ne'
  have hexp : (h - η • w) ⬝ᵥ (h - η • w) = h ⬝ᵥ h - 2 * η * B + η ^ 2 * Q := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w h]
    ring
  rw [hexp]
  nlinarith

variable (S : Finset (Fin 4 → ℤ))

/-- The dilated polytope `𝒦 = 4 conv(S)`. -/
def bigHull : Set (Fin 4 → ℝ) := (4 : ℝ) • convexHull ℝ (toR '' (S : Set (Fin 4 → ℤ)))

theorem isCompact_bigHull : IsCompact (bigHull S) := by
  have h : IsCompact (convexHull ℝ (toR '' (S : Set (Fin 4 → ℤ)))) :=
    (S.finite_toSet.image _).isCompact_convexHull ℝ
  exact h.smul (4 : ℝ)

theorem convex_bigHull : Convex ℝ (bigHull S) := (convex_convexHull ℝ _).smul (4 : ℝ)

variable {S}

theorem bigHull_nonempty (hS : S.Nonempty) : (bigHull S).Nonempty := by
  obtain ⟨n, hn⟩ := hS
  exact ⟨(4 : ℝ) • toR n, Set.smul_mem_smul_set (subset_convexHull ℝ _ ⟨n, hn, rfl⟩)⟩

/-- The square of the Euclidean distance. -/
def sqDist (x y : Fin 4 → ℝ) : ℝ := (x - y) ⬝ᵥ (x - y)

theorem exists_nearest (hS : S.Nonempty) (x : Fin 4 → ℝ) :
    ∃ y ∈ bigHull S, ∀ z ∈ bigHull S, sqDist x y ≤ sqDist x z := by
  obtain ⟨y, hy, hmin⟩ := (isCompact_bigHull S).exists_isMinOn (bigHull_nonempty hS)
    (Continuous.continuousOn (f := fun z ↦ sqDist x z) (by unfold sqDist; fun_prop))
  exact ⟨y, hy, fun z hz ↦ hmin hz⟩

/-- A nearest point of `𝒦 = 4 conv(S)` to `x`. -/
noncomputable def nearest (hS : S.Nonempty) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (exists_nearest hS x).choose

theorem nearest_mem (hS : S.Nonempty) (x : Fin 4 → ℝ) : nearest hS x ∈ bigHull S :=
  (exists_nearest hS x).choose_spec.1

theorem sqDist_nearest_le (hS : S.Nonempty) (x : Fin 4 → ℝ) {z : Fin 4 → ℝ}
    (hz : z ∈ bigHull S) : sqDist x (nearest hS x) ≤ sqDist x z :=
  (exists_nearest hS x).choose_spec.2 z hz

/-- The squared distance from `x` to `𝒦`. -/
noncomputable def gap (hS : S.Nonempty) (x : Fin 4 → ℝ) : ℝ := sqDist x (nearest hS x)

/-- Only finitely many lattice points are within a given distance of `𝒦`. -/
theorem finite_gap_le (hS : S.Nonempty) (ρ : ℝ) :
    {m : Fin 4 → ℤ | gap hS (toR m) ≤ ρ}.Finite := by
  obtain ⟨R, hR⟩ := (isCompact_bigHull S).isBounded.exists_norm_le
  obtain ⟨B, hB⟩ := exists_nat_ge (R + ρ + 1)
  refine (Set.Finite.pi (t := fun _ : Fin 4 ↦ Set.Icc (-(B : ℤ)) B)
    fun _ ↦ Set.finite_Icc _ _).subset fun m hm i _ ↦ ?_
  have hy := nearest_mem hS (toR m)
  set y := nearest hS (toR m)
  have hsum : sqDist (toR m) y = ∑ j, (m j - y j) ^ 2 := by
    simp [sqDist, dotProduct, pow_two]
  have h1 : (m i - y i) ^ 2 ≤ ρ := by
    have : (m i - y i) ^ 2 ≤ ∑ j, (m j - y j) ^ 2 :=
      single_le_sum (f := fun j ↦ ((m j : ℝ) - y j) ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i)
    have hm' : gap hS (toR m) ≤ ρ := hm
    unfold gap at hm'
    linarith
  have h2 := abs_le.1 ((norm_le_pi_norm y i).trans (hR y hy))
  have h3 : |(m i : ℝ) - y i| ≤ (m i - y i) ^ 2 + 1 := by
    nlinarith [abs_nonneg ((m i : ℝ) - y i), sq_abs ((m i : ℝ) - y i)]
  have h4 := abs_le.1 h3
  have hlo : (-(B : ℝ)) ≤ m i := by linarith
  have hhi : (m i : ℝ) ≤ B := by linarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-! ### The nearest-point argument -/

/-- **The nearest-point argument of Lemma 3.** Let `S ⊆ ℤ⁴` be finite and nonempty and `Z ⊆ ℤ⁴`
nonempty and disjoint from `4 · conv(S)`. Then there are `m ∈ Z`, `u ∈ S` and a nonzero integer
vector `r` such that every `n ∈ S` either lies on the hyperplane `r · n = r · u` or has
`m + n - u ∉ Z`. -/
theorem exists_translate_off_face (hS : S.Nonempty) (Z : Set (Fin 4 → ℤ)) (hZ : Z.Nonempty)
    (hK : ∀ m ∈ Z, toR m ∉ bigHull S) :
    ∃ m ∈ Z, ∃ u ∈ S, ∃ r : Fin 4 → ℤ, r ≠ 0 ∧
      ∀ n ∈ S, ∑ i, r i * n i = ∑ i, r i * u i ∨ m + n - u ∉ Z := by
  classical
  -- `m ∈ Z` as close to `𝒦` as possible
  obtain ⟨m₀, hm₀⟩ := hZ
  obtain ⟨m, ⟨hmZ, -⟩, hmin'⟩ := Set.exists_min_image
    {m | m ∈ Z ∧ gap hS (toR m) ≤ gap hS (toR m₀)} (fun m ↦ gap hS (toR m))
    ((finite_gap_le hS _).subset fun _ hm ↦ hm.2) ⟨m₀, hm₀, le_rfl⟩
  have hmin : ∀ m' ∈ Z, gap hS (toR m) ≤ gap hS (toR m') := fun m' hm' ↦ by
    rcases le_or_gt (gap hS (toR m')) (gap hS (toR m₀)) with h | h
    · exact hmin' m' ⟨hm', h⟩
    · exact (hmin' m₀ ⟨hm₀, le_rfl⟩).trans h.le
  -- the nearest point `y` and the direction `h = m - y`
  set y := nearest hS (toR m)
  have hy : y ∈ bigHull S := nearest_mem hS _
  set h := toR m - y with h_def
  have hh : h ≠ 0 := fun h0 ↦ hK m hmZ (by rwa [sub_eq_zero.1 h0])
  have hgap : gap hS (toR m) = h ⬝ᵥ h := rfl
  -- a lattice point of `Z` strictly closer to `𝒦` than `m` is impossible
  have hcloser (m' : Fin 4 → ℤ) (hm' : m' ∈ Z) (z : Fin 4 → ℝ) (hz : z ∈ bigHull S)
      (hlt : sqDist (toR m') z < h ⬝ᵥ h) : False := by
    have := (sqDist_nearest_le hS (toR m') hz).trans_lt hlt
    exact (hmin m' hm').not_gt (by rwa [hgap])
  -- the variational inequality `h · (x - y) ≤ 0` on `𝒦`
  have hvar (x : Fin 4 → ℝ) (hx : x ∈ bigHull S) : h ⬝ᵥ (x - y) ≤ 0 := by
    by_contra hpos
    obtain ⟨η, hη0, hη1, hlt⟩ := exists_dot_sub_smul_lt (not_le.1 hpos)
    refine hcloser m hmZ (y + η • (x - y)) ((convex_bigHull S).add_smul_sub_mem hy hx
      ⟨hη0.le, hη1⟩) ?_
    have heq : toR m - (y + η • (x - y)) = h - η • (x - y) := by
      rw [h_def]
      abel
    unfold sqDist
    rw [heq]
    exact hlt
  -- `y = 4 y₄` with `y₄` maximising `h · v` on `conv(S)`
  obtain ⟨y₄, hy₄, hyy₄⟩ := Set.mem_smul_set.1 hy
  set c := h ⬝ᵥ y₄
  have hface (w : Fin 4 → ℝ) (hw : w ∈ convexHull ℝ (toR '' (S : Set (Fin 4 → ℤ)))) :
      h ⬝ᵥ w ≤ c := by
    have := hvar ((4 : ℝ) • w) (Set.smul_mem_smul_set hw)
    rw [← hyy₄, ← smul_sub, dotProduct_smul, dotProduct_sub, smul_eq_mul] at this
    linarith
  -- Carathéodory: `y₄ = ∑ wtᵢ zᵢ`, with affinely independent vertices `zᵢ` of `S`
  obtain ⟨ι, _, z, wt, hzS, hzind, hwt0, hwt1, hwtz⟩ := eq_pos_convex_span_of_mem_convexHull hy₄
  have hzhull (i : ι) : z i ∈ convexHull ℝ (toR '' (S : Set (Fin 4 → ℤ))) :=
    subset_convexHull ℝ _ (hzS ⟨i, rfl⟩)
  -- every vertex used is on the face `h · v = c`
  have hzc (i : ι) : h ⬝ᵥ z i = c := by
    have h1 : ∑ j, wt j * h ⬝ᵥ z j = c := by
      simp only [c, ← hwtz, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    have hsum : ∑ j, wt j * (c - h ⬝ᵥ z j) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hwt1, one_mul, h1, sub_self]
    have := (sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hwt0 j).le (sub_nonneg.2 (hface _ (hzhull j)))).1 hsum i (mem_univ i)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (hwt0 i).ne'
    · linarith
  -- at most four vertices: they are affinely independent in the hyperplane `h · v = c`
  have hcard : Fintype.card ι ≤ 4 := by
    have hne : Nonempty ι := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp at hwt1
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ h ⬝ᵥ x
        map_add' := dotProduct_add h
        map_smul' := fun a x ↦ dotProduct_smul a h x }
    have hspan : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker φ := by
      rw [vectorSpan_def]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      simp [φ, dotProduct_sub, hzc]
    have hrange : 1 ≤ Module.finrank ℝ (LinearMap.range φ) := by
      rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      intro h0
      have := LinearMap.congr_fun h0 h
      apply hh
      simpa [φ, dotProduct_self_eq_zero] using this
    have hker := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at hker
    have := (Submodule.finrank_mono hspan).trans_eq rfl
    rw [hzind.finrank_vectorSpan hk] at this
    omega
  -- a vertex `u` with weight at least `1/4`
  obtain ⟨i₀, hi₀⟩ : ∃ i, (1 : ℝ) / 4 ≤ wt i := by
    by_contra hall
    push Not at hall
    have hne : (univ : Finset ι).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, univ_eq_empty_iff] at hne
      simp at hwt1
    have := sum_lt_sum_of_nonempty hne fun i _ ↦ hall i
    rw [hwt1, sum_const, card_univ, nsmul_eq_mul] at this
    have h4 : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hcard
    linarith
  obtain ⟨u, huS, hu⟩ := hzS ⟨i₀, rfl⟩
  have hcu : h ⬝ᵥ toR u = c := hu ▸ hzc i₀
  -- `y - u ∈ 3 conv(S)`, so `y + n - u ∈ 𝒦` for `n ∈ S` (3.4)
  have hthird : (1 / 3 : ℝ) • (y - toR u) ∈ convexHull ℝ (toR '' (S : Set (Fin 4 → ℤ))) := by
    have hy' : (1 / 3 : ℝ) • (y - toR u) =
        ∑ i, ((4 * wt i - if i = i₀ then 1 else 0) / 3) • z i := by
      rw [← hyy₄, ← hwtz, hu]
      ext j
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      have hterm (i : ι) : (4 * wt i - if i = i₀ then 1 else 0) / 3 * z i j =
          4 / 3 * (wt i * z i j) - if i = i₀ then z i₀ j / 3 else 0 := by
        split_ifs with hi
        · subst hi
          ring
        · ring
      rw [sum_congr rfl fun i _ ↦ hterm i, sum_sub_distrib, ← mul_sum, sum_ite_eq',
        ite_eq_left_iff.2 fun h ↦ absurd (mem_univ _) h]
      ring
    rw [hy']
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ ?_) ?_ fun i _ ↦ hzhull i
    · split_ifs with hi
      · subst hi; linarith
      · linarith [(hwt0 i).le]
    · have hterm (i : ι) : (4 * wt i - if i = i₀ then 1 else 0) / 3 =
          4 / 3 * wt i - if i = i₀ then 1 / 3 else 0 := by
        split_ifs <;> ring
      rw [sum_congr rfl fun i _ ↦ hterm i, sum_sub_distrib, ← mul_sum, hwt1, sum_ite_eq',
        ite_eq_left_iff.2 fun h ↦ absurd (mem_univ _) h]
      norm_num
  have hshift (n : Fin 4 → ℤ) (hn : n ∈ S) : y + toR n - toR u ∈ bigHull S := by
    have hmem := (convex_convexHull ℝ (toR '' (S : Set (Fin 4 → ℤ)))) hthird
      (subset_convexHull ℝ _ ⟨n, hn, rfl⟩) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have heq : y + toR n - toR u =
        (4 : ℝ) • ((3 / 4 : ℝ) • ((1 / 3 : ℝ) • (y - toR u)) + (1 / 4 : ℝ) • toR n) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Set.smul_mem_smul_set hmem
  -- off the face, `m + n - u` is closer to `𝒦` (3.5), so it is not in `Z` (3.6)
  have hoff (n : Fin 4 → ℤ) (hn : n ∈ S) (hlt : h ⬝ᵥ toR n < c) : m + n - u ∉ Z := by
    intro hZ'
    set w := toR u - toR n
    have hw : 0 < h ⬝ᵥ w := by
      simp only [w, dotProduct_sub, hcu]
      linarith
    obtain ⟨η, hη0, hη1, hlt'⟩ := exists_dot_sub_smul_lt hw
    have hy' := hshift n hn
    refine hcloser _ hZ' (y + toR n - toR u + η • (y - (y + toR n - toR u)))
      ((convex_bigHull S).add_smul_sub_mem hy' hy ⟨hη0.le, hη1⟩) ?_
    have hyy : y - (y + toR n - toR u) = w := by
      simp only [w]
      abel
    have heq : toR (m + n - u) - (y + toR n - toR u + η • (y - (y + toR n - toR u))) =
        h - η • w := by
      rw [hyy, toR_sub, toR_add, h_def]
      abel
    unfold sqDist
    rw [heq]
    exact hlt'
  -- the face is in an integer hyperplane through `u`
  obtain ⟨r, hr0, hr⟩ := exists_int_orthogonal ((fun n ↦ n - u) '' {n | n ∈ S ∧ h ⬝ᵥ toR n = c})
    hh (by
      rintro _ ⟨n, ⟨-, hnc⟩, rfl⟩
      have : h ⬝ᵥ toR (n - u) = 0 := by rw [toR_sub, dotProduct_sub, hnc, hcu, sub_self]
      simpa [dotProduct] using this)
  refine ⟨m, hmZ, u, huS, r, hr0, fun n hn ↦ ?_⟩
  rcases (hface _ (subset_convexHull ℝ _ ⟨n, hn, rfl⟩)).lt_or_eq with hlt | heq
  · exact .inr (hoff n hn hlt)
  · left
    have := hr _ ⟨n, ⟨hn, heq⟩, rfl⟩
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib] at this
    linarith

end SiegelZeros
