module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Finset.Functor
import Mathlib.Topology.Algebra.Group.Units
public import Strip.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients
public import Strip.Lib.Adelic.AutomorphicForms.Basic
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.SiegelWeil.RallisInner.VacuumSummability
public import Strip.Lib.SiegelWeil.UnramifiedSeries.RallisSeries
public import Galois.Interface.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Galois.Interface.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients

/-!
# The series of translates weighted by the coefficients of the vacuum

This file proves, for `2 n < m`, that the series `New.SiegelWeil.rallisSeries` converges uniformly
(the coefficients are absolutely summable by `New.SiegelWeil.summable_norm_vacuumCoeff`, from the
doubling formula), that it keeps levels and forms and that it is multiplicative over the places. The
last section defines the sum of the coefficients `New.SiegelWeil.vacuumSum` and writes it as a
product over the pairs of conjugate places.

Let `G_f` be the finite adelic unitary group of rank `n` over the CM field `E`, and let `A` be a set
of finite places. The series `∑ mc(γ) R(γ) y` runs over the cosets `γ` of the points integral at
`A`; here `R` is right translation and `mc(γ)` is the coefficient of the vacuum for a second space
of rank `m`, of modulus `[γ L : L ∩ γ L] ^ (-m / 2)` for the standard lattice `L`. In the inner
product formula `A` is the set of the places off the level and its conjugate.

## Main definitions and results

* `New.SiegelWeil.exists_form_eq_rallisSeries`: the series keeps forms and their levels.
* `New.SiegelWeil.rallisSeries_union`: the series is multiplicative over the places.

Notions from other files:
* `localLevel n A`: the points of `G_f` integral at the places of `A`; `stdLevel E n`: the points
  integral at all finite places; `supportedOn n A`: the points with component `1` outside `A` and
  its conjugate, whose union is `A.conjClosure`.
* `HasLevel y K`: right translation by each point of `K` fixes the function `y` on the adelic points
  `G E s`, the products of a point of `GInf E s` (the real points, the only part that depends on the
  signs `s : n → ℤˣ`) and a point of `Gf E n`.
* `New.SiegelWeil.rallisSeries M b A y`: the series `∑ mc(q) R(q) y`, with coefficient
  `New.SiegelWeil.vacuumCoeff M b` and right translation taken at `New.SiegelWeil.cosetRep q`.
* `New.SiegelWeil.IsUnramifiedOn`: `b ∘ det` is trivial on the integral finite points supported on
  `A` and its conjugate.

## Relation to the literature

Part of a known result: non-vanishing of theta lifts in large rank. See
`Strip.Lib.SiegelWeil.RallisInner.SharpData`. The series is the contribution of the unramified places to
Rallis' inner product formula, left as a sum over cosets instead of being evaluated as an L-value;
for the constant `1` in rank one it is evaluated in `New.vacuumSum_eq_L_div_eulerProd`.
-/

@[expose] public section

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

/-! ### Multiplicativity over the places -/

/-- The series is multiplicative over the places. Let `2 * card n < card m`, let `A₂` be disjoint
from `A₁` and its conjugate, let `b ∘ det` be unramified on `A₁ ∪ A₂`, and let `y` be bounded and
fixed by the integral points supported on `A₁ ∪ A₂` and its conjugate. The series of `y` at
`A₁ ∪ A₂` is the series at `A₁` of the series of `y` at `A₂`. -/
lemma rallisSeries_union {A₁ A₂ : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (h_disj : Disjoint A₁.conjClosure A₂) (hb : IsUnramifiedOn b n (A₁ ∪ A₂))
    (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n (A₁ ∪ A₂))) :
    rallisSeries (card m) b (A₁ ∪ A₂) y =
      rallisSeries (card m) b A₁ (rallisSeries (card m) b A₂ y) := by
  ext g
  let e := localLevelUnionEquiv (n := n) h_disj
  let term (q : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) : ℂ :=
    vacuumCoeff (card m) b (cosetRep q).val * y (g * (1, (cosetRep q).val))
  have h_summable : Summable term :=
    ⟨_, (tendstoUniformly_rallisSeries h_rank b (A₁ ∪ A₂) hy_bdd).tendsto_at g⟩
  have h_term (q₁ : Gf E n ⧸ localLevel n A₁) (q₂ : Gf E n ⧸ localLevel n A₂) :
      term (e (q₁, q₂)) = vacuumCoeff (card m) b (cosetRep q₁).val *
        (vacuumCoeff (card m) b (cosetRep q₂).val *
          y (g * (1, (cosetRep q₁).val) * (1, (cosetRep q₂).val))) := by
    have h_supp : (cosetRep q₁).val * (cosetRep q₂).val ∈ supportedOn n (A₁ ∪ A₂) :=
      mul_mem (supportedOn_mono Set.subset_union_left (cosetRep _).property)
        (supportedOn_mono Set.subset_union_right (cosetRep _).property)
    simp only [term, e, localLevelUnionEquiv_apply, vacuumCoeff_mul_apply_cosetRep hb _ hy h_supp,
      vacuumCoeff_mul_of_disjoint h_disj _ b (cosetRep q₁).property (cosetRep q₂).property,
      mul_assoc, Prod.mk_mul_mk, mul_one]
  calc rallisSeries (card m) b (A₁ ∪ A₂) y g = ∑' p, term (e p) := (e.tsum_eq term).symm
    _ = ∑' q₁, ∑' q₂, term (e (q₁, q₂)) := (e.summable_iff.2 h_summable).tsum_prod
    _ = _ := by simp only [h_term, tsum_mul_left, rallisSeries]

/-! ### The sum of the coefficients as a product over the places -/

variable (n) in
/-- The sum `∑ mc(q)` of the coefficients of the vacuum `mc = vacuumCoeff M b` over the cosets `q`,
in the finite points, of the subgroup of the points integral at `A`, taken at the representatives
`cosetRep q`. It is the value of the series of the constant function `1` (`rallisSeries_const`),
and it is `0` if the terms are not summable. -/
def vacuumSum (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff M b (cosetRep q).val

/-- Translations fix a constant function, so its series is the constant times the sum of the
coefficients of the vacuum. -/
lemma rallisSeries_const (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (c : ℂ) :
    rallisSeries M b A (fun _ : G E s ↦ c) = fun _ : G E s ↦ vacuumSum n M b A * c :=
  funext fun _ ↦ tsum_mul_right

omit [WeilData E] in
/-- If `b ∘ det` is unramified on the set `A` of finite places (`IsUnramifiedOn b n A`), then it is
unramified on every subset `A'` of `A`. -/
lemma IsUnramifiedOn.mono (hb : IsUnramifiedOn b n A) {A' : Set (FinPlace E)} (h_sub : A' ⊆ A) :
    IsUnramifiedOn b n A' :=
  fun k hk ↦ hb k (inf_le_inf_left (stdLevel E n) (supportedOn_mono h_sub) hk)

/-- Let `b ∘ det` be unramified on `A`. The coefficient of the vacuum at the chosen representative
of the coset of a point `u` supported on `A` and its conjugate is the coefficient at `u`. -/
lemma vacuumCoeff_cosetRep_mk (hb : IsUnramifiedOn b n A) (M : ℕ) {u : Gf E n}
    (hu : u ∈ supportedOn n A) :
    vacuumCoeff M b (cosetRep (u : Gf E n ⧸ localLevel n A)).val = vacuumCoeff M b u := by
  simpa only [one_mul, mul_inv_cancel_left] using
    vacuumCoeff_mul_mul_of_mem hb M (one_mem _) (inv_mul_cosetRep_mem hu) u

/-- Let `b ∘ det` be unramified on `A`. The sum `vacuumSum` may be computed with any points `r γ`
that are supported on `A` and its conjugate and represent the cosets of the points integral at
`A`. -/
lemma vacuumSum_eq_tsum (hb : IsUnramifiedOn b n A) (M : ℕ) {ι : Type*} {r : ι → Gf E n}
    (h_supp : ∀ γ : ι, r γ ∈ supportedOn n A)
    (h_rep : ∀ g : Gf E n, ∃! γ : ι, (r γ)⁻¹ * g ∈ localLevel n A) :
    vacuumSum n M b A = ∑' γ : ι, vacuumCoeff M b (r γ) := by
  have h_bij : Function.Bijective fun γ : ι ↦ (r γ : Gf E n ⧸ localLevel n A) := by
    refine (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simpa only [QuotientGroup.eq] using h_rep g
  rw [vacuumSum, ← (Equiv.ofBijective _ h_bij).tsum_eq]
  exact tsum_congr fun γ ↦ vacuumCoeff_cosetRep_mk hb M (h_supp γ)

/-- Over the empty set of places there is one coset, and the sum `vacuumSum` is `1`. -/
lemma vacuumSum_empty (M : ℕ) (b : AutChar E) : vacuumSum n M b ∅ = 1 := by
  have hb : IsUnramifiedOn b n ∅ := by
    rintro k ⟨-, hk_supp⟩
    have hk_one : k = 1 := eq_of_supportedOn hk_supp (one_mem _) (by simp)
    simp [hk_one, Prod.mk_one_one]
  rw [vacuumSum_eq_tsum hb M (r := fun _ : Unit ↦ 1) (fun _ ↦ one_mem _) (by simp [mem_localLevel]),
    vacuumCoeff_eq_one_of_mem hb M (one_mem _), tsum_const, Nat.card_unique, one_smul]

/-- The sum `vacuumSum` is multiplicative over the places. Let `2 * card n < card m`, let `A₂` be
disjoint from `A₁` and its conjugate, and let `b ∘ det` be unramified on `A₁ ∪ A₂`. The sum at
`A₁ ∪ A₂` is the product of the sums at `A₁` and at `A₂`. -/
lemma vacuumSum_union {A₁ A₂ : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (h_disj : Disjoint A₁.conjClosure A₂) (hb : IsUnramifiedOn b n (A₁ ∪ A₂)) :
    vacuumSum n (card m) b (A₁ ∪ A₂) =
      vacuumSum n (card m) b A₁ * vacuumSum n (card m) b A₂ := by
  let one : G E (1 : n → ℤˣ) → ℂ := fun _ ↦ 1
  have h_series : rallisSeries (card m) b (A₁ ∪ A₂) one =
      rallisSeries (card m) b A₁ (rallisSeries (card m) b A₂ one) :=
    rallisSeries_union h_rank h_disj hb ⟨1, by simp [one]⟩ fun _ _ _ ↦ rfl
  simpa only [one, rallisSeries_const, mul_one] using congrFun h_series 1

omit [WeilData E] in
/-- For a CM field `E`, a finite index type `n`, a set `A` of finite places of `E`, and a finite
adelic unitary element `g : Gf E n`, for all large finite sets `R` of finite places (along
`Filter.atTop`) the coset of `g` modulo `localLevel n A` lies in the range of the map sending a
coset `q` modulo `localLevel n (A ∩ R)` to the coset of its representative `cosetRep q` modulo
`localLevel n A`. -/
private lemma eventually_mem_range_cosetRep_inter (g : Gf E n) :
    ∀ᶠ R : Finset (FinPlace E) in Filter.atTop,
      (g : Gf E n ⧸ localLevel n A) ∈
        Set.range fun q : Gf E n ⧸ localLevel n (A ∩ R) ↦
          ((cosetRep q).val : Gf E n ⧸ localLevel n A) := by
  have h_finite : {w : FinPlace E | g.atPlace w ∉ localIntGL n w}.Finite :=
    eventually_atPlace_mem_localIntGL
  filter_upwards [Filter.eventually_ge_atTop h_finite.toFinset] with R hR
  let r : supportedOn n (A ∩ R) := cosetRep (g : Gf E n ⧸ localLevel n (A ∩ R))
  have hr : r.val⁻¹ * g ∈ localLevel n (A ∩ R) := QuotientGroup.eq.1 (mk_cosetRep _)
  refine ⟨g, QuotientGroup.eq.2 fun w hw ↦ ?_⟩
  change (r.val⁻¹ * g).atPlace w ∈ localIntGL n w
  by_cases hw_mem : w ∈ A ∩ R
  · exact hr w hw_mem
  by_cases hw_star : star w ∈ A ∩ R
  · exact atPlace_star_mem_iff.1 (hr _ hw_star)
  · have hg : g.atPlace w ∈ localIntGL n w :=
      by_contra fun h_not ↦ hw_mem ⟨hw, hR (h_finite.mem_toFinset.2 h_not)⟩
    simpa [mem_supportedOn.1 r.property w hw_mem hw_star] using hg

/-- Let `2 * card n < card m`, and let `b ∘ det` be trivial on the integral finite points supported
on `A` and its conjugate (`IsUnramifiedOn`). Let `vacuumSum n (card m) b A` be the sum, over the
cosets `q` in the finite adelic unitary group `Gf E n` of the points integral at `A`, of the vacuum
coefficients `(b(det g) * finMultiplier g ^ card m)⁻¹` at the representatives `g = cosetRep q` (and
`0` if the sum is not summable). Then, as the finite set `R` of places grows, `vacuumSum` at `A ∩ R`
tends to `vacuumSum` at `A`. -/
lemma tendsto_vacuumSum_inter (h_rank : 2 * card n < card m) (hb : IsUnramifiedOn b n A) :
    Filter.Tendsto (fun R : Finset (FinPlace E) ↦ vacuumSum n (card m) b (A ∩ R)) Filter.atTop
      (nhds (vacuumSum n (card m) b A)) := by
  -- The cosets at `A ∩ R` embed in those at `A` and exhaust them, as a point is integral off a
  -- finite set; the series at `A` converges absolutely.
  let c (q : Gf E n ⧸ localLevel n A) : ℂ := vacuumCoeff (card m) b (cosetRep q).val
  let incl (R : Finset (FinPlace E)) (q : Gf E n ⧸ localLevel n (A ∩ R)) :
      Gf E n ⧸ localLevel n A := (cosetRep q).val
  have h_inj (R : Finset (FinPlace E)) : Function.Injective (incl R) :=
    cosetRep_injective_of_subset Set.inter_subset_left
  have h_sum (R : Finset (FinPlace E)) :
      ∑' q : Gf E n ⧸ localLevel n A, (Set.range (incl R)).indicator c q =
        vacuumSum n (card m) b (A ∩ R) := by
    rw [← tsum_subtype, tsum_range c (h_inj R)]
    exact tsum_congr fun q ↦
      vacuumCoeff_cosetRep_mk hb _ (supportedOn_mono Set.inter_subset_left (cosetRep q).property)
  have h_exhaust (g : Gf E n) :
      ∀ᶠ R : Finset (FinPlace E) in Filter.atTop, ↑g ∈ Set.range (incl R) :=
    eventually_mem_range_cosetRep_inter g
  simp only [← h_sum]
  refine tendsto_tsum_of_dominated_convergence (summable_norm_vacuumCoeff h_rank b A)
    (fun q ↦ ?_) (.of_forall fun R q ↦ norm_indicator_le_norm_self c q)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact tendsto_const_nhds.congr' ((h_exhaust g).mono fun R hR ↦ (Set.indicator_of_mem hR c).symm)

open scoped Classical

omit [WeilData E] in
/-- The finite set of finite places in `R` and their complex conjugates. -/
private def finsetConjClosure (R : Finset (FinPlace E)) : Finset (FinPlace E) :=
  R.image star ∪ R

/-- The sum `vacuumSum n (card m) b (A ∩ ({w, star w} ∪ S))` equals
`(∏ u ∈ {w, star w}, loc u) * vacuumSum n (card m) b (A ∩ S)` for a finite set `S` of finite
places disjoint from `{w, star w}`. The equality holds when `2 * card n < card m`, `b ∘ det` is
unramified on `A`, `star w ∈ A ↔ w ∈ A`, `loc u = 1` for each `u ∈ {w, star w}` outside `A`, and
`vacuumSum n (card m) b {w, star w}` equals `∏ u ∈ {w, star w}, loc u` when `w ∈ A`. -/
private lemma vacuumSum_inter_union_pair (h_rank : 2 * card n < card m) {w : FinPlace E}
    (hwA : star w ∈ A ↔ w ∈ A) (hb : IsUnramifiedOn b n A) {loc : FinPlace E → ℂ}
    {S : Finset (FinPlace E)} (h_disj : Disjoint {w, star w} S)
    (h_off : ∀ u ∈ ({w, star w} : Finset (FinPlace E)), u ∉ A → loc u = 1)
    (h_pair : w ∈ A → vacuumSum n (card m) b {w, star w} =
      ∏ u ∈ ({w, star w} : Finset (FinPlace E)), loc u) :
    vacuumSum n (card m) b (A ∩ ↑({w, star w} ∪ S)) =
      (∏ u ∈ ({w, star w} : Finset (FinPlace E)), loc u) * vacuumSum n (card m) b (A ∩ S) := by
  rw [Finset.coe_union, Finset.coe_pair, Set.inter_union_distrib_left]
  by_cases hw_mem : w ∈ A
  · have h_sub : {w, star w} ⊆ A := Set.pair_subset hw_mem (hwA.2 hw_mem)
    have h_disj_conj : Disjoint ({w, star w} : Set (FinPlace E)).conjClosure (A ∩ S) := by
      rw [Set.conjClosure_pair_star, ← Finset.coe_pair]
      exact (Finset.disjoint_coe.2 h_disj).mono_right Set.inter_subset_right
    have hb_union : IsUnramifiedOn b n ({w, star w} ∪ A ∩ S) :=
      hb.mono (Set.union_subset h_sub Set.inter_subset_left)
    rw [Set.inter_eq_right.2 h_sub, vacuumSum_union h_rank h_disj_conj hb_union, h_pair hw_mem]
  · have hw_star : star w ∉ A := hwA.not.2 hw_mem
    have h_one : ∏ u ∈ ({w, star w} : Finset (FinPlace E)), loc u = 1 :=
      Finset.prod_eq_one (by simp [h_off, hw_mem, hw_star])
    simp [h_one, Set.inter_insert_of_notMem hw_mem, hw_star]

/-- For each finite set `R` of finite places, `vacuumSum n (card m) b (A ∩ finsetConjClosure R)`
equals `∏ u ∈ finsetConjClosure R, loc u`. The equality holds when `2 * card n < card m`, `A` is
stable under conjugation, `b ∘ det` is unramified on `A`, `loc` equals `1` outside `A`, and
`vacuumSum n (card m) b {w, star w}` equals `∏ u ∈ {w, star w}, loc u` for each `w ∈ A`. -/
private lemma vacuumSum_inter_finsetConjClosure (h_rank : 2 * card n < card m)
    (hA : ∀ w : FinPlace E, star w ∈ A ↔ w ∈ A) (hb : IsUnramifiedOn b n A)
    {loc : FinPlace E → ℂ} (h_off : ∀ w : FinPlace E, w ∉ A → loc w = 1)
    (h_pair : ∀ w : FinPlace E, w ∈ A → vacuumSum n (card m) b {w, star w} =
      ∏ u ∈ ({w, star w} : Finset (FinPlace E)), loc u)
    (R : Finset (FinPlace E)) :
    vacuumSum n (card m) b (A ∩ finsetConjClosure R) = ∏ u ∈ finsetConjClosure R, loc u := by
  -- Add the places of `R` one by one.
  induction R using Finset.induction with
  | empty => simp [finsetConjClosure, vacuumSum_empty, Set.inter_empty]
  | insert w R _ ih =>
    have h_insert : finsetConjClosure (insert w R) = {w, star w} ∪ finsetConjClosure R := by
      simp [finsetConjClosure]
    have h_star : star w ∈ finsetConjClosure R ↔ w ∈ finsetConjClosure R := by
      simp [finsetConjClosure, star_involutive.eq_iff, or_comm]
    by_cases hw : w ∈ finsetConjClosure R
    · have h_subset : {w, star w} ⊆ finsetConjClosure R := by
        simp [Finset.insert_subset_iff, hw, h_star]
      rwa [h_insert, Finset.union_eq_right.2 h_subset]
    have h_disj : Disjoint {w, star w} (finsetConjClosure R) := by simp [hw, h_star]
    rw [h_insert, Finset.prod_union h_disj, ← ih]
    exact vacuumSum_inter_union_pair h_rank (hA w) hb h_disj (fun u _ ↦ h_off u) (h_pair w)

/-- Let `vacuumSum n (card m) b A` be the sum, over the cosets `q` in `Gf E n` of the points
integral at `A`, of the vacuum coefficients `(b(det g) * finMultiplier g ^ card m)⁻¹` at
`g = cosetRep q`. It is a product over the pairs of conjugate places: let `2 * card n < card m`, let
`A` be stable under conjugation, and let `b ∘ det` be unramified on `A`; let the factors `loc w` be
`1` off `A` and have product `L`. If for each `w` in `A` the sum at `{w, w̄}` is `loc w * loc w̄` (a
single factor when `w = w̄`), then the sum at `A` is `L`. -/
lemma vacuumSum_eq_of_hasProd (h_rank : 2 * card n < card m)
    (hA : ∀ w : FinPlace E, star w ∈ A ↔ w ∈ A) (hb : IsUnramifiedOn b n A)
    {loc : FinPlace E → ℂ} {L : ℂ} (h_prod : HasProd loc L)
    (h_off : ∀ w : FinPlace E, w ∉ A → loc w = 1)
    (h_pair : ∀ w : FinPlace E, w ∈ A → vacuumSum n (card m) b {w, star w} =
      ∏ u ∈ ({w, star w} : Finset (FinPlace E)), loc u) :
    vacuumSum n (card m) b A = L := by
  -- Let `R` exhaust the places.
  have h_frequently : ∃ᶠ R : Finset (FinPlace E) in Filter.atTop,
      vacuumSum n (card m) b (A ∩ R) = ∏ u ∈ R, loc u :=
    Filter.frequently_atTop.2 fun R ↦
      ⟨finsetConjClosure R, Finset.subset_union_right,
        vacuumSum_inter_finsetConjClosure h_rank hA hb h_off h_pair R⟩
  exact tendsto_nhds_unique_of_frequently_eq (tendsto_vacuumSum_inter h_rank hb) h_prod
    h_frequently

end New.SiegelWeil
