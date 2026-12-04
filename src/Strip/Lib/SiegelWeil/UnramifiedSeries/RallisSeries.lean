module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Finset.Functor
public import Strip.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients
public import Strip.Lib.Adelic.AutomorphicForms.Basic
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.SiegelWeil.RallisInner.VacuumSummability

/-! # `Galois.Interface.Lib.SiegelWeil.UnramifiedSeries.RallisSeries`: `Strip` part

The `Strip`-layer declarations of `Galois.Interface.Lib.SiegelWeil.UnramifiedSeries.RallisSeries`, split out of it in the layered
refactor (stage 3). See `Galois.Interface.Lib.SiegelWeil.UnramifiedSeries.RallisSeries` for the overview. -/

@[expose] public section

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

/-! ### Convergence, level and forms -/

/-- For `2 * card n < card m` and `y` bounded, the series `rallisSeries` converges uniformly: its
partial sums over finite sets of cosets tend to it uniformly. -/
lemma tendstoUniformly_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) :
    TendstoUniformly
      (fun (Q : Finset (Gf E n ⧸ localLevel n A)) (g : G E s) ↦
        ∑ q ∈ Q, vacuumCoeff (card m) b (cosetRep q).val * y (g * (1, (cosetRep q).val)))
      (rallisSeries (card m) b A y) Filter.atTop := by
  obtain ⟨C, hC⟩ := hy
  exact tendstoUniformly_tsum ((summable_norm_vacuumCoeff h_rank b A).mul_right C)
    fun q g ↦ norm_mul_le_of_le le_rfl (hC _)

/-- For `2 * card n < card m` and `y` bounded by `C`, the series `rallisSeries` is bounded by `C`
times the sum of the moduli of the coefficients of the vacuum. -/
lemma norm_rallisSeries_le (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) {C : ℝ} (hC : ∀ g : G E s, ‖y g‖ ≤ C) (g : G E s) :
    ‖rallisSeries (card m) b A y g‖ ≤
      (∑' q : Gf E n ⧸ localLevel n A, ‖vacuumCoeff (card m) b (cosetRep q).val‖) * C :=
  tsum_of_norm_bounded ((summable_norm_vacuumCoeff h_rank b A).hasSum.mul_right C)
    fun _ ↦ norm_mul_le_of_le le_rfl (hC _)

/-- For `2 * card n < card m` and `y` continuous and bounded, the series `rallisSeries` is
continuous. -/
lemma continuous_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy_cont : Continuous y) (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) :
    Continuous (rallisSeries (card m) b A y) :=
  (tendstoUniformly_rallisSeries h_rank b A hy_bdd).continuous
    (.of_forall fun _ ↦ by fun_prop)

/-- The series `rallisSeries M b A y` is `∑_q vacuumCoeff M b (cosetRep q) · R(cosetRep q) y`, a sum
of right translates of a function `y` on the adelic points `G E s`. The sum runs over the cosets
`q`, in the finite points, of the subgroup of points integral at `A`, with representatives supported
on `A` and its conjugate. The series commutes with left translations with no convergence hypothesis:
applied to `g' ↦ y (x * g')` and evaluated at `g`, it equals `rallisSeries M b A y` at `x * g`. -/
lemma rallisSeries_comp_mul_left (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ)
    (x g : G E s) :
    rallisSeries M b A (fun g' : G E s ↦ y (x * g')) g = rallisSeries M b A y (x * g) := by
  simp only [rallisSeries, mul_assoc]

/-- Let `b ∘ det` be trivial on the integral points supported on `A` and its conjugate, and let `y`
be fixed by these points. A finite point `k` integral at `A` that fixes `y` also fixes
`rallisSeries M b A y`, the series of translates of `y` weighted by the coefficients of the
vacuum. -/
lemma rallisSeries_mul_of_mem_localLevel (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {k : Gf E n} (hk : k ∈ localLevel n A)
    (hk_fix : ∀ g : G E s, y (g * (1, k)) = y g) (g : G E s) :
    rallisSeries M b A y (g * (1, k)) = rallisSeries M b A y g := by
  -- Write `k = a * d` with `a` supported on `A` and its conjugate and `d` trivial at `A`. Both fix
  -- `y`; `d` commutes with the representatives, and `a` permutes the cosets.
  obtain ⟨a, ha : a ∈ supportedOn n A, d, hd : d ∈ trivialOn n A, rfl : k = a * d, -⟩ :=
    k.exists_supportedOn_mul_trivialOn A
  have d_int : d ∈ localLevel n A := fun w hw ↦ by simp [mem_trivialOn.1 hd w hw]
  have a_int : a ∈ localLevel n A := (mul_mem_cancel_right d_int).1 hk
  have a_level : a ∈ stdLevel E n ⊓ supportedOn n A :=
    Subgroup.mem_inf.2 ⟨(mem_stdLevel_iff_of_supportedOn ha).2 a_int, ha⟩
  have d_fix (g : G E s) : y (g * (1, d)) = y g := by
    rw [show g * (1, d) = g * (1, a⁻¹) * (1, a * d) by simp [mul_assoc], hk_fix,
      hy a⁻¹ (inv_mem a_level)]
  let term (g : G E s) (q : Gf E n ⧸ localLevel n A) : ℂ :=
    vacuumCoeff M b (cosetRep q).val * y (g * (1, (cosetRep q).val))
  have h_term (q : Gf E n ⧸ localLevel n A) : term (g * (1, a * d)) q = term g (a • q) := by
    set r : Gf E n := (cosetRep q).val with h_rep
    have hr : r ∈ supportedOn n A := (cosetRep q).property
    have h_coset : a • q = (a * r : Gf E n) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, mk_cosetRep]
    have h_coeff : vacuumCoeff M b (a * r) = vacuumCoeff M b r := by
      simpa using vacuumCoeff_mul_mul_of_mem hb M a_level (one_mem _) r
    have h_comm : g * (1, a * d) * (1, r) = g * (1, a * r) * (1, d) := by
      simp [mul_assoc, (commute_supportedOn_trivialOn hr hd).eq]
    simp only [term, h_coset, vacuumCoeff_mul_apply_cosetRep hb M hy (mul_mem ha hr), ← h_rep,
      h_coeff, h_comm, d_fix]
  rw [rallisSeries, rallisSeries]
  calc ∑' q, term (g * (1, a * d)) q = ∑' q, term g (a • q) := tsum_congr h_term
    _ = ∑' q, term g q := (MulAction.toPerm a).tsum_eq (term g)

/-- The series `rallisSeries M b A y` (the sum over cosets `q` of the points integral at `A` of the
right translates `R(cosetRep q) y`, weighted by `vacuumCoeff M b (cosetRep q)`) keeps the level. Let
`b ∘ det` be trivial on the integral points supported on `A` and its conjugate (`IsUnramifiedOn`).
Let the subgroup `J` of the finite points contain those points and lie in `localLevel n A`, the
points integral with integral inverse at each place of `A`; then if `y` is right invariant under
`J`, so is `rallisSeries M b A y`. -/
lemma hasLevel_rallisSeries (hb : IsUnramifiedOn b n A) (M : ℕ) {J : Subgroup (Gf E n)}
    (h_ge : stdLevel E n ⊓ supportedOn n A ≤ J) (h_le : J ≤ localLevel n A) (hy : HasLevel y J) :
    HasLevel (rallisSeries M b A y) J := fun k hk ↦
  rallisSeries_mul_of_mem_localLevel hb M (fun j hj ↦ hy j (h_ge hj)) (h_le hk) (hy k hk)

/-- The series `rallisSeries` may be integrated term by term. Let `2 * card n < card m`, let `y` be
bounded and measurable, `f` integrable and `j` measurable. The integral of `f z` times the series
at `j z` is the sum over the cosets `q` of the coefficient of the vacuum at `u = cosetRep q` times
the integral of `f z * y (j z * u)`. -/
lemma hasSum_integral_mul_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : IsBoundedMeasurable y) {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {f : Z → ℂ} (hf : Integrable f μ) {j : Z → G E s} (hj : Measurable j) :
    HasSum (fun q : Gf E n ⧸ localLevel n A ↦ vacuumCoeff (card m) b (cosetRep q).val *
        ∫ z : Z, f z * y (j z * (1, (cosetRep q).val)) ∂μ)
      (∫ z : Z, f z * rallisSeries (card m) b A y (j z) ∂μ) := by
  obtain ⟨C, hC⟩ := hy.bounded
  let term (q : Gf E n ⧸ localLevel n A) (z : Z) : ℂ :=
    vacuumCoeff (card m) b (cosetRep q).val * (f z * y (j z * (1, (cosetRep q).val)))
  have h_int (q : Gf E n ⧸ localLevel n A) : Integrable (term q) μ :=
    (hy.integrable_mul_comp hf (fun z ↦ j z * (1, (cosetRep q).val)) (hj.mul_const _)).const_mul _
  have h_le (q : Gf E n ⧸ localLevel n A) : ∫ z, ‖term q z‖ ∂μ ≤
      ‖vacuumCoeff (card m) b (cosetRep q).val‖ * ∫ z, ‖f z‖ * C ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (h_int q).norm ((hf.norm.mul_const C).const_mul _) fun z ↦ ?_
    simp only [term, norm_mul]
    gcongr
    exact hC _
  have h_summable : Summable fun q ↦ ∫ z, ‖term q z‖ ∂μ :=
    ((summable_norm_vacuumCoeff h_rank b A).mul_right _).of_nonneg_of_le
      (fun q ↦ integral_nonneg fun z ↦ norm_nonneg _) h_le
  have h_series (z : Z) : ∑' q, term q z = f z * rallisSeries (card m) b A y (j z) := by
    simp [term, rallisSeries, ← tsum_mul_left, mul_left_comm]
  have : Countable (Gf E n ⧸ localLevel n A) := countable_quotient_localLevel A
  simpa only [h_series, term, integral_const_mul] using
    hasSum_integral_of_summable_integral_norm h_int h_summable

/-- For `2 * card n < card m` and `y` bounded and measurable, the series `rallisSeries` commutes
with `realConv κ`, the right convolution by an integrable function `κ` on the real points. -/
lemma realConv_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : IsBoundedMeasurable y) {κ : GInf E s → ℂ} (hκ : Integrable κ) :
    realConv κ (rallisSeries (card m) b A y) = rallisSeries (card m) b A (realConv κ y) := by
  ext g
  have h_comm (x : GInf E s) (u : Gf E n) : g * (1, u) * (x, 1) = g * (x, 1) * (1, u) := by
    simp [mul_assoc]
  have h_sum : ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff (card m) b (cosetRep q).val *
        ∫ x, κ x * y (g * (x, 1) * (1, (cosetRep q).val)) =
      ∫ x, κ x * rallisSeries (card m) b A y (g * (x, 1)) :=
    (hasSum_integral_mul_rallisSeries h_rank b A hy hκ (by fun_prop)).tsum_eq
  simpa only [rallisSeries, realConv, h_comm] using h_sum.symm

/-- The Petersson product with the series `rallisSeries` may be taken term by term. Let `S` be a
hermitian space of rank `card n` over `E` with signs `s` and adelic points `G E s`, and let
`⟨y', z⟩ = S.petersson y' z` be the integral of `conj (y' g) * z g` against `S.quotMeasure`, the
measure that computes integrals over the quotient by the rational points of `S`. Let
`2 * card n < card m`, let `y` be bounded and strongly measurable, let `y'` be integrable for this
measure, let `x` be an adelic point, and write `R(x) z` for the translate `g ↦ z (g * x)`.
Let `q` run over the cosets of `localLevel n A`, the finite points integral at `A`, with
representatives `u = cosetRep q`. Then the numbers `vacuumCoeff (card m) b u * ⟨y', R(x u) y⟩`,
where `vacuumCoeff M b u = (b(det u) * finMultiplier u ^ M)⁻¹`, have sum `⟨y', R(x) z⟩` for the
series `z = rallisSeries (card m) b A y = ∑ vacuumCoeff (card m) b u * R(u) y`. -/
lemma hasSum_petersson_rallisSeries {s : n → ℤˣ} {y : G E s → ℂ} {S : Space E n s}
    (h_rank : 2 * card n < card m) (b : AutChar E) (A : Set (FinPlace E))
    (hy : IsBoundedMeasurable y) {y' : G E s → ℂ} (hy' : Integrable y' S.quotMeasure) (x : G E s) :
    HasSum (fun q : Gf E n ⧸ localLevel n A ↦ vacuumCoeff (card m) b (cosetRep q).val *
        S.petersson y' fun g : G E s ↦ y (g * x * (1, (cosetRep q).val)))
      (S.petersson y' fun g : G E s ↦ rallisSeries (card m) b A y (g * x)) := by
  have h_conj : Integrable (fun g : G E s ↦ starRingEnd ℂ (y' g)) S.quotMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hy'
  unfold Space.petersson
  exact hasSum_integral_mul_rallisSeries h_rank b A hy h_conj (measurable_mul_const x)

section AutomorphicForms

variable {S : Space E n s} (h_rank : 2 * card n < card m) (hb : IsUnramifiedOn b n A)
include h_rank hb

/-- Let `2 * card n < card m` and let `b ∘ det` be trivial on the integral points supported on `A`
and its conjugate (`IsUnramifiedOn`). The series `rallisSeries` of a bounded automorphic function
fixed by these points is automorphic: continuous, invariant on the left by the rational points of
`S` and fixed by an open subgroup of the finite points. -/
lemma isAutomorphic_rallisSeries (hy : S.IsAutomorphic y)
    (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (h_level : HasLevel y (stdLevel E n ⊓ supportedOn n A)) :
    S.IsAutomorphic (rallisSeries (card m) b A y) where
  continuous := continuous_rallisSeries h_rank b A hy.continuous hy_bdd
  rat_mul δ hδ g := by simp only [← rallisSeries_comp_mul_left, hy.rat_mul δ hδ]
  exists_level := by
    -- The points of a level `K` of `y` that are integral at `A` form a level of the series.
    obtain ⟨K, hK⟩ := hy.exists_level
    refine ⟨K ⊓ ⟨localLevel n A, isOpen_coe_localLevel A⟩, fun k hk ↦ ?_⟩
    obtain ⟨k_mem, k_int⟩ : k ∈ K ∧ k ∈ localLevel n A := hk
    exact rallisSeries_mul_of_mem_localLevel hb (card m) h_level k_int (hK k k_mem)

/-- The series `rallisSeries (card m) b A y` is the sum, over the cosets `q` of the finite points
modulo those integral at `A`, of the right translates of `y` by a representative of `q`, each
weighted by the vacuum coefficient `vacuumCoeff (card m) b`; it keeps the forms of each type. Let
`2 * card n < card m` and let `b ∘ det` be unramified on `A`. Let `y` be a form of type `e` for the
hermitian space `S`, meaning it is automorphic, bounded and, if `e` is integrable, fixed by
convolution with `e` over the real points, and let it be right invariant under the integral points
supported on `A` and its conjugate. Then `rallisSeries (card m) b A y` is a form of type `e` for
`S`. -/
lemma isForm_rallisSeries {e : GInf E s → ℂ} (hy : S.IsForm e y)
    (h_level : HasLevel y (stdLevel E n ⊓ supportedOn n A)) :
    S.IsForm e (rallisSeries (card m) b A y) where
  toIsAutomorphic := isAutomorphic_rallisSeries h_rank hb hy.toIsAutomorphic hy.bounded h_level
  bounded := by
    obtain ⟨C, hC⟩ := hy.bounded
    exact ⟨_, norm_rallisSeries_le h_rank b A hC⟩
  realConv_eq he := by
    rw [realConv_rallisSeries h_rank b A hy.isBoundedMeasurable he, hy.realConv_eq he]

/-- The series `rallisSeries (card m) b A` keeps the forms of each type and level for a hermitian
space `S : Space E n s`. This series is `∑ mc(q) R(q) y`, summed over the cosets `q` of the finite
points integral at `A`, with coefficient `vacuumCoeff (card m) b` and right translation taken at
`cosetRep q`. Let `2 * card n < card m`, let `b ∘ det` be unramified on `A`, and let `J` consist of
points integral at `A` and contain the integral points supported on `A` and its conjugate; then the
series of a form `y` of type `e` for `S` (automorphic, bounded and, if `e` is integrable, fixed by
convolution with `e`) that is fixed by `J` is again a form of type `e` for `S` fixed by `J`. -/
theorem exists_form_eq_rallisSeries {J : Subgroup (Gf E n)}
    (h_ge : stdLevel E n ⊓ supportedOn n A ≤ J) (h_le : J ≤ localLevel n A) {e : GInf E s → ℂ}
    {y : S.Form e} (hy : HasLevel y J) :
    ∃ z : S.Form e, HasLevel z J ∧ ⇑z = rallisSeries (card m) b A y := by
  have h_form : S.IsForm e (rallisSeries (card m) b A y) :=
    isForm_rallisSeries h_rank hb y.property fun k hk ↦ hy k (h_ge hk)
  exact ⟨⟨_, h_form⟩, hasLevel_rallisSeries hb (card m) h_ge h_le hy, rfl⟩

end AutomorphicForms

end New.SiegelWeil
