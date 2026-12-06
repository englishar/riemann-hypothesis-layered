module

public import Strip.New.Spanning.Bessel.CutTailBound
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
import Strip.Lib.DiscreteSeries.Bessel.SchurBound
import Strip.Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Strip.Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability

/-!
# Hypothesis (H): entry polynomials times the Bessel average

Let `W = besselAverage l rep x v` be the average `W y = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds` of the discrete
series coefficient `c_λ` of a parameter `l` with gap `500 r ^ 3 + A` over the Bessel group `R = 𝖴H`.
An entry polynomial `q` (`New.EntryPoly`) is a finite combination `Σ c_i m_i` of monomials in the
entries of `g` and `g⁻¹`; its degree is the largest length of a monomial and `‖q‖₁ = Σ |c_i|`.

* `New.EntryPoly.norm_eval_le` (Lemma H0): `|q g| ≤ ‖q‖₁ ‖g‖ ^ deg q` on `G₁`.
* `New.enorm_eval_mul_besselAverage_le` (Lemma H1): if `q` is left invariant under the Bessel
  subgroup `S = besselS` and `deg q ≤ A`, then
  `|q y| ‖W y‖ ≤ ‖v‖ ‖q‖₁ (2 ‖x‖) ^ deg q ∫_R (2 / ‖x⁻¹ s y‖) ^ (9 r ^ 2) ds`.
* `New.isBesselFunction_eval_smul_besselAverage`, `New.integrable_eval_smul_besselAverage`
  (Theorem H (2), (3)): `q • c • W` is a Bessel function for `rep` and is integrable over `𝖴∖G₁`.
* `New.Filling.IsDiscreteSeriesBessel.hypothesisH`: the same for the full function of every Bessel
  system of discrete series type `l`, read through the field `exists_eq_besselAverage`.

The polynomials `p_k(g) = ⟨E(g) f_k, e′⟩` of the KZ route are entry polynomials, and they are left
`S`-invariant when `e′` is an `S`-fixed functional (the bilinear pairing, not a Hermitian inner
product; `E` is not unitary for the indefinite group).

## Relation to the literature

The argument is the decay estimate of `New.scaledBesselLength_pow_mul_enorm_besselAverage_le` with a
polynomial in place of the power of the length.
-/

@[expose] public section

namespace New

open Matrix MeasureTheory ENNReal Norms.L2Operator Fintype DiscreteSeries

variable {𝔰 : Shape}

/-! ### Entry polynomials -/

/-- A monomial in the entries of `g` and `g⁻¹`: a factor `(false, i, j)` is the entry `(i, j)` of
`g`, a factor `(true, i, j)` the entry `(i, j)` of `g⁻¹`. -/
structure EntryMonomial (𝔰 : Shape) where
  /-- The factors of the monomial. -/
  factors : List (Bool × 𝔰.BesselIndex × 𝔰.BesselIndex)

/-- A finite linear combination of entry monomials. -/
structure EntryPoly (𝔰 : Shape) where
  /-- The terms `(c, m)` of the combination `Σ c • m`. -/
  terms : List (ℂ × EntryMonomial 𝔰)

namespace EntryMonomial

/-- The entry of `g` (`false`) or of `g⁻¹` (`true`) named by a factor. -/
noncomputable def entry (g : 𝔰.G₁) : Bool × 𝔰.BesselIndex × 𝔰.BesselIndex → ℂ
  | (false, i, j) => g.val.val i j
  | (true, i, j) => g⁻¹.val.val i j

/-- The value of a monomial at `g`. -/
noncomputable def eval (m : EntryMonomial 𝔰) (g : 𝔰.G₁) : ℂ := (m.factors.map (entry g)).prod

/-- The degree of a monomial, the number of its factors. -/
def degree (m : EntryMonomial 𝔰) : ℕ := m.factors.length

end EntryMonomial

namespace EntryPoly

/-- The value of an entry polynomial at `g`. -/
noncomputable def eval (q : EntryPoly 𝔰) (g : 𝔰.G₁) : ℂ := (q.terms.map fun t ↦ t.1 * t.2.eval g).sum

/-- The degree of an entry polynomial: the largest degree of its monomials. -/
def degree (q : EntryPoly 𝔰) : ℕ := (q.terms.map fun t ↦ t.2.degree).foldr max 0

/-- The `ℓ¹` norm `Σ |c|` of the coefficients. -/
noncomputable def coeffNorm (q : EntryPoly 𝔰) : ℝ := (q.terms.map fun t ↦ ‖t.1‖).sum

/-- `q` is left invariant under the Bessel subgroup `besselS`. -/
def IsLeftInvariant (q : EntryPoly 𝔰) : Prop :=
  ∀ s ∈ besselS, ∀ y : 𝔰.G₁, q.eval (s * y) = q.eval y

lemma coeffNorm_nonneg (q : EntryPoly 𝔰) : 0 ≤ q.coeffNorm :=
  List.sum_nonneg fun _ hx ↦ by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _

end EntryPoly

/-- An entry of a square matrix is at most its operator norm. -/
lemma norm_apply_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (i j : n) : ‖M i j‖ ≤ ‖M‖ := by
  set x : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (Pi.single j 1)
  have hx : ‖x‖ = 1 := by
    change ‖EuclideanSpace.single j (1 : ℂ)‖ = 1
    simp
  have h_mul : M *ᵥ x.ofLp = M.col j := mulVec_single_one M j
  have h := (PiLp.norm_apply_le ((EuclideanSpace.equiv n ℂ).symm (M *ᵥ x.ofLp)) i).trans
    ((l2_opNorm_mulVec M x).trans_eq (by rw [hx, mul_one]))
  rw [h_mul] at h
  exact h

/-- The operator norm on `G₁` is submultiplicative. -/
lemma norm_mul_le_G₁ (x g : 𝔰.G₁) : ‖(x * g).val.val‖ ≤ ‖x.val.val‖ * ‖g.val.val‖ :=
  norm_mul_le x.val.val g.val.val

namespace EntryMonomial

lemma norm_entry_le (g : 𝔰.G₁) (f : Bool × 𝔰.BesselIndex × 𝔰.BesselIndex) :
    ‖entry g f‖ ≤ ‖g.val.val‖ := by
  obtain ⟨_ | _, i, j⟩ := f
  · exact norm_apply_le_l2_opNorm _ i j
  · exact (norm_apply_le_l2_opNorm (g⁻¹.val.val) i j).trans_eq (U.norm_inv g)

lemma continuous_entry (f : Bool × 𝔰.BesselIndex × 𝔰.BesselIndex) :
    Continuous fun g : 𝔰.G₁ ↦ entry g f := by
  have : ContinuousInv 𝔰.G₁ := inferInstance
  have h_val : Continuous fun g : 𝔰.G₁ ↦ (g.val.val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :=
    Units.continuous_val.comp continuous_subtypeVal
  obtain ⟨_ | _, i, j⟩ := f
  · exact h_val.matrix_elem i j
  · exact (h_val.comp continuous_inv).matrix_elem i j

lemma continuous_eval (m : EntryMonomial 𝔰) : Continuous m.eval := by
  obtain ⟨fs⟩ := m
  change Continuous fun g ↦ (fs.map (entry g)).prod
  induction fs with
  | nil => simpa using continuous_const
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_entry f).mul ih

/-- A monomial of degree `j` is at most `‖g‖ ^ j` on `G₁`. -/
lemma norm_eval_le (m : EntryMonomial 𝔰) (g : 𝔰.G₁) : ‖m.eval g‖ ≤ ‖g.val.val‖ ^ m.degree := by
  obtain ⟨fs⟩ := m
  change ‖(fs.map (entry g)).prod‖ ≤ ‖g.val.val‖ ^ fs.length
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (norm_entry_le g f) ih (norm_nonneg _) (norm_nonneg _)

end EntryMonomial

namespace EntryPoly

lemma continuous_eval (q : EntryPoly 𝔰) : Continuous q.eval := by
  obtain ⟨ts⟩ := q
  change Continuous fun g ↦ (ts.map fun t ↦ t.1 * t.2.eval g).sum
  induction ts with
  | nil => simpa using continuous_const
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul t.2.continuous_eval).add ih

/-- **Lemma H0.** An entry polynomial `q` satisfies `|q g| ≤ ‖q‖₁ ‖g‖ ^ deg q` on `G₁`, as the entries
of `g` and `g⁻¹` are at most `‖g‖ = ‖g⁻¹‖` and `‖g‖ ≥ 1`. -/
lemma norm_eval_le (q : EntryPoly 𝔰) (g : 𝔰.G₁) :
    ‖q.eval g‖ ≤ q.coeffNorm * ‖g.val.val‖ ^ q.degree := by
  have h1 : 1 ≤ ‖g.val.val‖ := U.one_le_norm g
  obtain ⟨ts⟩ := q
  change ‖(ts.map fun t ↦ t.1 * t.2.eval g).sum‖ ≤
    (ts.map fun t ↦ ‖t.1‖).sum * ‖g.val.val‖ ^ (ts.map fun t ↦ t.2.degree).foldr max 0
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    have h_nn : 0 ≤ (ts.map fun t ↦ ‖t.1‖).sum := List.sum_nonneg fun _ hx ↦ by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact norm_nonneg _
    set d := (ts.map fun t ↦ t.2.degree).foldr max 0
    calc _ ≤ ‖t.1‖ * ‖g.val.val‖ ^ t.2.degree + (ts.map fun t ↦ ‖t.1‖).sum * ‖g.val.val‖ ^ d :=
          (norm_add_le _ _).trans (add_le_add (by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (t.2.norm_eval_le g) (norm_nonneg _)) ih)
      _ ≤ ‖t.1‖ * ‖g.val.val‖ ^ max t.2.degree d +
          (ts.map fun t ↦ ‖t.1‖).sum * ‖g.val.val‖ ^ max t.2.degree d :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) h_nn)
      _ = _ := by ring

end EntryPoly

/-! ### Bessel functions times invariant multipliers -/

variable {I : Type} [Fintype I] [DecidableEq I] {ε : 𝔰.BesselIndex → ℤˣ}
  [p : UnitarySignFrame 𝔰 ε] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {l : HCParam ε} {A : ℕ}

/-- Let `F` be a Bessel function for `rep` and `a` a strongly measurable complex function, left
invariant under `besselS`, with `a • F` bounded. Then `a • F` is a Bessel function for `rep`. -/
lemma IsBesselFunction.smul_of_invariant_of_le {F : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : IsBesselFunction rep F) {a : 𝔰.G₁ → ℂ} (ha_meas : StronglyMeasurable a)
    (ha_inv : ∀ s ∈ besselS, ∀ y : 𝔰.G₁, a (s * y) = a y) {C : ℝ}
    (h_le : ∀ y : 𝔰.G₁, ‖a y • F y‖ ≤ C) :
    IsBesselFunction rep fun y ↦ a y • F y where
  stronglyMeasurable := ha_meas.smul hF.stronglyMeasurable
  bounded := ⟨C, h_le⟩
  map_unipotent_mul n hn y := by
    rw [ha_inv n (mem_partialUnitriangularGroup_of_mem_besselU hn), hF.map_unipotent_mul n hn,
      smul_comm]
  map_unitary_mul h y := by
    rw [ha_inv _ (𝔰.embedH_mem_besselS h), hF.map_unitary_mul]
    exact (map_smul _ _ _).symm

/-! ### The majorant `Φ_x` -/

/-- The majorant `Φ_x y = ∫_R (2 / ‖x⁻¹ s y‖) ^ (9 r ^ 2) ds` of the Bessel average. -/
noncomputable def besselMajorant (x y : 𝔰.G₁) : ℝ≥0∞ :=
  ∫⁻ s : 𝔰.besselGraph, ENNReal.ofReal ((2 / ‖(x⁻¹ * (s.val.fst * y)).val.val‖) ^ (9 * 𝔰.r ^ 2))
    ∂𝔰.besselGraphMeasure

private lemma measurable_two_div_norm_pow :
    Measurable fun g : 𝔰.G₁ ↦ ENNReal.ofReal ((2 / ‖g.val.val‖) ^ (9 * 𝔰.r ^ 2)) :=
  ((measurable_const.div (Units.continuous_val.comp continuous_subtypeVal).norm.measurable).pow_const
    _).ennreal_ofReal

lemma measurable_besselMajorant (x : 𝔰.G₁) : Measurable (besselMajorant x) := by
  have : ContinuousMul 𝔰.G₁ := inferInstance
  exact (measurable_two_div_norm_pow.comp
    (continuous_const.mul
      ((continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)).mul
        continuous_snd)).measurable).lintegral_prod_left'

/-- The majorant is bounded uniformly in `y`: `Φ_x y ≤ 16 ^ (9 r ^ 2) · besselBallVolume x`. -/
lemma besselMajorant_le (x y : 𝔰.G₁) :
    besselMajorant x y ≤ .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x :=
  (lintegral_congr fun s ↦ by rw [norm_frameEquiv]).trans_le
    (lintegral_decay_le_besselBallVolume x y)

include p in
/-- `∫_{G₁} (2 / ‖g‖) ^ (9 r ^ 2) dg` is finite. -/
lemma lintegral_two_div_norm_pow_lt_top :
    ∫⁻ g : 𝔰.G₁, ENNReal.ofReal ((2 / ‖g.val.val‖) ^ (9 * 𝔰.r ^ 2)) < ∞ := by
  have h_meas : Measurable fun g : USign ε ↦
      ENNReal.ofReal ((2 / ‖g.val.val‖) ^ (9 * 𝔰.r ^ 2)) :=
    ((measurable_const.div (Units.continuous_val.comp continuous_subtypeVal).norm.measurable).pow_const
      _).ennreal_ofReal
  have hr : 0 < 𝔰.r ^ 2 := pow_pos Fintype.card_pos 2
  have hc : 8 * Fintype.card 𝔰.BesselIndex ^ 2 < 9 * 𝔰.r ^ 2 := by
    dsimp only [Shape.r] at hr ⊢
    omega
  calc ∫⁻ g : 𝔰.G₁, ENNReal.ofReal ((2 / ‖g.val.val‖) ^ (9 * 𝔰.r ^ 2))
      = ∫⁻ g : USign ε, ENNReal.ofReal ((2 / ‖g.val.val‖) ^ (9 * 𝔰.r ^ 2)) := by
        refine (lintegral_congr fun g ↦ ?_).trans
          (measurePreserving_frameEquiv.lintegral_comp h_meas)
        rw [norm_frameEquiv]
    _ < ∞ := (integrable_two_div_norm_pow (ε := ε) hc).lintegral_lt_top

include p in
/-- Unfolding: `∫_{𝖴∖G₁} Φ_x = ∫_{G₁} (2 / ‖g‖) ^ (9 r ^ 2) < ∞`. -/
lemma lintegral_besselMajorant_lt_top (x : 𝔰.G₁) :
    ∫⁻ y : 𝔰.G₁, besselMajorant x y ∂besselQuotMeasure < ∞ := by
  calc ∫⁻ y : 𝔰.G₁, besselMajorant x y ∂besselQuotMeasure
      = ∫⁻ g : 𝔰.G₁, ENNReal.ofReal ((2 / ‖g.val.val‖) ^ (9 * 𝔰.r ^ 2)) :=
        (lintegral_unfold_besselGraphMeasure (x := x⁻¹) _ measurable_two_div_norm_pow).symm
    _ < ∞ := lintegral_two_div_norm_pow_lt_top (ε := ε)

include p in
/-- A strongly measurable function below a finite multiple of the majorant `Φ_x` is integrable over
`𝖴∖G₁`. -/
lemma integrable_of_enorm_le_besselMajorant {G : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hG : AEStronglyMeasurable G besselQuotMeasure) (x : 𝔰.G₁) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h_le : ∀ y, ‖G y‖ₑ ≤ K * besselMajorant x y) : Integrable G besselQuotMeasure := by
  refine ⟨hG, (lintegral_mono h_le).trans_lt ?_⟩
  rw [lintegral_const_mul _ (measurable_besselMajorant x)]
  exact mul_lt_top hK.lt_top (lintegral_besselMajorant_lt_top (ε := ε) x)

/-! ### Lemma H1 and Theorem H -/

/-- The norm of `c_λ(x⁻¹ s y) π(s)⁻¹ v` is `|c_λ(x⁻¹ s y)| ‖v‖`, as `π` is unitary. -/
lemma enorm_besselIntegrand_eq (x : 𝔰.G₁) (v : EuclideanSpace ℂ I) (y : 𝔰.G₁)
    (s : 𝔰.besselGraph) :
    ‖besselIntegrand l rep x v y s‖ₑ = ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ * ‖v‖ₑ := by
  rw [besselIntegrand, ← ofReal_norm, norm_smul, norm_smul, norm_wave, one_mul, Unitary.norm_map,
    ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- **Lemma H1.** Let `l` have gap `500 r ^ 3 + A` and let `q` be an entry polynomial of degree at
most `A`, left invariant under `besselS`. Then for all `x`, `v`, `y`,
`|q y| ‖W y‖ ≤ ‖v‖ ‖q‖₁ (2 ‖x‖) ^ deg q · Φ_x y` with `W = besselAverage l rep x v`. -/
theorem enorm_eval_mul_besselAverage_le (h_gap : l.HasLargeGap A) {q : EntryPoly 𝔰}
    (hq : q.IsLeftInvariant) (hdeg : q.degree ≤ A) (x : 𝔰.G₁) (v : EuclideanSpace ℂ I)
    (y : 𝔰.G₁) :
    ‖q.eval y‖ₑ * ‖besselAverage l rep x v y‖ₑ ≤
      ENNReal.ofReal (‖v‖ * q.coeffNorm * (2 * ‖x.val.val‖) ^ q.degree) *
        ∫⁻ s : 𝔰.besselGraph,
          ENNReal.ofReal ((2 / ‖(x⁻¹ * (s.val.fst * y)).val.val‖) ^ (9 * 𝔰.r ^ 2))
          ∂𝔰.besselGraphMeasure := by
  refine (mul_le_mul' le_rfl (eNorm_integral_le_lintegral_eNorm _)).trans ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top, ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_mono fun s ↦ ?_
  rw [enorm_besselIntegrand_eq]
  set g : 𝔰.G₁ := x⁻¹ * (s.val.fst * y)
  set d := q.degree
  set M := 9 * 𝔰.r ^ 2
  have hg_pos : 0 < ‖g.val.val‖ := one_pos.trans_le (U.one_le_norm g)
  have h_decay : ‖l.dsCoeffInFrame g‖ ≤ (2 / ‖g.val.val‖) ^ d * (2 / ‖g.val.val‖) ^ M := by
    rw [← pow_add, ← norm_frameEquiv g]
    exact norm_dsCoeffInFrame_le h_gap hdeg g
  have h_q : ‖q.eval y‖ ≤ q.coeffNorm * (‖x.val.val‖ * ‖g.val.val‖) ^ d := by
    have h_xg : s.val.fst * y = x * g := by simp [g]
    rw [← hq _ (besselGraph_fst_mem_besselS s) y, h_xg]
    exact (q.norm_eval_le _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le_G₁ x g) _) q.coeffNorm_nonneg)
  have h_K : 0 ≤ ‖v‖ * q.coeffNorm * (2 * ‖x.val.val‖) ^ d :=
    mul_nonneg (mul_nonneg (norm_nonneg _) q.coeffNorm_nonneg) (by positivity)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_mul (norm_nonneg _),
    ← ofReal_mul (norm_nonneg _), ← ofReal_mul h_K]
  refine ofReal_le_ofReal ?_
  have h_cancel : (‖x.val.val‖ * ‖g.val.val‖) ^ d * (2 / ‖g.val.val‖) ^ d =
      (2 * ‖x.val.val‖) ^ d := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc ‖q.eval y‖ * (‖l.dsCoeffInFrame g‖ * ‖v‖)
      ≤ (q.coeffNorm * (‖x.val.val‖ * ‖g.val.val‖) ^ d) *
          ((2 / ‖g.val.val‖) ^ d * (2 / ‖g.val.val‖) ^ M * ‖v‖) :=
        mul_le_mul h_q (mul_le_mul_of_nonneg_right h_decay (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg q.coeffNorm_nonneg (by positivity))
    _ = ‖v‖ * q.coeffNorm * (2 * ‖x.val.val‖) ^ d * (2 / ‖g.val.val‖) ^ M := by
        linear_combination (q.coeffNorm * (2 / ‖g.val.val‖) ^ M * ‖v‖) * h_cancel

/-- The constant of Theorem H (1): `|c| ‖v‖ ‖q‖₁ (2 ‖x‖) ^ deg q`. -/
noncomputable def hypHConst (q : EntryPoly 𝔰) (x : 𝔰.G₁) (v : EuclideanSpace ℂ I) (c : ℝ) :
    ℝ≥0∞ :=
  ‖c‖ₑ * ENNReal.ofReal (‖v‖ * q.coeffNorm * (2 * ‖x.val.val‖) ^ q.degree)

lemma hypHConst_ne_top (q : EntryPoly 𝔰) (x : 𝔰.G₁) (v : EuclideanSpace ℂ I) (c : ℝ) :
    hypHConst q x v c ≠ ∞ :=
  mul_ne_top eNorm_ne_top ofReal_ne_top

/-- Lemma H1 for `q • c • W`, in terms of the majorant `Φ_x`. -/
lemma enorm_eval_smul_besselAverage_le (h_gap : l.HasLargeGap A) {q : EntryPoly 𝔰}
    (hq : q.IsLeftInvariant) (hdeg : q.degree ≤ A) (x : 𝔰.G₁) (v : EuclideanSpace ℂ I) (c : ℝ)
    (y : 𝔰.G₁) :
    ‖q.eval y • c • besselAverage l rep x v y‖ₑ ≤ hypHConst q x v c * besselMajorant x y := by
  rw [eNorm_smul, eNorm_smul, mul_left_comm, hypHConst, mul_assoc]
  exact mul_le_mul' le_rfl (enorm_eval_mul_besselAverage_le h_gap hq hdeg x v y)

/-- **Theorem H (1).** `q • c • W` is bounded by `|c| ‖v‖ ‖q‖₁ (2 ‖x‖) ^ deg q · 16 ^ (9 r ^ 2) ·
besselBallVolume x`. -/
theorem norm_eval_smul_besselAverage_le (h_gap : l.HasLargeGap A) {q : EntryPoly 𝔰}
    (hq : q.IsLeftInvariant) (hdeg : q.degree ≤ A) (x : 𝔰.G₁) (v : EuclideanSpace ℂ I) (c : ℝ)
    (y : 𝔰.G₁) :
    ‖q.eval y • c • besselAverage l rep x v y‖ ≤
      (hypHConst q x v c * (.ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x)).toReal := by
  have h_fin : hypHConst q x v c * (.ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x) ≠
      ∞ :=
    mul_ne_top (hypHConst_ne_top q x v c) (mul_ne_top ofReal_ne_top (besselBallVolume_ne_top x))
  rw [← toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact toReal_mono h_fin ((enorm_eval_smul_besselAverage_le h_gap hq hdeg x v c y).trans
    (mul_le_mul' le_rfl (besselMajorant_le x y)))

/-- **Hypothesis (H) at the interface.** Let `B` be a Bessel system of discrete series type
`(l, kw)` with `l` of gap `500 r ^ 3 + A`, and `q` an entry polynomial of degree at most `A`, left
invariant under `besselS`. Then `q • W` is a Bessel function for `B.rep` and is integrable over
`𝖴∖G₁`, for the full function `W` of `B`. The constant, point and vector are those of the field
`exists_eq_besselAverage`, with no bound on them; continuity of `B.rep` is not used. -/
theorem _root_.New.Filling.IsDiscreteSeriesBessel.hypothesisH {b : ℝ} {f : ℕ}
    {B : BesselSystem 𝔰 b f} {kw : ℕ → ℕ} (hB : Filling.IsDiscreteSeriesBessel B l kw)
    (h_gap : l.HasLargeGap A) {q : EntryPoly 𝔰} (hq : q.IsLeftInvariant) (hdeg : q.degree ≤ A) :
    IsBesselFunction B.rep (fun y ↦ q.eval y • B.besselFn .full y) ∧
      Integrable (fun y ↦ q.eval y • B.besselFn .full y) besselQuotMeasure := by
  obtain ⟨c, x, v, hcv⟩ := hB.exists_eq_besselAverage
  obtain ⟨V, hWV, hV⟩ := B.hasSchurBound (b ^ 5) le_rfl
  have hF : IsBesselFunction B.rep (B.besselFn .full) := by
    rw [hWV]
    exact (hV []).1
  have h_eq (y : 𝔰.G₁) : q.eval y • B.besselFn .full y =
      q.eval y • c • besselAverage l B.rep x v y := by
    rw [(hcv y).2]
  have h_le (y : 𝔰.G₁) := enorm_eval_smul_besselAverage_le (rep := B.rep) h_gap hq hdeg x v c y
  have hH : IsBesselFunction B.rep (fun y ↦ q.eval y • B.besselFn .full y) :=
    hF.smul_of_invariant_of_le q.continuous_eval.stronglyMeasurable hq fun y ↦ by
      rw [h_eq]
      exact norm_eval_smul_besselAverage_le (ε := ε) h_gap hq hdeg x v c y
  refine ⟨hH, integrable_of_enorm_le_besselMajorant (ε := ε)
    hH.stronglyMeasurable.aestronglyMeasurable x (hypHConst_ne_top q x v c) fun y ↦ by
      simpa only [h_eq] using h_le y⟩

end New

end
