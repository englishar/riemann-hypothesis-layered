module

import Mathlib.Data.Finset.Functor
import Mathlib.Order.Interval.Finset.Box
import TauCeti.NumberTheory.NumberField.Countable
public import Strip.Lib.ClassField.HeckeCharacter.TameModulus
public import Galois.Interface.Lib.SiegelWeil.UnramifiedSeries.RallisSeries
public import Strip.Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Strip.Lib.General.LinearAlgebra.MatrixPolynomials
public import TauCeti.NumberTheory.Padics.Cardinality
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.Cyclotomic
public import Mathlib.Algebra.CharP.Subring
public import Strip.Lib.SiegelWeil.RallisInner.Doubling
public import Strip.Lib.Weil.Lift
import Strip.Lib.ClassField.HeckeL.ContinuationAtOne
import Strip.Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Strip.Lib.General.Algebra.LevelModulus
import Strip.Lib.General.LinearAlgebra.HermiteForm
import Strip.Lib.General.LinearAlgebra.PartnerAlgebra
import Strip.Lib.SiegelWeil.RallisInner.DualDatum
import Strip.Lib.SiegelWeil.RallisInner.VacuumSummability
import Strip.Lib.Weil.Unramified.HeckeTransfer
public import Strip.Lib.SiegelWeil.RallisInner.SharpData
public import Galois.Interface.Lib.Weil.Unramified.HeckeTransfer
public import Galois.Interface.Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Galois.Interface.Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Galois.Interface.Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients

/-! # `Strip.Lib.SiegelWeil.RallisInner.SharpData`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.SiegelWeil.RallisInner.SharpData`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.SiegelWeil.RallisInner.SharpData` for the overview. -/

@[expose] public section

noncomputable section

namespace New.SiegelWeil

open MeasureTheory Fock Space Fintype Set

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {a b : AutChar E}
  {S₀ : Set (FinPlace E)} {J : Subgroup (Gf E n)} {c : ℂ} {T : Space E m t} {F : 𝒮 (S.hom T)}
  {γ' : NumberField.InfinitePlace E → ℤ} {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  {y : G E s → ℂ}

/-! ### Partial integrals and injectivity by the dual datum -/

/-- Let `card m > 2 * card n` and let `F` on `Hom(S, T)` be sharp for `J` off `S₀` with mass `c`
(see `IsSharp`). Let `y` be automorphic, rapidly decreasing and fixed by `J`, let `v` be a
Fock-space vector and let `a`, `b` be characters. If the theta lift of `y` by `v ⊗ F` for
`pairThetaKer S T a b` vanishes and `x ↦ ⟨v, Ω(x) v⟩` is integrable, then its convolution `realConv`
with `y` is zero. Here `Ω(x) = realPairWeil γ γ' (x, 1)`, with `γ'` the weight of `b`. -/
lemma realConv_eq_zero_of_lift_eq_zero (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ]
    (v : PairFock E s t) (hJ : HasLevel y J) (hy : y ∈ S.rapidFunctions)
    (h_rank : 2 * card n < card m)
    (h_lift : lift (pairThetaKer S T a b) (integrated (S.hom T) v F) y = 0)
    (γ : NumberField.InfinitePlace E → ℤ)
    (h_int : Integrable fun x : GInf E s ↦ fockInner v (realPairWeil γ γ' (x, 1) v)) :
    realConv (fun x : GInf E s ↦ fockInner v (realPairWeil γ γ' (x, 1) v)) y = 0 := by
  -- The convolution `y₁` is automorphic and bounded; `⟨y₁, y₁⟩` is an average of products of `y₁`
  -- with real translates of `y`, each zero by `integral_eq_zero_of_lift_eq_zero`.
  set κ : GInf E s → ℂ := fun x ↦ fockInner v (realPairWeil γ γ' (x, 1) v)
  obtain ⟨y_aut, y_rapid⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  have y_bdd : IsBoundedMeasurable y := .of_continuous y_rapid.bounded y_aut.continuous
  obtain ⟨K, hK⟩ := y_aut.exists_level
  obtain ⟨y₁_aut, y₁_bdd⟩ : S.IsAutomorphic (realConv κ y) ∧ IsBoundedMeasurable (realConv κ y) :=
    isAutomorphic_realConv K y_bdd y_aut.rat_mul hK h_int
  have h_translate (x : GInf E s) : S.petersson (fun g ↦ y (g * (x, 1))) (realConv κ y) = 0 := by
    rw [petersson_realConv_right y_bdd h_int (y_bdd.comp (measurable_mul_const (x, 1)))]
    exact integral_eq_zero_of_lift_eq_zero hF v hJ ⟨y_aut, y_rapid⟩ h_rank h_lift γ
      ⟨y_aut.comp_mul_right _, y_rapid.comp_mul_right⟩
  refine y₁_aut.eq_zero_of_petersson_self (y₁_bdd.memLp_top.mono_exponent le_top) ?_
  rw [petersson_realConv_right y_bdd h_int y₁_bdd]
  simp [← conj_petersson (F' := realConv κ y), h_translate]

end New.SiegelWeil

namespace New

open HeckeChar Gf Matrix Fintype Valued Rows Space Modulus SiegelWeil WeilData Finset NumberField
variable {E n m : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E] {w : FinPlace E}
  {ν : AutChar E}

/-! ### The vacuum sum in rank one -/

open scoped Classical in
/-- The sign −1 if w precedes w̄ in a fixed well-ordering, else 1: so 1 if w = w̄, and one of
each sign on a split pair. The product over the places w above a place of norm q of the real
subfield F of the factors 1 − ε_w q_w^(−k) is 1 − q^(−2k) if this place is split or inert, an
inverse Euler factor of ζ_F(2k). -/
noncomputable def placeSign (w : FinPlace E) : ℂ := if WellOrderingRel w (star w) then -1 else 1

omit [WeilData E] in
lemma norm_placeSign_le (w : FinPlace E) : ‖placeSign w‖ ≤ 1 := by
  simp [placeSign, apply_ite]

omit [WeilData E] in
/-- At a place `w` that differs from its conjugate `w̄`, the signs `placeSign` of `w` and `w̄`
are opposite, so `(1 - ε_w̄ x) (1 - ε_w x) = 1 - x ^ 2`. -/
lemma placeSign_factor_mul (hw : w.IsSplit) (x : ℂ) :
    (1 - placeSign (star w) * x) * (1 - placeSign w * x) = 1 - x ^ 2 := by
  -- Exactly one of `w`, `star w` precedes the other, so the two coefficients are `1` and `-1`.
  have h_one : WellOrderingRel (star w) w ↔ ¬WellOrderingRel w (star w) :=
    ⟨asymm, fun h ↦ ((trichotomous_of _ w (star w)).resolve_left h).resolve_left (Ne.symm hw)⟩
  grind [placeSign, star_star]

/-- The value of the multiplier `glMultiplier` of the Weil representation at `singleGL w (ϖ_w ^ z)`,
the adelic point that is the power `z` of the uniformiser at `w` and `1` elsewhere: it is
`(υ(ϖ_w) √q_w) ^ (-z)` for `z ≤ 0` and `1` for `z ≥ 0`. -/
lemma glMultiplier_singleGL_uniformizer_zpow (z : ℤ) :
    glMultiplier (singleGL w (diagGL fun _ : Unit ↦ uniformizer w ^ z)) =
      (υ.atUniformizer w * √w.q) ^ (-z).toNat := by
  -- Apply `glMultiplier_eq_pow_of_local` with the denominator `y`: both `y` and
  -- `uniformizer w ^ z * y` are integral, and one of them is `1`.
  let g : GL Unit (LocField w) := diagGL fun _ ↦ uniformizer w ^ z
  let y : GL Unit (LocField w) := diagGL fun _ ↦ uniformizer w ^ (-z).toNat
  have h_pow (i : ℕ) : (uniformizer w).val ^ i ∈ LocInt w :=
    (LocInt w).pow_mem ((v_uniformizer w).trans_le (by decide)) i
  have h_sat : IsSaturating (LocInt w).matrix ((singleGL w g).map (evalAt w)) y := by
    -- The witnesses are `l = y⁻¹ - g` and `m = 1` in `y⁻¹ = l + m g`.
    refine ⟨?_, ?_, _, ?_, 1, ?_, eq_add_of_sub_eq rfl⟩
    all_goals cases z <;> simp [g, y, mem_subring_matrix_iff, sub_mem, h_pow]
  have h_ord : (-(v y.val.det).log).toNat = (-z).toNat := by cases z <;> simp [y]
  rw [glMultiplier_eq_pow_of_local (by simp +contextual [g]) h_sat, h_ord]

omit [WeilData E] in
/-- In rank one a point at `w` lies in the integral level `localIntGL Unit w` exactly when its
determinant has order zero. -/
lemma mem_localIntGL_unit_iff (g : GL Unit (LocField w)) :
    g ∈ localIntGL Unit w ↔ (v g.val.det).log = 0 := by
  have h_ne : v g.val.det ≠ 0 := by simp [-det_unique, GeneralLinearGroup.det_ne_zero]
  rw [← WithZero.exp_eq_one, WithZero.exp_log h_ne]
  refine mem_intGL_iff_det.trans ⟨And.right, fun hv ↦ ⟨?_, hv⟩⟩
  intro i j
  cases i
  cases j
  simpa only [Matrix.det_unique] using hv.le

variable {l : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- The vacuum coefficient in rank one at a split place `w`. Here `vacuumCoeff M b g = (b(det g) *
finMultiplier g ^ M)⁻¹` is the factor by which `g` changes the matrix coefficient of a vacuum. Let
`ν` have weight `l` and tame part `ψ`, trivial at `w` and `w̄`. Let `γ = ofSplitPlace (ϖ_w ^ z)` be
the unitary point with component `ϖ_w ^ z` at `w`, its conjugate inverse at `w̄` and `1` elsewhere.
Write `υ` for the splitting character (`upsilonU1` on `U(1)`), and
`ν̃(ϖ_u) = ν.baseChange.atUniformizer u` for the value of the base change of `ν`. Then
`vacuumCoeff (2 k) (ν υ ^ k) γ` is `(ν̃(ϖ_u) / q_u ^ k) ^ |z|`, with `u = w̄` if `z ≥ 0` and `u = w`
otherwise, where `q_u` is the norm of `u`. -/
lemma vacuumCoeff_ofSplitPlace_uniformizer_zpow (hν : ν.HasWeight l ψ) (hw : w.IsSplit)
    (hψ : ψ w = 1) (hψ_star : ψ (star w) = 1) (k : ℕ) (z : ℤ) :
    vacuumCoeff (2 * k) (ν * upsilonU1 ^ k)
        (ofSplitPlace hw (diagGL fun _ : Unit ↦ uniformizer w ^ z)) =
      (ν.baseChange.atUniformizer (star w) / (star w).q ^ k) ^ z.toNat *
        (ν.baseChange.atUniformizer w / w.q ^ k) ^ (-z).toNat := by
  set g : GL Unit (LocField w) := diagGL fun _ ↦ uniformizer w ^ z with hg
  let χ : HeckeChar E := (ν * upsilonU1 ^ k).baseChange
  -- The multiplier is the product of the factors at `w` and `w̄`.
  have h_mult : finMultiplier (ofSplitPlace hw g) =
      (υ.atUniformizer w * √w.q) ^ (-z).toNat * starRingEnd ℂ
        ((υ.atUniformizer w * √w.q) ^ z.toNat) := by
    have h_split : finMultiplier (ofSplitPlace hw g) = glMultiplier
      (singleGL w g * star (singleGL w g⁻¹)) :=
      rfl
    rw [h_split, glMultiplier_mul_of_map_evalAt_eq_one
        (by grind [evalAt_star_singleGL, evalAt_singleGL_of_ne]),
      glMultiplier_star]
    simp [hg, ← map_inv, Pi.inv_def, ← _root_.zpow_neg, glMultiplier_singleGL_uniformizer_zpow]
  -- The determinant is `x / x̄` for the idele `x` of `det g` at `w`, where `χ` is unramified.
  have h_det : ((ν * upsilonU1 ^ k).val (detFin 1 (ofSplitPlace hw g)) : ℂ) = χ.atUniformizer w ^
    z := by
    have h_unram : CharUnramifiedAt χ.finPart w :=
      (hν.mul_upsilonU1_pow k).charUnramifiedAt hψ hψ_star
    rw [h_unram.detFin_of_supportedAt hw (ofSplitPlace_mem_supportedOn hw g)]
    simp [hg, χ]
  have h_unif : χ.atUniformizer w = ν.baseChange.atUniformizer w * υ.atUniformizer w ^ (2 * k) := by
    simp [χ, HeckeChar.atUniformizer, pow_mul]
  have h_conj : starRingEnd ℂ (υ.atUniformizer w) = (υ.atUniformizer w)⁻¹ := by
    simp [HeckeChar.atUniformizer, finPart, ← Circle.coe_inv_eq_conj]
  rw [vacuumCoeff, h_det, h_mult, h_unif, hν.atUniformizer_star hψ hψ_star, q_star,
    w.coe_q_eq_sq_sqrt]
  have h_ne : υ.atUniformizer w ≠ 0 := Units.ne_zero _
  -- For either sign of `z` the powers of `υ.atUniformizer w` cancel.
  obtain ⟨i, rfl | rfl⟩ := z.eq_nat_or_neg
  all_goals
    simp [h_conj, mul_pow]
    field

/-- Let `w` be a split place with conjugate `w̄`, let `ν` have weight `l` and tame part `ψ`, trivial
at `w` and `w̄`, and let `k > 1`. For `z : ℤ` let `γ_z` be the unitary point with component
`ϖ_w ^ z` at `w`, its conjugate inverse at `w̄` and `1` elsewhere, where `ϖ_w` is the uniformizer
at `w`. Then `∑_z vacuumCoeff (2 k) (ν υ ^ k) γ_z` is the product over `u ∈ {w, w̄}` of
`(1 - ε_u q_u ^ (-k)) / (1 - ν̃(ϖ_u)⁻¹ q_u ^ (-k))`. Here `υ` is the splitting character
(`upsilonU1` on `U(1)`), `ε_u = placeSign u`, `q_u` is the norm of `u`, and
`ν̃(ϖ_u) = ν.baseChange.atUniformizer u`. -/
private lemma hasSum_vacuumCoeff_ofSplitPlace_uniformizer_zpow {k : ℕ} (hν : ν.HasWeight l ψ)
    (hw : w.IsSplit) (hψ : ψ w = 1) (hψ_star : ψ (star w) = 1) (hk : 1 < k) :
    HasSum (fun z : ℤ ↦ vacuumCoeff (2 * k) (ν * upsilonU1 ^ k)
        (ofSplitPlace hw (diagGL fun _ : Unit ↦ uniformizer w ^ z)))
      ((1 - placeSign w / w.q ^ k) / (1 - (ν.baseChange.atUniformizer w)⁻¹ / w.q ^ k) *
        ((1 - placeSign (star w) / (star w).q ^ k) /
          (1 - (ν.baseChange.atUniformizer (star w))⁻¹ / (star w).q ^ k))) := by
  -- The ratios of the two geometric series.
  let ξ (u : FinPlace E) : ℂ := ν.baseChange.atUniformizer u / u.q ^ k
  have norm_lt (u : FinPlace E) : ‖ξ u‖ < 1 := by simp [ξ, field, one_lt_pow₀, hk.ne_zero]
  have geometric (u : FinPlace E) : HasSum (fun i : ℕ ↦ ξ u ^ i) (1 - ξ u)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (norm_lt u)
  have at_star := hν.atUniformizer_star hψ hψ_star
  have h_coeff (z : ℤ) : vacuumCoeff (2 * k) (ν * upsilonU1 ^ k)
      (ofSplitPlace hw (diagGL fun _ : Unit ↦ uniformizer w ^ z)) =
      ξ (star w) ^ z.toNat * ξ w ^ (-z).toNat :=
    vacuumCoeff_ofSplitPlace_uniformizer_zpow hν hw hψ hψ_star k z
  -- By `placeSign_factor_mul` the numerators multiply to `1 - x ^ 2` with `x = (w.q ^ k)⁻¹`,
  -- and `x ^ 2` is the product of the two ratios.
  have numerator : (1 - placeSign w / w.q ^ k) *
      (1 - placeSign (star w) / (star w).q ^ k) = 1 - ξ (star w) * ξ w := by
    have h_ne : ν.baseChange.atUniformizer w ≠ 0 := Units.ne_zero _
    rw [mul_comm, q_star, div_eq_mul_inv, div_eq_mul_inv, placeSign_factor_mul hw]
    simp [ξ, at_star, q_star, field]
  have denominator : (1 - (ν.baseChange.atUniformizer w)⁻¹ / w.q ^ k) *
      (1 - (ν.baseChange.atUniformizer (star w))⁻¹ / (star w).q ^ k) =
      (1 - ξ (star w)) * (1 - ξ w) := by simp [ξ, at_star, q_star]
  have sum_eq : (1 - ξ (star w) * ξ w) / ((1 - ξ (star w)) * (1 - ξ w)) =
      (1 - ξ (star w))⁻¹ + (1 - ξ w)⁻¹ * ξ w := by
    field_simp [fun u ↦ (isUnit_one_sub_of_norm_lt_one (norm_lt u)).ne_zero]
    ring
  rw [div_mul_div_comm, numerator, denominator, sum_eq, funext h_coeff]
  -- The terms with `z ≥ 0` and those with `z < 0` form one geometric series each.
  refine .of_nat_of_neg_add_one (by simpa using geometric (star w)) ?_
  have h_toNat (i : ℕ) : (-1 + -(i : ℤ)).toNat = 0 := by omega
  simpa [pow_succ, add_nonneg, h_toNat] using (geometric w).mul_right (ξ w)

open scoped Classical in
/-- Let `ν` have weight `l` and tame part `ψ`, trivial at the place `w` and at its conjugate `w̄`,
and let `k > 1`.
There is a family `r` of finite points of `U(1)` supported at `w` and `w̄` such that (a) `r`
represents the cosets of the points integral at `w`, and (b) the sum over `r` of the vacuum
coefficients `vacuumCoeff (2 k) (ν υ ^ k)` is the product over `u ∈ {w, w̄}` of
`(1 - ε_u q_u ^ (-k)) / (1 - ν̃(ϖ_u)⁻¹ q_u ^ (-k))`, where `ν̃` is the base change `ν.baseChange`.
Here `ε = placeSign` is the sign that is `1` when `u = ū` (inert or ramified), and `-1` for one
place and `1` for the other of a split pair `u ≠ ū` (fixed by a well-ordering); `υ` is the splitting
character, `upsilonU1` its restriction to `U(1)`, and `localLevel Unit {w}` consists of the points
integral at `w`. -/
lemma exists_hasSum_vacuumCoeff_at_place {k : ℕ} (hν : ν.HasWeight l ψ) (hψ : ψ w = 1)
    (hψ_star : ψ (star w) = 1) (hk : 1 < k) :
    ∃ (ι : Type) (r : ι → supportedOn Unit {w}),
      (∀ g : Gf E Unit, ∃! γ : ι, (r γ).val⁻¹ * g ∈ localLevel Unit {w}) ∧
      HasSum (fun γ : ι ↦ vacuumCoeff (2 * k) (ν * upsilonU1 ^ k) (r γ).val)
        (∏ u ∈ {w, star w},
          (1 - placeSign u / u.q ^ k) / (1 - (ν.baseChange.atUniformizer u)⁻¹ / u.q ^ k)) := by
  -- The coset of `g` is determined by the valuation of its component at `w`. If `star w = w`
  -- there is one coset; if not, the cosets are those of the powers of the uniformiser, and the sum
  -- over `ℤ` splits into two geometric series.
  by_cases hw : star w = w
  · refine ⟨Unit, 1, fun g ↦ ?_, ?_⟩
    · -- Unitarity makes the valuation equal to its negative.
      simpa [mem_localIntGL_unit_iff, localLevel, self_eq_neg] using
        congrArg (fun A ↦ (v A.det).log) (g.atPlace_star hw)
    · -- Both sides are `1`: the coefficient at `g = 1`, and the factor, as `placeSign w` and
      -- `ν.baseChange.atUniformizer w` are both `1`.
      simp [vacuumCoeff, finMultiplier_eq_one_of_mem, placeSign, irrefl, hw,
        HeckeChar.atUniformizer, hν.baseChange_finPart_locIdele_eq_one hw hψ,
        hk.ne_zero, w.one_lt_q.ne', Prod.mk_one_one, sub_eq_zero]
  -- Split case: `r z` has the component `uniformizer w ^ z` at `w`.
  let r (z : ℤ) : supportedOn Unit {w} :=
    ⟨_, ofSplitPlace_mem_supportedOn hw (diagGL fun _ ↦ uniformizer w ^ z)⟩
  refine ⟨ℤ, r, fun g ↦ by
    simp [r, mem_localIntGL_unit_iff, localLevel, add_eq_zero_iff_eq_neg, -det_unique,
      GeneralLinearGroup.det_ne_zero], ?_⟩
  -- The sum over `ℤ` splits into two geometric series.
  rw [prod_pair (Ne.symm hw)]
  exact hasSum_vacuumCoeff_ofSplitPlace_uniformizer_zpow hν hw hψ hψ_star hk

open scoped Classical in
/-- The sum of the vacuum coefficients at one place of the real subfield. Let `ν` have weight `l`
and tame part `ψ`, trivial at `w` and `w̄`, and let `k > 1`. In rank one the sum `vacuumSum` at
`{w, w̄}` of the coefficients `vacuumCoeff (2 k) (ν υ ^ k)` is the product over `u ∈ {w, w̄}` of
`(1 - ε_u q_u ^ (-k)) / (1 - ν̃(ϖ_u)⁻¹ q_u ^ (-k))`. Here `υ` is the splitting character
(`upsilonU1` on `U(1)`), `ε` is `placeSign`, `ν̃` is the base change `ν.baseChange`, `ϖ_u` is
the uniformiser at `u` and `q_u` the norm of `u`. -/
lemma vacuumSum_pair {k : ℕ} (hν : ν.HasWeight l ψ) (hψ : ψ w = 1) (hψ_star : ψ (star w) = 1)
    (hk : 1 < k) :
    vacuumSum Unit (2 * k) (ν * upsilonU1 ^ k) {w, star w} =
      ∏ u ∈ {w, star w},
        (1 - placeSign u / u.q ^ k) / (1 - (ν.baseChange.atUniformizer u)⁻¹ / u.q ^ k) := by
  obtain ⟨ι, r, h_rep, h_sum⟩ := exists_hasSum_vacuumCoeff_at_place hν hψ hψ_star hk
  have hψ_pair : ∀ u ∈ ({w, star w} : Set (FinPlace E)).conjClosure, ψ u = 1 := by
    simp [Set.conjClosure_pair_star, hψ, hψ_star]
  have h_unram : IsUnramifiedOn (ν * upsilonU1 ^ k) Unit {w, star w} :=
    (hν.mul_upsilonU1_pow k).isUnramifiedOn hψ_pair
  -- A point is integral at `w̄` if and only if it is integral at `w`.
  have h_level : localLevel Unit ({w, star w} : Set (FinPlace E)) = localLevel Unit {w} :=
    Subgroup.ext fun g ↦ by simp [mem_localLevel]
  rw [vacuumSum_eq_tsum h_unram (2 * k) (r := fun γ : ι ↦ (r γ).val)
    (fun γ ↦ supportedOn_mono (by simp) (r γ).property) (by rwa [h_level]), h_sum.tsum_eq]

omit [DecidableEq m] in
/-- The Euler product in rank one. Let `ν` have weight `l` and tame part `ψ`, trivial off the set
`S` of places, let `D = S ∪ S̄`, and let the second space have rank `card m = 2 k` with `k > 1`. The
sum `vacuumSum` of the coefficients `vacuumCoeff (2 k) (ν υ ^ k)` over the cosets at the places off
`D` is `L^D(k)` divided by the Euler product at `k` of the signs `placeSign` off `D`. Here `υ` is
the splitting character (`upsilonU1` on `U(1)`), and `L^D = ν⁻¹.L S` is the `L`-function of the base
change of `ν⁻¹` without the factors at `D`, equal to `ν.L S` (`New.AutChar.HasWeight.L_inv`). If `E`
is unramified over its real subfield `F` off `D`, the denominator is the value at `2 k` of the zeta
function of `F` without the places below `D`. -/
theorem vacuumSum_eq_L_div_eulerProd {k : ℕ} (hν : ν.HasWeight l ψ) {S : Set (FinPlace E)}
    (hψ : ∀ w : FinPlace E, w ∉ S → ψ w = 1) (h_rank : card m = 2 * k) (hk : 1 < k) :
    vacuumSum Unit (card m) (ν * upsilonU1 ^ k) S.conjClosureᶜ =
      ν⁻¹.L S k / eulerProd (S.conjClosureᶜ.indicator placeSign) k := by
  -- Both sides are products over the pairs `{w, w̄}` off `D`, and `vacuumSum_pair` compares the
  -- factors.
  let D : Set (FinPlace E) := S.conjClosure
  have hD_star (w : FinPlace E) : star w ∈ Dᶜ ↔ w ∈ Dᶜ := by simp [D, and_comm]
  have hψ_off (w : FinPlace E) (hw : w ∈ Dᶜ) : ψ w = 1 := hψ w fun h ↦ hw (.inl h)
  have hk_real : 1 < (k : ℝ) := by exact_mod_cast hk
  let a : FinPlace E → ℂ := heckeCoeff ν⁻¹.baseChange.finPart D
  let ε : FinPlace E → ℂ := Dᶜ.indicator placeSign
  have ha (w : FinPlace E) : ‖a w‖ ≤ 1 := hν.inv.isHeckeOfType.norm_heckeCoeff_le w
  have hε (w : FinPlace E) : ‖ε w‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ w).trans (norm_placeSign_le w)
  have hζ_ne : eulerProd ε k ≠ 0 := by
    simp [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one hε hk_real]
  let loc (w : FinPlace E) : ℂ :=
    (1 - a w * w.q ^ (-(k : ℝ) : ℂ))⁻¹ / (1 - ε w * w.q ^ (-(k : ℝ) : ℂ))⁻¹
  have h_prod : HasProd loc (ν⁻¹.L S k / eulerProd ε k) :=
    (hasProd_eulerProd ha hk_real).div₀ (hasProd_eulerProd hε hk_real) hζ_ne
  have h_loc_one (w : FinPlace E) (hw : w ∉ Dᶜ) : loc w = 1 := by
    simp [loc, a, ε, heckeCoeff, Set.indicator_of_notMem hw]
  have h_loc_eq (w : FinPlace E) (hw : w ∈ Dᶜ) : loc w =
      (1 - placeSign w / w.q ^ k) / (1 - (ν.baseChange.atUniformizer w)⁻¹ / w.q ^ k) := by
    simp [loc, a, ε, heckeCoeff, Set.indicator_of_mem hw, HeckeChar.atUniformizer, Complex.cpow_neg,
      div_eq_mul_inv, mul_comm]
  have h_unram : IsUnramifiedOn (ν * upsilonU1 ^ k) Unit Dᶜ :=
    (hν.mul_upsilonU1_pow k).isUnramifiedOn fun w hw ↦ hψ_off w (hw.elim id (hD_star w).1)
  refine vacuumSum_eq_of_hasProd (by simp [h_rank, hk]) hD_star h_unram h_prod h_loc_one
    fun w hw ↦ ?_
  have hw_star : star w ∈ Dᶜ := (hD_star w).2 hw
  rw [h_rank, vacuumSum_pair hν (hψ_off w hw) (hψ_off _ hw_star) hk]
  exact prod_congr rfl (by simp [h_loc_eq w hw, h_loc_eq _ hw_star])

end New

end
