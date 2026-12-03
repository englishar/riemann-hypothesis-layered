module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Analysis.Normed.Field.Approximation
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
public import Galois.Discharge.Lib.PadicHodge.PeriodRings.AxTheorem
public import Strip.Lib.ClassField.Places.ProfiniteGalois
import Strip.Lib.ClassField.Places.DecompositionCyclotomic
import Strip.Lib.ClassField.Places.LocalFields
import Strip.Lib.General.NumberTheory.FrobeniusOrbits
public import Galois.Discharge.Lib.ClassField.Places.ValuationSubrings
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import all Strip.Lib.ClassField.Places.DecompositionCompletion

/-! # `Strip.Lib.ClassField.Places.DecompositionCompletion`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.Places.DecompositionCompletion`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Places.DecompositionCompletion` for the overview. -/

@[expose] public section

namespace New

section DecompositionLocal

namespace IsPlaceOver

open NumberField Pointwise Rat Units DiscreteUnits Ideal WithZero Cohomology IsLocalRing RingHom
  Valuation

/-- Let the valuation subring `A` of `F` lie over a place `u` of `L`. If a `q`-Frobenius `g ∈ Γ`
at `A` sends the image of `a : 𝓞 L` in `F` to that of `b`, then `b - a ^ q ∈ u.asIdeal`. -/
lemma sub_pow_mem_asIdeal {L F Γ : Type*} [Field L] [NumberField L] [Field F] [Algebra L F]
    [Group Γ] [MulSemiringAction Γ F] {A : ValuationSubring F} {u : FinPlace L}
    (hu : IsPlaceOver A u) {q : ℕ} {g : Γ} (hg : IsFrob A q g) {a b : 𝓞 L}
    (hab : g • algebraMap L F (a : L) = algebraMap L F (b : L)) : b - a ^ q ∈ u.asIdeal := by
  apply (hu _).1
  change A.valuation (algebraMap L F ((b : L) - (a : L) ^ q)) < 1
  rw [_root_.map_sub, map_pow, ← hab]
  exact hg.valuation_sub_pow_lt_one (hu.isEquiv.le_one_iff_le_one.2 (u.valuation_le_one a))

open FiniteField in
/-- A Frobenius power fixing the extension field acts above with its exponent
divided by the residue degree. -/
lemma exists_isFrob_pow_above {K L Γ F : Type*} [Field K] [Field L] [Algebra K L]
    [NumberField K] [NumberField L] [Group Γ] [Field F] [Algebra L F]
    [MulSemiringAction Γ F] [SMulCommClass Γ L F] {A : ValuationSubring F} {u : FinPlace L}
    (hu : IsPlaceOver A u) {k : ℕ} {g : Γ} (hg : IsFrob A ((u.below K).q ^ k) g) :
    ∃ m, k = u.asIdeal.inertiaDeg (𝓞 K) * m ∧ IsFrob A (u.q ^ m) g := by
  classical
  let k₀ := 𝓞 K ⧸ (u.below K).asIdeal
  let k₁ := 𝓞 L ⧸ u.asIdeal
  let : Field k₀ := Ideal.Quotient.field _
  let : Field k₁ := Ideal.Quotient.field _
  have card : Nat.card k₀ = (u.below K).q := by
    rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  -- On the residue field of L the restricted element is the identity.
  have fixed (x : k₁) : x ^ Nat.card k₀ ^ k = x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := u.asIdeal) x
    rw [card, ← map_pow, eq_comm, Ideal.Quotient.eq]
    exact hu.sub_pow_mem_asIdeal hg (by rw [smul_algebraMap])
  -- Relative Frobenius has order [k₁ : k₀].
  obtain ⟨m, rfl⟩ : u.asIdeal.inertiaDeg (𝓞 K) ∣ k := by
    rw [inertiaDeg_eq_of_isMaximal (u.below K).asIdeal u.asIdeal,
      finrank_dvd_iff_forall_pow_card_eq k₀ k₁ k]
    exact fixed
  exact ⟨m, rfl, by rwa [pow_mul, Ideal.absNorm_pow_inertiaDeg] at hg⟩

variable (Γ : Type*)
  {K : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [EmbeddedNumberField K]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} {v : FinPlace K}

/-! ### The normalised order -/

/-- If A lies over v, an element x of Ωˣ (written additively) has order 0 at A, for the order
normalised on K, exactly when its valuation at A is 1. -/
lemma ordRat_eq_zero_iff (h : IsPlaceOver A v) {x : DiscreteUnits Ω} :
    ordRat K A x = 0 ↔ A x.toMul = 1 := by
  rw [← h.ordRat_fixedFieldOf_decompGroup Gal(Ω/K)]
  exact (h.isLocalGalois_decompGroup Gal(Ω/K)).ordRat_eq_zero

/-- If A lies over v, an element x of Ωˣ (written additively) has nonnegative order at A, for the
order normalised on K, exactly when x lies in the valuation ring A. -/
lemma ordRat_nonneg_iff (h : IsPlaceOver A v) (x : DiscreteUnits Ω) :
    0 ≤ ordRat K A x ↔ ↑x.toMul ∈ A := by
  obtain ⟨π, hπ, h_unif⟩ := h.exists_uniformizer Gal(Ω/K)
  -- Write the order of `x` as `r.num / r.den`; then `x ^ r.den` has the valuation of `π ^ r.num`.
  set r : ℚ := ordRat K A x
  have h_pow : A x.toMul ^ r.den = valuationVia K A π ^ r.num :=
    (h.valuation_pow_eq_zpow_iff_ordRat Gal(Ω/K) hπ r.den r.num).2 (den_mul_eq_num r)
  -- As the valuation of `π` lies in `(0, 1)`, this valuation is `≤ 1` iff `0 ≤ r.num`.
  have h_le : A x.toMul ^ r.den ≤ 1 ↔ 0 ≤ r.num := by
    rw [h_pow]
    exact zpow_le_one_iff_right_of_lt_one₀ (by simp [pos_iff]) h_unif.valuationVia_lt_one
  -- Finally `0 ≤ r ↔ 0 ≤ r.num`, and `A x ^ r.den ≤ 1 ↔ A x ≤ 1`, which says `x ∈ A`.
  rw [← Rat.num_nonneg, ← h_le, pow_le_one_iff r.den_nz]
  exact A.valuation_le_one_iff _

variable {Γ}

/-- Let A lie over v. For g ∈ Γ and x ∈ Ωˣ, the order (normalised on K) of gx (`unitsRep g x`) at
the place gA equals the order of x at A. -/
lemma ordRat_smul (h : IsPlaceOver A v) (g : Γ) (x : DiscreteUnits Ω) :
    ordRat K (g • A) (unitsRep g x) = ordRat K A x := by
  obtain ⟨π, hπ, -⟩ := h.exists_uniformizer Γ
  let r := ordRat K A x
  -- Write the order as `r.num / r.den`; then `x ^ r.den` has the valuation of `π ^ r.num`.
  have h_pow : A.valuation x.toMul ^ r.den = valuationVia K A π ^ r.num :=
    (h.valuation_pow_eq_zpow_iff_ordRat Γ hπ r.den r.num).2 (den_mul_eq_num r)
  -- The valuation at the translated place pulls back by the inverse action.
  have h_equiv : (g • A).valuation.IsEquiv
      (A.valuation.comap (MulSemiringAction.toRingHom Γ Ω g⁻¹)) := by
    rw [ValuationSubring.pointwise_smul_eq_comap]
    exact isEquiv_comap
  have h_conj : (g • A).valuation (unitsRep g x).toMul ^ r.den =
      valuationVia K (g • A) π ^ r.num := by
    simp only [valuationVia, ← map_pow, ← map_zpow₀]
    apply h_equiv.eq_iff.mpr
    change A.valuation (g⁻¹ • ((g • (x.toMul : Ω)) ^ r.den)) =
      A.valuation (g⁻¹ • algebraMap K Ω ((π : K) ^ r.num))
    rw [smul_algebraMap]
    simpa only [smul_pow', inv_smul_smul, map_pow, map_zpow₀, valuationVia] using h_pow
  have h_order : (r.den : ℚ) * ordRat K (g • A) (unitsRep g x) = r.num :=
    ((h.smul g).valuation_pow_eq_zpow_iff_ordRat Γ hπ r.den r.num).1 h_conj
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr r.den_nz) (h_order.trans (den_mul_eq_num r).symm)

/-- Let A lie over v. If x in Ωˣ is fixed by every element of the inertia group of A, then the
order of x at A, normalised on K, is an integer. -/
lemma exists_ordRat_eq_intCast (h : IsPlaceOver A v) {x : DiscreteUnits Ω}
    (hx : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) : ∃ n : ℤ, ordRat K A x = n := by
  rw [← h.ordRat_fixedFieldOf_decompGroup Γ]
  -- Inertia of `A` inside the decomposition group is inertia of `A` in `Γ`.
  exact (h.isLocalGalois_decompGroup Γ).exists_ordRat_eq_intCast fun g hg ↦ hx g hg

/-! ### Towers and generation of the decomposition group -/

/-- Let A lie over v. An open subgroup of `Γ` that contains the inertia group of `A` and a
Frobenius element `φ` at `v` (`IsFrob A v.q φ`: `φ` stabilises `A` and acts as x ↦ x ^ v.q modulo
its maximal ideal) contains the whole decomposition group. -/
lemma decompGroup_le (h : IsPlaceOver A v) {φ : Γ} (hφ : IsFrob A v.q φ) {U : Subgroup Γ}
    (hU : U.IsOpen) (hI : inertiaGroup Γ A ≤ U) (hφU : φ ∈ U) : decompGroup Γ A ≤ U := by
  -- The products `φ ^ n * i` with `i` in inertia lie in `U` and are dense in `decompGroup Γ A`, and
  -- the open subgroup `U` is closed.
  -- `φ` as an element of the decomposition group, where it is a Frobenius for the residue order.
  let φ' : decompGroup Γ A := ⟨φ, hφ.left⟩
  have hφ' : IsFrob A (residueCard (fixedFieldOf (decompGroup Γ A)) A) φ' := by
    rwa [h.residueCard_fixedFieldOf_decompGroup Γ]
  have h_dense := (h.isLocalGalois_decompGroup Γ).denseRange_frob_pow_mul_inertia hφ'
  have h_closed : IsClosed {g : decompGroup Γ A | (g : Γ) ∈ U} :=
    (U.isClosed_of_isOpen hU).preimage_val
  have h_mem (p : ℕ × inertiaGroup (decompGroup Γ A) A) :
      ((φ' ^ p.fst * p.snd : decompGroup Γ A) : Γ) ∈ U := by
    simpa using U.mul_mem (U.pow_mem hφU p.fst) (hI p.snd.property)
  intro g hg
  exact isClosed_property h_dense h_closed h_mem ⟨g, hg⟩

end IsPlaceOver

end DecompositionLocal

end New
