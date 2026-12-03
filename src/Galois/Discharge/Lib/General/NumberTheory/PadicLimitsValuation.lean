module

public import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.Huber.Normed
public import Strip.Lib.ClassField.Places.ValuationSubrings
public import Galois.Discharge.Lib.General.NumberTheory.CoefficientRings
public import Galois.Discharge.Lib.PadicHodge.PeriodRings.AxTheorem
public import Galois.Discharge.Lib.Cohomology.Etale.Basic
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
import Galois.Discharge.Lib.PadicComparison.Descent.TestCategory
import Galois.Discharge.Lib.PadicHodge.Crystalline.Basic
public import Galois.Glue.Lib.General.NumberTheory.PadicLimitsValuation

/-! # `Strip.Lib.General.NumberTheory.PadicLimitsValuation`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.NumberTheory.PadicLimitsValuation`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.NumberTheory.PadicLimitsValuation` for the overview. -/

@[expose] public section

namespace New

section Valuation

open IsDiscreteValuationRing Real ENNReal NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- The truncated valuation of `x` vanishes exactly when its norm is at least one. -/
lemma ellVal_eq_zero_iff : ellVal x = 0 ↔ 1 ≤ ‖x‖ := by
  simpa using (ellVal_le_iff (x := x) (c := 0))

/-- The truncated valuation compares norms in reverse order after capping the norm of `y` at one.
When `‖y‖ ≥ 1` its valuation is zero, so the comparison asks whether `‖x‖ ≥ 1` as well. -/
lemma ellVal_le_ellVal_iff : ellVal x ≤ ellVal y ↔ min ‖y‖ 1 ≤ ‖x‖ := by
  obtain hy | hy := le_total ‖y‖ 1
  · simpa [min_eq_left hy] using (ellVal_le_add_iff (x := x) (c := 0) hy)
  simp [min_eq_right hy, ellVal_eq_zero_iff.2 hy, ellVal_eq_zero_iff]

/-- For `x`, `y` in `intQpBar ℓ`, the valuation ring of ℚ̄_ℓ, `x` divides `y` exactly if
v(x) ≤ v(y), where v = `ellVal` is the normalised valuation. -/
lemma Selmer.dvd_iff_ellVal_le {x y : intQpBar ℓ} : x ∣ y ↔ ellVal x.val ≤ ellVal y.val := by
  rw [ellVal_le_ellVal_iff, min_eq_left (show ‖y.val‖ ≤ 1 from y.prop)]
  exact (Valuation.integer.integers _).dvd_iff_le

/-- The valuation v = `ellVal` is antitone in the norm: if `‖y‖ ≤ ‖x‖`, then v(x) ≤ v(y). -/
lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y :=
  ellVal_le_ellVal_iff.2 ((min_le_left _ _).trans h_le)

/-- For nonzero factors, truncate the sum of their signed valuations at zero. -/
private lemma ellVal_mul_of_ne_zero (hx : x ≠ 0) (hy : y ≠ 0) :
    ellVal (x * y) = ENNReal.ofReal (-logb ℓ ‖x‖ + -logb ℓ ‖y‖) := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [ellVal, norm_mul, ite_eq_right (mul_ne_zero hx_norm hy_norm),
    logb_mul hx_norm hy_norm, neg_add]

/-- The normalised valuation v = `ellVal` on ℚ̄_ℓ (v(x) is the positive part of −log_ℓ ‖x‖, and v(0)
= ∞) is subadditive on products: v(xy) ≤ v(x) + v(y). -/
lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y := by
  -- if a factor is `0`, the right side is `∞`
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal]
  obtain rfl | hy := eq_or_ne y 0
  · simp [ellVal]
  rw [ellVal_mul_of_ne_zero hx hy]
  -- for nonzero arguments this is subadditivity of the positive part, applied to logarithms
  simpa [ellVal, hx, hy] using (ofReal_add_le (p := -logb ℓ ‖x‖) (q := -logb ℓ ‖y‖))

/-- The truncated valuation is additive on products when both factors have norm at most one. -/
lemma Selmer.ellVal_mul_eq_add_of_norm_le_one (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ellVal (x * y) = ellVal x + ellVal y := by
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal]
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have h_nonneg (z : PadicAlgCl ℓ) (hz : ‖z‖ ≤ 1) : 0 ≤ -logb ℓ ‖z‖ :=
    neg_nonneg.2 (logb_nonpos hℓ (norm_nonneg z) hz)
  rw [ellVal_mul_of_ne_zero hx_ne hy_ne]
  simpa [ellVal, hx_ne, hy_ne] using ofReal_add (h_nonneg x hx) (h_nonneg y hy)

/-- The normalised valuation `ellVal` of `x ^ k` is `k` times that of `x`. -/
@[simp]
lemma ellVal_pow (k : ℕ) : ellVal (x ^ k) = k * ellVal x := by
  obtain rfl | hk := eq_or_ne k 0
  · simp [ellVal]
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal, hk]
  · simp [← mul_neg, ellVal, logb_pow, hx_ne]

/-- The normalised valuation of a nonzero natural number `n` in ℚ̄_ℓ is its ℓ-adic valuation. -/
lemma ellVal_natCast {n : ℕ} (hn : n ≠ 0) : ellVal (ℓ := ℓ) n = padicValNat ℓ n := by
  have h_norm : ‖(n : PadicAlgCl ℓ)‖ = ‖(n : ℚ_[ℓ])‖ := mod_cast PadicAlgCl.norm_extends ℓ n
  simp [hn, h_norm, Padic.norm_eq_zpow_neg_valuation, ellVal, logb_pow, Fact.out, NeZero.ne,
    Nat.padicValNat_def]

/-- The normalised valuation `ellVal` of `ℓ` is `1`. -/
@[simp]
lemma ellVal_ell : ellVal (ℓ : PadicAlgCl ℓ) = 1 := by
  simp [norm_p_eq_inv, ellVal, NeZero.ne, Fact.out]

/-- For each nonzero order, `ℚ̄_ℓ` has a primitive root of unity of norm `1`. -/
lemma exists_isPrimitiveRoot_norm_eq_one (n : ℕ) [NeZero n] :
    ∃ ζ : PadicAlgCl ℓ, IsPrimitiveRoot ζ n ∧ ‖ζ‖ = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) n
  exact ⟨ζ, hζ, (hζ.isOfFinOrder (NeZero.ne n)).norm_eq_one⟩

namespace CoeffRing

/-! ### Coefficient rings: units, lengths, roots of unity and finite quotients -/

variable (O) in
/-- The chosen uniformiser of `O` is irreducible. -/
lemma irreducible_uniformizer : Irreducible O.uniformizer := (exists_irreducible O).choose_spec

/-- The normalised length of `n` is `-n log_ℓ ‖ϖ‖`, with `ϖ` the chosen uniformiser of `O`. -/
lemma normLength_natCast (n : ℕ) :
    O.normLength n = n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := rfl

/-- Let `O` be a coefficient ring, the ring of integers of a finite Galois extension of ℚ_ℓ inside
ℚ̄_ℓ, with chosen uniformiser ϖ. For x ∈ O, let `addVal O x` be the number of factors of ϖ in x, and
let the normalised length `normLength` send n to n·v(ϖ) (and ∞ to ∞). Then the normalised length of
`addVal O x` equals v(x), where v = `ellVal` equals −log_ℓ|·| on elements of ℚ̄_ℓ of norm ≤ 1,
normalised by v(ℓ) = 1. -/
@[simp]
lemma normLength_addVal (x : ↑O) : O.normLength (addVal O x) = ellVal x.val := by
  have hϖ : Irreducible O.uniformizer := O.irreducible_uniformizer
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal, normLength_top]
  -- `x = u * ϖ ^ n` with `‖u‖ = 1`, and both sides are `n` times the valuation of `ϖ`
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have hu_norm : ‖(u : ↑O).val‖ = 1 := (isUnit_iff_norm_eq_one _).1 u.isUnit
  have h_ellVal : ellVal (u * O.uniformizer ^ n : ↑O).val =
      n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := by
    simp [← mul_neg, hϖ.ne_zero, hu_norm, ellVal, logb_pow]
  rw [addVal_def' u hϖ n, h_ellVal, normLength_natCast]

/-- The normalised length of `k * g` is `k` times that of `g`, for `k` a natural number. -/
@[simp]
lemma normLength_natCast_mul (k : ℕ) (g : ℕ∞) : O.normLength (k * g) = k * O.normLength g := by
  simp [← nsmul_eq_mul]

/-- The normalised length is monotone. -/
@[gcongr]
lemma normLength_mono : Monotone O.normLength := fun a b hab ↦ by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.1 hab
  simp

/-- For `k ≠ 0`, all coefficient rings `O` (rings of integers of finite Galois extensions of ℚ_ℓ
inside ℚ̄_ℓ) that are sufficiently large with respect to inclusion contain a primitive `k`-th root
of unity. -/
lemma eventually_exists_isPrimitiveRoot (k : ℕ) [NeZero k] :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∃ ζ : ↑O, IsPrimitiveRoot ζ k := by
  obtain ⟨ζ, hζ, h_norm⟩ := exists_isPrimitiveRoot_norm_eq_one (ℓ := ℓ) k
  -- A root of unity has norm `1`, so it lies in all large enough `O`.
  filter_upwards [eventually_mem h_norm.le] with O hO
  exact ⟨⟨ζ, hO⟩, .coe_submonoidClass_iff.1 hζ⟩

end CoeffRing

end Valuation

end New
