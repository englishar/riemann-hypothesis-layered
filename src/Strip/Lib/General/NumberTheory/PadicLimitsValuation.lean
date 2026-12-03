module

public import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Topology.Algebra.Ring.Compact -- shake: keep (needed public by an exposed definition)
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.Huber.Normed
public import Strip.Lib.ClassField.Places.ValuationSubrings
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
public import Mathlib.LinearAlgebra.Matrix.Module
public import Strip.Lib.ClassField.Local.PadicClosure
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Strip.Lib.General.Algebra.BezoutFlat
import Strip.Lib.ClassField.Places.DecompositionCompletion

/-!
# Roots of unity as limits and the ℓ-adic valuation

The first section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d). The second collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.
* `New.CoeffRing.eventually_exists_isPrimitiveRoot`: all large O hold a primitive k-th root of
  unity.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

@[expose] public section

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

section TeichmullerLimits

open NumberField Complex IsLocalRing PadicInt QuadField AddChar ComplexConjugate
variable {p : ℕ} [hp : Fact p.Prime]

/-- If `‖u - 1‖ < 1` in `ℂ_p` and `p ∣ q`, then `u ^ q ^ n` tends to `1` as `n → ∞`. -/
lemma tendsto_pow_pow_of_norm_sub_one_lt {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) {q : ℕ} (hq : p ∣ q) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ q ^ n) Filter.atTop (nhds 1) := by
  -- `k ↦ u ^ k` extends to a continuous character `κ` of `ℤ_p`, the one attached to `u - 1`,
  -- and `q ^ n → 0` in `ℤ_p`. The correspondence needs a bounded action of `ℤ_p` on `ℂ_p`.
  let alg : Algebra ℤ_[p] ℂ_[p] := .compHom _ Coe.ringHom
  let _ : SMul ℤ_[p] ℂ_[p] := alg.toSMul
  have : IsBoundedSMul ℤ_[p] ℂ_[p] :=
    ⟨fun a ↦ dist_smul_pair a.val, fun a b ↦ dist_pair_smul a.val b.val⟩
  let κ : {κ : AddChar ℤ_[p] ℂ_[p] // Continuous κ} :=
    (continuousAddCharEquiv_of_norm_mul p ℂ_[p]).symm ⟨u - 1, hu⟩
  have hκ (k : ℕ) : κ.val k = u ^ k := by simpa [κ] using κ.val.map_nsmul_eq_pow k 1
  -- by continuity, `κ (q ^ n) → κ 0 = 1`, as `q ^ n → 0`
  simpa [Function.comp_def, ← hκ] using (κ.prop.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_natCast_lt_one_iff.mpr hq))

section PowerLimit

variable {q : ℕ} (hq : p ∣ q)
include hq

/-- A nonzero fixed point of the `q`-th power map, with `p ∣ q`, has norm one. -/
private lemma norm_eq_one_of_pow_eq_self_of_dvd {y : ℂ_[p]}
    (hy_ne : y ≠ 0) (hy : y ^ q = y) : ‖y‖ = 1 := by
  have hq_one : q ≠ 1 := fun h ↦ hp.out.not_dvd_one (h ▸ hq)
  by_contra h_norm
  apply hq_one
  apply pow_right_injective₀ (norm_pos_iff.mpr hy_ne) h_norm
  simpa only [norm_pow, pow_one] using congrArg norm hy

/-- If `x` and `y` have the same residue in the valuation ring of `ℂ_p`, `p ∣ q`, and `y ^ q = y`,
then the powers `x ^ (q ^ n)` tend to `y`. -/
lemma tendsto_pow_pow_of_residue_eq {x y : valRingCp p}
    (hxy : residue (valRingCp p) x = residue (valRingCp p) y) (hy : y.val ^ q = y.val) :
    Filter.Tendsto (fun n : ℕ ↦ x.val ^ q ^ n) Filter.atTop (nhds y.val) := by
  have h_sub : ‖x.val - y.val‖ < 1 := residue_eq_iff_valuation_sub_lt_one.1 hxy
  obtain rfl | hy_ne := eq_or_ne y 0
  · -- A lift of zero has norm less than one, and the exponents tend to infinity.
    have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hy
    have h_small : ‖x.val‖ < 1 := by simpa using h_sub
    have hq_gt : 1 < q := hp.out.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne) hq)
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h_small).comp
      (tendsto_pow_atTop_atTop_of_one_lt hq_gt)
  have hy_val : y.val ≠ 0 := fun h ↦ hy_ne (Subtype.ext h)
  have hy_norm := norm_eq_one_of_pow_eq_self_of_dvd hq hy_val hy
  have hy_fixed (n : ℕ) : y.val ^ q ^ n = y.val := by
    simpa using Function.iterate_fixed (f := (· ^ q)) hy n
  have h_div : ‖x.val / y.val - 1‖ < 1 := by simpa [div_sub_one hy_val, hy_norm] using h_sub
  simpa [div_pow, hy_fixed, hy_val] using
    (tendsto_pow_pow_of_norm_sub_one_lt h_div hq).mul_const y.val

end PowerLimit

variable (d : ℕ) [PrimeSevenModEight d]

/-- The element `I * √d` lies in `quadInt d`. -/
lemma I_mul_sqrt_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩

/-- Let `p` be a prime, `d` a prime congruent to 7 modulo 8, and let `φ` map the integers of
`K = ℚ(√-d)` to a field of characteristic `p`. An element `z` with `z ^ q_p = z`, where
`q_p = primeNorm d p` is `p ^ 2` if the Legendre symbol `chiK d p = (p/d)` is `-1` and `p`
otherwise, is the image of an integer whose conjugate has the image `z ^ p`. -/
lemma QuadField.exists_map_eq_and_map_star_eq_pow {k : Type*} [Field k] [CharP k p]
    (φ : 𝓞 (QuadField d) →+* k) (z : k) (hz_pow : z ^ primeNorm d p = z) :
    ∃ a : 𝓞 (QuadField d), φ a = z ∧ φ (star a) = z ^ p := by
  -- The fixed points of Frobenius lie in the prime field, so they are images of integers.
  have prime_field (x : k) (hx : frobenius k p x = x) : ∃ n : ℤ, n = x :=
    (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 hx)
  rw [← frobenius_def]
  obtain h_not_inert | h_inert := em' (chiK d p = -1)
  · -- `q_p = p`: Frobenius fixes `z`, so a rational integer will do.
    obtain ⟨n, rfl⟩ := prime_field z (by simpa [h_not_inert, frobenius_def] using hz_pow)
    exact ⟨n, by simp⟩
  -- `q_p = p²`: Frobenius applied twice fixes `z`, and it acts as conjugation on `e = φ betaK`,
  -- where `betaK = (1 + √-d) / 2`. We write `z = m + n e` with `m`, `n` fixed by Frobenius and take
  -- `a = m + n betaK`.
  have hp_ne_two : p ≠ 2 := fun h_two ↦ by simp [h_two, chiK_two] at h_inert
  have hz : frobenius k p (frobenius k p z) = z := by
    simpa [h_inert, frobenius_def, sq, pow_mul] using hz_pow
  have he : frobenius k p (φ (betaK d)) = 1 - φ (betaK d) := by
    rw [frobenius_def, ← pow_one p, eq_comm, eq_map_betaK_pow_iff hp_ne_two, h_inert,
      show φ (sqrtNegDInt d) = 2 * φ (betaK d) - 1 by simp [map_ofNat]]
    ring
  -- `2 e - 1`, a square root of `-d`, has the `(p - 1)`-st power `-1`, so it is not `0`.
  have hδ_ne : 2 * φ (betaK d) - 1 ≠ 0 := fun h_zero ↦ by
    simpa [h_inert, h_zero, map_ofNat, Nat.sub_ne_zero_of_lt hp.out.one_lt]
      using chiK_eq_pow_of_sq_eq_neg hp_ne_two (map_sqrtNegDInt_sq φ)
  -- Frobenius negates both `z - z ^ p` and `2 e - 1`, so it fixes their quotient `n`.
  have hδ_frob : frobenius k p (2 * φ (betaK d) - 1) = -(2 * φ (betaK d) - 1) := by
    rw [map_sub, map_mul, map_one, he, map_ofNat]
    ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (z - frobenius k p z) / (2 * φ (betaK d) - 1) :=
    prime_field _ (by rw [map_div₀, map_sub, hz, hδ_frob, div_neg, ← neg_div, neg_sub])
  rw [eq_div_iff hδ_ne] at hn
  -- Frobenius sends `z - n e` to `z ^ p - n (1 - e)`, and `z - z ^ p = n (2 e - 1)`.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = z - n * φ (betaK d) := prime_field _ <| by
    rw [map_sub, map_mul, map_intCast, he]
    linear_combination hn
  -- Frobenius sends `z` to `z - n (2 e - 1)`, which is `m + n (1 - e)`, the image of `star a`.
  have h_frob_z : frobenius k p z = m + n * (1 - φ (betaK d)) := by linear_combination hn - hm
  exact ⟨m + n * betaK d, by simp [hm], by simp [h_frob_z, star_add, star_mul']⟩

variable [PadicPlace p]

omit [PrimeSevenModEight d] in
/-- The image of `I * √d` under `ιₚ` squares to `-d`. -/
lemma map_I_mul_sqrt_sq : ιₚ (I * √d) ^ 2 = -d := by
  simpa using congrArg (fun w : QuadField d ↦ ιₚ (w : ℂ)) (sqrtNegD_sq d)

/-- The closure in `ℂ_p²` of the set of images under `ιₚ` of the pairs `(α, α ᾱ)`, with `α` an
integer of `K = ℚ(√-d)`. -/
noncomputable def normPairClosure : Set (ℂ_[p] × ℂ_[p]) :=
  closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}

/-- If `ζ` is an element of `ℂ_p` with `ζ ^ q_p = ζ`, where `q_p = primeNorm d p`
(`p ^ 2` if `chiK d p = -1`, else `p`), then `(ζ, ζ ^ (p + 1))` lies in `normPairClosure d`: it is a
limit of images under `ιₚ` of pairs `(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`. -/
lemma mem_normPairClosure_of_pow_eq {ζ : ℂ_[p]} (hζ_pow : ζ ^ primeNorm d p = ζ) :
    (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  obtain rfl | hζ_ne := eq_or_ne ζ 0
  · exact subset_closure ⟨0, (quadInt d).zero_mem, by simp⟩
  set q := primeNorm d p
  have hq : p ∣ q := by simp [q, apply_ite]
  have hζ_norm := norm_eq_one_of_pow_eq_self_of_dvd hq hζ_ne hζ_pow
  -- Lift the residue of `ζ` to an integer `a` of `K` whose conjugate lifts that of `ζ ^ p`.
  let φ : 𝓞 (QuadField d) →+* valRingCp p :=
    ((ιₚ.domRestrict (QuadField d)).comp (algebraMap _ _)).codRestrict (valRingCp p)
      (norm_ringOfIntegers_le (ιₚ.domRestrict (QuadField d)))
  let z : valRingCp p := ⟨ζ, hζ_norm.le⟩
  obtain ⟨a, ha, ha_star⟩ := exists_map_eq_and_map_star_eq_pow d
    ((residue (valRingCp p)).comp φ) (residue _ z)
    ((map_pow (residue _) z _).symm.trans (congrArg _ (Subtype.ext hζ_pow)))
  have lim_a := tendsto_pow_pow_of_residue_eq hq ha hζ_pow
  have hz_p_pow : (z ^ p).val ^ q = (z ^ p).val := by
    change (ζ ^ p) ^ q = ζ ^ p
    rw [pow_right_comm, hζ_pow]
  have lim_star := tendsto_pow_pow_of_residue_eq hq ha_star hz_p_pow
  refine mem_closure_iff_seq_limit.2 ⟨_, fun n ↦ ⟨_, ⟨a ^ q ^ n, rfl⟩, rfl⟩, ?_⟩
  simpa [φ, RingHom.codRestrict, pow_succ'] using lim_a.prodMk_nhds (lim_a.mul lim_star)

end TeichmullerLimits

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

end New
