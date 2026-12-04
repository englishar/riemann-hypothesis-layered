module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PicardGroup
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.Simple.Basic
public import Strip.Lib.LocalGL.Green.TauFunctions
public import Strip.Lib.LocalGL.Shintani.CosetDescent
import Strip.Lib.General.NumberTheory.FrobeniusOrbits
import Strip.Lib.LocalGL.Green.CuspidalFunctions
public import Galois.Interface.Lib.LocalGL.Green.LabelCharacters
public import Galois.Proof.Lib.LocalGL.Shintani.CosetDescent

/-!
# Label characters Ξ_c: orthonormality, central idempotents and twisting by χ∘det

Let k be a finite field, and let T be an injective multiplicative character of an algebraically
closed extension K of k. A label of degree r (`New.IsLabel`) is a monic squarefree polynomial c of
degree r with c(0) ≠ 0. The character Ξ_c = `New.labelChar` T c is the product in `New.Hall`
(parabolic induction) of Green's functions τ_P = `New.greenTau` T P over the irreducible factors P
of c. The file shows that the Ξ_c are orthonormal irreducible characters of GL_r(k). It then studies
the elements e_c = `New.labelIdem` n c of ℂ[GL_n(k)] formed from Ξ_c (0 if c is not a label of
degree |n|), and computes the twist of Ξ_c by χ∘det.

## Main definitions and results

* `New.rankPart_labelChar`, `New.rankInner_labelChar`: Ξ_c lives in dimension r, and the Ξ_c are
  orthonormal.
* `New.IsLabel.isIrreducibleChar_labelChar`: Ξ_c is an irreducible character of GL_r(k).
  `New.lift_labelChar_self` says in the form `New.Lift` that Ξ_c is a genuine character, an
  ℕ-combination of characters. It does not record irreducibility.
* `New.labelIdem_orthogonal`: the e_c are orthogonal idempotents.
* `New.hyperplaneSum_mul_labelIdem`: let l be a nonzero vector. Then e_c kills the sum of χ(det h)⁻¹
  h over the invertible h = 1 + u lᵀ, when the element of kˣ naming χ (`New.charName`) is not a root
  of c.
* `New.tupleIdem`, `New.isCentralProj_tupleIdem`, `New.tupleIdem_orthogonal`: the tensor products
  ⊗_w e_{c_w} over a finite family of fields k_w are orthogonal central idempotents.
* `New.evalGL_labelChar_mul_det`: multiplying the character Ξ_c by `χ ∘ det` scales the roots of `c`
  by the unit x_χ of `k` that corresponds to `χ` under `T`.

Notions from other files:
* `New.charName`: For T injective, the group isomorphism χ ↦ x_χ from the multiplicative characters
  of k to k^×, inverse to a ↦ θ_a restricted to k, with θ_a taken for Q = |k|.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsIrreducibleChar`: `f` is the character of a simple finite-dimensional complex
  representation.
* `New.IsFaithfulMulChar`: K is algebraically closed and the character T of Kˣ is injective.
* `New.thetaChar`: The character θ_x = T^a of K, where a is a chosen natural number with
  T(x) = exp(2πi/(Q−1))^a.

## Relation to the literature

Known; see `Strip.Lib.LocalGL.Green.TauFunctions` for sources.
-/

@[expose] public section

namespace New

/-!
## Orthonormality and irreducibility of Green's characters

Most proofs go by induction on the irreducible factors of c. Orthonormality uses `New.Hall.skew`,
which is adjoint to multiplication by τ_P and is a derivation.
-/

section LabelCharacters

open Polynomial Hall

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  [IsFaithfulMulChar K T] [Fintype n] [DecidableEq n] {c P : k[X]}

/-- A polynomial over the finite field `k` splits over `k` if each of its roots in the
algebraically closed field `K` is fixed by `x ↦ x ^ q`, where `q` is the order of `k`. -/
lemma splits_of_forall_root_pow_card_eq [IsAlgClosed K]
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) : c.Splits := by
  refine .of_splits_map_of_injective (algebraMap k K).injective (IsAlgClosed.splits _) fun x hx ↦ ?_
  exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := k) x).mp
    (h_roots_fixed x (mem_aroots.mp hx).2)

section Label

variable (hc : IsLabel r c)

include hc

/-- A label `c` of degree `r` that splits over `k` is the product of the `X - charName T (χ i)`
for some `r` multiplicative characters `χ i` of `k`. -/
lemma IsLabel.exists_eq_prod_charName_of_splits (h_splits : c.Splits) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) := by
  -- Induct on the irreducible factors. Each factor `P` splits, so it is `X - a` with `a ≠ 0`,
  -- and every unit `a` is the name of a character.
  refine hc.induction_irreducible_mul K (fun _ ↦ ⟨1, by simp⟩)
    (fun P r' c _ hP_monic hP_irred hP_coeff _ ih h_mul_splits ↦ ?_) h_splits
  obtain ⟨hP_splits, hc_splits⟩ : (P.Splits ∨ c = 0) ∧ (c.Splits ∨ P = 0) :=
    splits_mul'.mp h_mul_splits
  obtain ⟨χ, rfl⟩ := ih (hc_splits.resolve_right hP_irred.ne_zero)
  have hP_deg : P.natDegree = 1 :=
    (hP_splits.resolve_right (monic_prod_X_sub_C _ _).ne_zero).natDegree_eq_one_of_irreducible
      hP_irred
  have hP_linear : P = X + C (P.coeff 0) := hP_monic.eq_X_add_C hP_deg
  rw [hP_deg, hP_linear]
  -- The name of the new character is `-P(0)`.
  refine ⟨Fin.append ![(charName T).symm (-Units.mk0 (P.coeff 0) hP_coeff)] χ, ?_⟩
  simp [Fin.prod_univ_add]

/-- `IsLabel.exists_eq_prod_charName_of_splits` with the splitting of `c` tested on its roots in
`K`: each is fixed by `x ↦ x ^ q`, where `q` is the order of `k`. -/
lemma IsLabel.exists_eq_prod_charName_of_root_pow_card_eq
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) :=
  hc.exists_eq_prod_charName_of_splits T (splits_of_forall_root_pow_card_eq h_roots_fixed)

/-- For a label `c` of degree `r`, the character `New.labelChar T c` lives in dimension `r`: its
part of rank `r` is the whole of it. -/
lemma rankPart_labelChar : (labelChar T c).rankPart r = labelChar T c := by
  refine hc.induction_irreducible_mul K (Hall.ext (by simp))
    fun P r c _ξ hP_monic hP_irred _hP_coeff _hP_root ih ↦ Hall.ext fun m g ↦ ?_
  rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic, rankPart, ite_eq_left_iff,
    mul_simClassOf]
  intro h_dim_ne
  -- In a term of the product at `g`, the dimensions of the subspace `U` and of the quotient add up
  -- to that of `g`; so one differs from `P.natDegree` or the other from `r`, and a factor vanishes.
  refine (finsum_eq_zero_of_forall_eq_zero fun U ↦ ?_).symm
  have h_dim_add :
      (simClassOf U.endOnQuot).dim + (simClassOf U.endOnSub).dim = (simClassOf g).dim := by
    simpa only [dim_simClassOf] using U.val.finrank_quotient_add_finrank
  by_cases h_sub : (simClassOf U.endOnSub).dim = P.natDegree
  · rw [← ih, rankPart, ite_eq_right (by omega), mul_zero]
  · rw [greenTau_eq_zero_of_dim_ne _ h_sub, zero_mul]

/-- Let T be faithful (`New.IsFaithfulMulChar`) and c a label of degree r with c(1) ≠ 0. Then
⟨Ξ_c, A * 1⟩ = ⟨Ξ_c, A⟩ on GL_r(k) for every class function A, where * is parabolic induction and 1
the constant function. -/
lemma rankInner_labelChar_mul_constOne (h_eval_one : c.eval 1 ≠ 0) (A : Hall k) :
    rankInner r (labelChar T c) (A * constOne) = rankInner r (labelChar T c) A := by
  refine hc.induction_irreducible_mul K (fun _ A ↦ by simp [rankInner])
    (fun P r c _ hP_monic hP_irred hP_coeff _ ih h_one A ↦ ?_) h_eval_one A
  obtain ⟨hP_one, hc_one⟩ : P.eval 1 ≠ 0 ∧ c.eval 1 ≠ 0 := by simpa using h_one
  -- Move the factor `greenTau T P` to the other side, where it acts as `skew`.
  rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic,
    rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne,
    rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne]
  -- `skew` is a derivation (`skew_mul`) that kills `constOne`, as `1` is not a root of `P`.
  have h_skew_mul_constOne : skew P.natDegree (greenTau T P) (A * constOne) =
      skew P.natDegree (greenTau T P) A * constOne := by
    rw [skew_mul isCuspidal_greenTau hP_irred.natDegree_pos.ne',
      (rankInner_greenTau hP_irred hP_coeff hP_monic).right hP_one, mul_zero, add_zero]
  rw [h_skew_mul_constOne, ih hc_one]

end Label

/-- Green's function with label `c` is a character of `GL n k` for every `n`. -/
lemma IsLabel.isChar_labelChar (hc : IsLabel r c) : IsChar ((labelChar T c).evalGL (n := n)) := by
  -- `labelChar T c` is an irreducible character in dimension `r` and vanishes in the others.
  obtain rfl | h_card_ne := eq_or_ne (Fintype.card n) r
  · exact (hc.isIrreducibleChar_labelChar (n := n) T).isChar
  · have h_zero : (labelChar T c).evalGL (n := n) = 0 := by
      rw [← rankPart_labelChar T hc]
      funext g
      simp [Hall.evalGL, h_card_ne]
    simpa [h_zero] using isChar_of_mem_virtualChars (zero_mem _)

/-- Green's function with label `c` lifts to itself over `ℕ` along the trivial extension `k/k`. This
is `IsLabel.isChar_labelChar` in terms of `Lift`: for each m, Ξ_c on GL_m(k) is an ℕ-combination of
characters. -/
lemma lift_labelChar_self (hc : IsLabel r c) : Lift ℕ (labelChar T c) (labelChar T c) := by
  intro m
  exact hasCommonLift_of_gal_trivial Subsingleton.eq_one
    (hc.isChar_labelChar (n := Fin m) T).mem_virtualChars fun g ↦ by simp

end LabelCharacters

/-!
## Twisting by χ∘det and distinct conjugates of powers of a generator

* `New.scaleRootsEquiv`, `New.IsLabel.scaleRoots`: scaling the roots of a label by a unit `a` of `k`
  is multiplicative and preserves labels.
* `New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`: for `9 ∣ |k| - 1`, a power `ξ ^ l ^ a`, with `l`
  prime, of a primitive `(|k| ^ 3 ^ (e + 1) - 1)`-th root of unity has `3 ^ (e + 1)` distinct
  conjugates over `k`.
* `New.evalGL_labelChar_mul_det`: twisting `Ξ_c` by `χ ∘ det` scales the roots of `c` by the name of
  `χ`.
-/

section LabelTwist

open Polynomial Hall Matrix Finset Finite Nat Function

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Fintype n]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] {c : k[X]} (a : kˣ)

/-- For nonzero a in k, the multiplicative bijection of k[X] to itself scaling the roots of a
polynomial by a, with inverse scaling by a⁻¹. -/
noncomputable def scaleRootsEquiv : k[X] ≃* k[X] where
  toFun P := P.scaleRoots a
  invFun P := P.scaleRoots a⁻¹
  left_inv P := by simp [← scaleRoots_mul]
  right_inv P := by simp [← scaleRoots_mul]
  map_mul' P Q := mul_scaleRoots_of_noZeroDivisors P Q a

omit [Finite k] in
/-- Scaling the roots of a label `c` of degree `r` (`New.IsLabel`: monic, squarefree, of degree `r`,
with nonzero constant term) by a unit `a` of `k` gives a label of degree `r`. -/
lemma IsLabel.scaleRoots (hc : IsLabel r c) : IsLabel r (c.scaleRoots a) := by
  obtain ⟨h_monic, h_sqfree, h_deg, h_coeff⟩ := hc
  refine ⟨(monic_scaleRoots_iff _).mpr h_monic, ?_, by simpa using h_deg, by simpa using h_coeff⟩
  -- `scaleRootsEquiv a` is a multiplicative isomorphism, so it preserves squarefreeness.
  refine (scaleRootsEquiv a).surjective.forall.mpr fun x hx ↦ (h_sqfree x ?_).map _
  rw [← map_dvd_iff (scaleRootsEquiv a), map_mul]
  exact hx

/-- Let `q = Nat.card k ≡ 1 mod 9` (`h_nine`), `r = 3 ^ (e + 1)`, `ξ` a primitive `(q ^ r - 1)`-th
root of unity in `K` and `l` a prime. Then `ξ ^ l ^ a` has `r` distinct conjugates: its `q ^ i`-th
powers, `0 ≤ i < r`, are distinct. -/
lemma injOn_Iio_pow_card_pow_of_isPrimitiveRoot {ξ : K} {e l : ℕ} (a : ℕ)
    (h_nine : 9 ∣ Nat.card k - 1)
    (hξ : IsPrimitiveRoot ξ (Nat.card k ^ 3 ^ (e + 1) - 1)) (hl : Nat.Prime l) :
    (Set.Iio (3 ^ (e + 1))).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ Nat.card k ^ i := by
  -- The period of `ξ ^ l ^ a` under `x ↦ x ^ Nat.card k` divides `3 ^ (e + 1)`; it is enough to see
  -- that it does not divide `3 ^ e`.
  have h_one_lt_card : 1 < Nat.card k := one_lt_card
  obtain ⟨s, hs_sub⟩ : 9 ∣ Nat.card k ^ 3 ^ e - 1 :=
    h_nine.trans (sub_one_dvd_pow_sub_one _ (3 ^ e))
  have hs : Nat.card k ^ 3 ^ e = 9 * s + 1 := by grind
  obtain ⟨hξ_ne, hξ_fixed⟩ : ξ ≠ 0 ∧ ξ ^ Nat.card k ^ 3 ^ (e + 1) = ξ := by
    simpa [pow_pred_eq_one_iff, succ_le_iff, h_one_lt_card] using hξ.pow_eq_one
  -- `(9 * s + 1) ^ 3 - 1 = 9 * s * b`, so `ξ ^ (9 * s)` has order `b`
  set b : ℕ := s * (81 * s + 27) + 3
  have h_order_eq : Nat.card k ^ 3 ^ (e + 1) - 1 = 9 * s * b := by
    rw [pow_succ, pow_mul, hs]
    lia
  have h_primitive : IsPrimitiveRoot (ξ ^ (9 * s)) b := hξ.pow (by simpa) h_order_eq
  -- `b` is no power of `l`: it is divisible by `3`, not by `9`, and `b ≠ 3` as `s ≠ 0`
  have h_not_dvd : ¬b ∣ l ^ a := by
    intro h_dvd_pow
    have h_three_dvd_b : 3 ∣ b := by lia
    obtain rfl : 3 = l := prime_eq_prime_of_dvd_pow prime_three hl (h_three_dvd_b.trans h_dvd_pow)
    obtain ⟨i, -, hb_eq⟩ : ∃ i ≤ a, b = 3 ^ i := (dvd_prime_pow hl).mp h_dvd_pow
    -- `b ≥ 3`, `b = 3` would force `s = 0`, and `9` divides `3 ^ (i + 2)` but not `b`.
    rcases i with _ | _ | i <;> grind [one_lt_pow]
  have h_period : minimalPeriod (fun x : K ↦ x ^ Nat.card k) (ξ ^ l ^ a) = 3 ^ (e + 1) := by
    refine minimalPeriod_eq_prime_pow ?_ ?_
    · -- `ξ ^ l ^ a` is not fixed by `x ↦ x ^ Nat.card k ^ 3 ^ e`: that would make
      -- `(ξ ^ (9 * s)) ^ l ^ a = 1`, so `b ∣ l ^ a`.
      have h_pow_ne_one : ¬(ξ ^ (9 * s)) ^ l ^ a = 1 :=
        mt (h_primitive.dvd_of_pow_eq_one _) h_not_dvd
      simpa [IsPeriodicPt, IsFixedPt, hs, pow_right_comm ξ (l ^ a), pow_succ ξ, mul_pow, hξ_ne]
        using h_pow_ne_one
    · simp [IsPeriodicPt, IsFixedPt, pow_right_comm ξ (l ^ a), hξ_fixed]
  simpa [h_period] using
    iterate_injOn_Iio_minimalPeriod (f := fun x : K ↦ x ^ Nat.card k) (x := ξ ^ l ^ a)

/-- Let `K` be the algebraically closed field over the finite field `k`, and `T` its faithful
character. Let `P` be monic and irreducible over `k`, with nonzero constant term and a root `y` in
`K`, and let `a` be a unit of `k`. Then at every similarity class `x`, `labelChar T (P.scaleRoots a)
x` equals `labelChar T P x` times `thetaChar T (Nat.card k) a` at the product of the eigenvalues of
`x` in `K`. -/
private lemma labelChar_scaleRoots_of_irreducible [Algebra k K] {P : k[X]} {y : K}
    (hP_monic : P.Monic) (hP_irred : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0)
    (hy : P.aeval y = 0) :
    labelChar T (P.scaleRoots a) = fun x : SimClass k ↦ labelChar T P x *
      thetaChar T (Nat.card k) (algebraMap k K a) (x.charpoly.aroots K).prod := by
  let θ : MulChar K ℂ := thetaChar T (.card k) (algebraMap k K a)
  let w (x : SimClass k) : ℂ := θ (x.charpoly.aroots K).prod
  change labelChar T (P.scaleRoots a) = fun x ↦ labelChar T P x * w x
  ext m f
  have hP_irred_scaled : Irreducible (P.scaleRoots a) := hP_irred.map (scaleRootsEquiv a)
  -- `greenTau` may be computed with any root: take `y` for `P` and `a * y` for the scaled `P`.
  rw [labelChar_eq_greenTau T hP_irred_scaled ((monic_scaleRoots_iff _).mpr hP_monic),
    labelChar_eq_greenTau T hP_irred hP_monic, greenTau_eq hP_irred hP_coeff hy,
    greenTau_eq hP_irred_scaled (by simpa) (scaleRoots_aeval_eq_zero hy)]
  suffices h_cusp : m = P.natDegree →
    greenCuspidal k (thetaChar T (.card k ^ P.natDegree) (algebraMap k K a * y)) (simClassOf f) =
      w (simClassOf f) * greenCuspidal k (thetaChar T (.card k ^ P.natDegree) y) (simClassOf f) by
    -- Both sides vanish unless `m = P.natDegree`, where `h_cusp` applies.
    by_cases m = P.natDegree <;> simp_all [mul_comm (w (simClassOf f)), mul_assoc]
  -- By `greenCuspidal_simClassOf_eq_mul`, compare the two characters at `z` when the eigenvalues
  -- of `f` are the `z ^ q ^ i`, `i < deg P`, `q = |k|`. Then `w (simClassOf f)` is `θ` at the
  -- norm of `z`, which is the value at `z` of the character named by `a` for `q ^ deg P`
  -- (`thetaChar_eq_apply_norm_pow`).
  refine fun hm ↦ greenCuspidal_simClassOf_eq_mul _ _ fun z ↦ ?_
  by_cases z = 0
  · -- At `z = 0` both sides vanish.
    simp_all [w, θ, ← range_val, MulChar.map_zero, prod_pow_eq_pow_sum]
  · simp_all [w, θ, thetaChar_mul, root_pow_card_pow_pred_eq_one hP_irred hP_coeff hy,
      ← range_val, thetaChar_eq_apply_norm_pow T one_lt_card _ _ rfl (pow_one _),
      prod_pow_eq_pow_sum, root_pow_card_pow_eq_self_iff (irreducible_X_sub_C a.val)]

/-- Let T be faithful, let c be a label of degree r (monic squarefree, with nonzero constant term)
and let χ be a multiplicative character of k. Then Ξ_c(g)·χ(det g) = Ξ_{c'}(g) for g in GL_n(k), for
any n, where c' = `c.scaleRoots x_χ` has roots x_χ times those of c. Here Ξ_c = `labelChar T c` is
the parabolic-induction product of the τ_P over the irreducible factors P of c, and
x_χ = `charName T χ` ∈ kˣ. A case of the compatibility of Green's characters with twisting by
χ∘det. -/
lemma evalGL_labelChar_mul_det [Algebra k K]
    [DecidableEq n] (hc : IsLabel r c) (χ : MulChar k ℂ) (g : GL n k) :
    (labelChar T c).evalGL g * χ g.val.det =
      (labelChar T (c.scaleRoots (charName T χ))).evalGL g := by
  -- `θ` extends `χ` to `K` (`thetaChar_charName`), so `χ (det g)` is the value `w` of `θ` at the
  -- product of the eigenvalues of `g` in `K`. It is multiplicative in stable subspace and quotient,
  -- so by induction on `c` it is enough to twist each factor `labelChar T P`.
  let a : kˣ := charName T χ
  let θ : MulChar K ℂ := thetaChar T (.card k) (algebraMap k K a)
  let w (x : SimClass k) : ℂ := θ (x.charpoly.aroots K).prod
  have h_det_eq : χ g.val.det = w (simClassOf g.val.toLin') := by
    rw [← thetaChar_charName T, RingHom.map_det, det_eq_prod_roots_charpoly,
      RingHom.mapMatrix_apply, charpoly_map, ← charpoly_toLin', ← charpoly_simClassOf]
  have h_w_mul {m : ℕ} {f : Module.End k (Fin m → k)} (W : StableSubspace f) :
      w (simClassOf f) = w (simClassOf W.endOnSub) * w (simClassOf W.endOnQuot) := by
    simp [w, ← charpoly_endOnSub_mul_endOnQuot _ W, aroots_mul,
      (LinearMap.charpoly_monic _).ne_zero]
  have h_scaleRoots_eq : labelChar T (c.scaleRoots a) = fun x ↦ labelChar T c x * w x := by
    refine hc.induction_irreducible_mul K ?_ fun P _ c y hP_monic hP_irred hP_coeff hy ih ↦
      Hall.ext fun _ f ↦ ?_
    · -- The constant `1`: both sides are read in dimension `0`.
      funext x
      simp_all [w, eq_simClassOf_zero_of_dim_eq_zero]
    simp only [mul_scaleRoots_of_noZeroDivisors, map_mul, ih, mul_simClassOf, finsum_mul]
    refine finsum_congr fun W ↦ ?_
    rw [show labelChar T (P.scaleRoots a) = fun x ↦ labelChar T P x * w x from
      labelChar_scaleRoots_of_irreducible a hP_monic hP_irred hP_coeff hy, h_w_mul W,
      mul_mul_mul_comm]
  simp [h_det_eq, h_scaleRoots_eq, a, Hall.evalGL]

end LabelTwist

end New
