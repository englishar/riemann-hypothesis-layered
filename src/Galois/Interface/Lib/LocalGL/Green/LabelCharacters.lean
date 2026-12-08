module

import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PicardGroup
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.Simple.Basic
public import Strip.Lib.LocalGL.Green.TauFunctions
public import Strip.Lib.LocalGL.Shintani.CosetDescent
import Strip.Lib.General.NumberTheory.FrobeniusOrbits
import Strip.Lib.LocalGL.Green.CuspidalFunctions
public import Strip.Lib.LocalGL.Green.LabelCharacters
public import Twist.Lib.General.Groups.CharacterTheory
public import Galois.Interface.Lib.LocalGL.Green.TauFunctions

/-! # `Galois.Proof.Lib.LocalGL.Green.LabelCharacters`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.LocalGL.Green.LabelCharacters`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.LocalGL.Green.LabelCharacters` for the overview. -/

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

/-- Let K be an algebraically closed field over the finite field k, with an injective multiplicative
character T : K → ℂ. For a multiplicative character χ of k, let a ∈ kˣ be its name under T, the
inverse of the isomorphism a ↦ θ_a restricted to k, with θ_a formed with Q = |k|. Then Green's class
function Ξ_{X − a} equals χ∘det on similarity classes of dimension 1 and is zero on all other
classes.

A case of Green's identification of his rank-one characters with the multiplicative characters of
`k`. -/
lemma labelChar_X_sub_C (χ : MulChar k ℂ) :
    labelChar T (X - C (charName T χ).val : k[X]) = (detChar χ).rankPart 1 := by
  -- The left side is minus the rank `1` part of `greenCuspidal k θ`, where `θ` extends `χ`.
  rw [labelChar_eq_greenTau T (irreducible_X_sub_C _) (monic_X_sub_C _), greenTau,
    natDegree_X_sub_C, chosenRoot_X_sub_C, pow_one, pow_one]
  ext m g
  rcases ne_or_eq m 1 with hm | rfl
  · simp [hm]
  -- In rank `1`, `greenCuspidal k θ = -brauerLift k θ`.
  have h_rank_one := mul_apply_eq_zero_of_dim_lt (greenCuspidal_eq_zero_of_dim_lt_one
    (thetaChar T (Nat.card k) (algebraMap k K (charName T χ))))
    (one_sub_constOne_pow_apply_eq_zero 1) (simClassOf g) (by simp)
  simp [mul_sub, add_eq_zero_iff_eq_neg] at h_rank_one
  -- The characteristic polynomial is linear, so `brauerLift` has a single term.
  have h_roots : g.charpoly.aroots K = {algebraMap k K (-g.charpoly.coeff 0)} := by
    rw [aroots, g.charpoly_monic.eq_X_add_C (by simp [g.charpoly_natDegree])]
    simp
  simp [h_rank_one, h_roots, detChar, -map_neg, -map_mul, thetaChar_charName]

/-- If x_χ = `New.charName` T χ is not a root of the label c, then the skewing operator of the
character χ of GL_1(k) kills Ξ_c. -/
lemma skew_detChar_labelChar_eq_zero (hc : IsLabel r c) {χ : MulChar k ℂ}
    (h_not_root : c.eval (charName T χ : k) ≠ 0) :
    skew 1 ((detChar χ).rankPart 1) (labelChar T c) = 0 := by
  -- `(detChar χ).rankPart 1` is `greenTau T P` for the linear `P = X - charName T χ`.
  let a : k := charName T χ
  have h_irred : Irreducible (X - C a) := irreducible_X_sub_C a
  have h_label : IsLabel 1 (X - C a) :=
    ⟨monic_X_sub_C a, h_irred.squarefree, natDegree_X_sub_C a, by simp [a]⟩
  rw [← labelChar_X_sub_C T, labelChar_eq_greenTau T h_irred (monic_X_sub_C a)]
  exact skew_greenTau_labelChar_eq_zero T hc h_irred h_label (mt dvd_iff_isRoot.mp h_not_root)

end LabelCharacters

/-!
## Label idempotents and hyperplane sums

For a polynomial `c` over `k`, `New.labelIdem n c` is the element
`e_c = ∑ (Ξ_c(1) / |G|) · conj Ξ_c(g) · g` of `ℂ[G]`, `G = GL_n(k)`, where `Ξ_c` is Green's
character with label `c` (`New.labelChar`); it is `0` unless `c` is a label of degree `|n|`.
-/

section LabelIdempotents

open Matrix Finset Hall LinearMap Function Submodule MonoidAlgebra Representation

attribute [local instance low] Fintype.ofFinite

variable {n ι : Type _} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {k : Type _}
  [Field k] [Finite k]

/-- For a finite field `k`, a finite type `n`, an algebraically closed extension `K` of `k` with
an injective multiplicative character `T : MulChar K ℂ` (`New.IsFaithfulMulChar`), a label
`c : Polynomial k` of degree `|n|` (`New.IsLabel`), a multiplicative character `χ : MulChar k ℂ`
whose name `charName T χ` is not a root of `c`, and a nonzero vector `l : n → k`, the average over
the hyperplane subgroup `hyperplaneGroup l` of invertible matrices `g = 1 + u lᵀ` (`u : n → k`) of
`(labelChar T c).evalGL g * χ⁻¹ (det g)` is zero. -/
private lemma finMean_labelChar_mul_inv_det_hyperplaneGroup {K : Type*} [Field K] [Algebra k K]
    (T : MulChar K ℂ) [IsFaithfulMulChar K T] {c : Polynomial k} (hc : IsLabel (Fintype.card n) c)
    {χ : MulChar k ℂ} (hχ : ¬c.IsRoot (charName T χ)) {l : n → k} (hl : l ≠ 0) :
    finMean (fun g : hyperplaneGroup l ↦
      (labelChar T c).evalGL g.val * χ⁻¹ g.val.val.det) = 0 := by
  -- In a suitable basis `N` consists of the block triangular matrices with diagonal blocks a
  -- scalar and `1`, so the average is a value of the skew function, which vanishes by
  -- `skew_detChar_labelChar_eq_zero`.
  let N := hyperplaneGroup l
  -- Split `n → k` as `k` times a copy of the hyperplane `l ⬝ᵥ u = 0`.
  obtain ⟨L, hL⟩ := (ker (dotProductEquiv k n l)).exists_isCompl
  have h_range_dot : LinearMap.range (dotProductEquiv k n l) = ⊤ := by
    simpa [range_eq_top, surjective_iff_ne_zero]
  let e : (n → k) ≃ₗ[k] k × ((n → k) ⧸ L) :=
    (dotProductEquiv k n l).equivProdOfSurjectiveOfIsCompl L.mkQ h_range_dot L.range_mkQ
      (by simpa using hL)
  -- `1 + (E u).1` and `(E u).2` are the scalar block and the off-diagonal block of `1 + u lᵀ`.
  let E : (n → k) ≃ₗ[k] (k →ₗ[k] k) × (k →ₗ[k] (n → k) ⧸ L) :=
    e ≪≫ₗ .symm (prodEquiv k ≪≫ₗ ringLmapEquivSelf k k (k × ((n → k) ⧸ L)))
  have h_det (u : n → k) : (1 + vecMulVec u l).det = (1 + (E u).1).det := by
    simp [E, e, vecMulVec_eq Unit, det_one_add_mul_comm]
  have h_cls (u : n → k) : simClassOf (.id + (vecMulVec u l).mulVecLin) =
      simClassOf (blockTriangularEnd 1 (1 + (E u).1) (E u).2) :=
    simClassOf_eq_of_equiv e (by simp [E, e, vecMulVec_mulVec, add_comm])
  -- `N` is parametrized by an invertible scalar block `g` and an arbitrary off-diagonal block `x`.
  let param (g : (Module.End k k)ˣ) (x : k →ₗ[k] (n → k) ⧸ L) : N :=
    ⟨.mk'' (1 + vecMulVec (E.symm (g.val - 1, x)) l)
      (by simpa [h_det] using g.isUnit.map LinearMap.det), _, rfl⟩
  have h_param : Bijective (uncurry param) := by
    refine ⟨?_, fun ⟨g, u, hu⟩ ↦ ⟨(g.det • 1, (E u).2), ?_⟩⟩
    · rintro ⟨g, x⟩ ⟨g', x'⟩ h_param_eq
      have h_vecMulVec_eq :
          vecMulVec (E.symm (g.val - 1, x)) l = vecMulVec (E.symm (g'.val - 1, x')) l := by
        simpa [param, Units.ext_iff] using congrArg Subtype.val h_param_eq
      have h_zero : vecMulVec (E.symm (g.val - 1, x) - E.symm (g'.val - 1, x')) l = 0 := by
        rw [sub_vecMulVec, h_vecMulVec_eq, sub_self]
      simpa [Units.ext_iff] using E.symm.injective
        (sub_eq_zero.mp ((vecMulVec_eq_zero.mp h_zero).resolve_right hl))
    · apply Subtype.ext
      simp_all [param, E, Units.smul_def, Units.ext_iff]
  -- Through `param`, the mean over `N` becomes the mean over the scalar block `g` of `χ⁻¹(det g)`
  -- times the block average over `x`: a value of the skew function of `χ ∘ det`.
  have h_skew : skew (Module.finrank k k) ((detChar χ).rankPart (Module.finrank k k))
      (labelChar T c) = 0 := by
    simpa using skew_detChar_labelChar_eq_zero T hc hχ
  have h_skew_at : (finMean fun g : (Module.End k k)ˣ ↦
      starRingEnd ℂ ((detChar χ).rankPart (Module.finrank k k) (simClassOf g.val)) *
        finMean fun x : k →ₗ[k] (n → k) ⧸ L ↦
          labelChar T c (simClassOf (blockTriangularEnd 1 g.val x))) = 0 := by
    simpa only [skew, rankInner_eq_classInner_simClassOf, classInner, blockAverage_simClassOf,
      Hall.zero_apply] using congrFun h_skew (simClassOf (1 : Module.End k ((n → k) ⧸ L)))
  have h_term (g : (Module.End k k)ˣ) (x : k →ₗ[k] (n → k) ⧸ L) :
      (labelChar T c).evalGL (param g x).val * χ⁻¹ (param g x).val.val.det =
        starRingEnd ℂ ((detChar χ).rankPart (Module.finrank k k) (simClassOf g.val)) *
          labelChar T c (simClassOf (blockTriangularEnd 1 g.val x)) := by
    have h_const : g.val 1 = -(LinearMap.charpoly g.val).coeff 0 := by
      simp [← LinearMap.det_ring, LinearMap.det_eq_sign_charpoly_coeff]
    simp [param, mul_comm (labelChar _ c _), h_det, h_cls, ← χ.star_apply', Hall.evalGL,
      h_const, detChar]
  rw [finMean_equiv (.ofBijective _ h_param) (fun p ↦ h_term p.1 p.2), finMean_prod]
  simpa only [finMean_const_mul] using h_skew_at

/-- Let χ be a multiplicative character of k whose name x_χ ∈ kˣ (`New.charName`) is not a root of
the polynomial c, and let l be a nonzero vector. Here e_c = `labelIdem n c` is ∑ (Ξ_c(1)/|G|)·conj
Ξ_c(g)·g in ℂ[G], G = GL_n(k), with Ξ_c formed with `New.faithfulChar` k, a fixed injective
multiplicative character of an algebraically closed field over k (`New.IsFaithfulMulChar`), when c
is a label of degree
|n|, and is 0 otherwise. Then the sum of χ(det h)⁻¹ h over the invertible h = 1 + u lᵀ (the matrices
that fix the hyperplane l ⬝ᵥ x = 0 pointwise), multiplied on the right by e_c, is zero. -/
lemma hyperplaneSum_mul_labelIdem {c : Polynomial k} {χ : MulChar k ℂ}
    (hχ : ¬c.IsRoot (charName (faithfulChar k) χ)) {l : n → k} (hl : l ≠ 0) :
    hyperplaneSum χ l * labelIdem n c = 0 := by
  -- Let `N` be the group of invertible `1 + u lᵀ`. The character of `c` restricted to `N` is
  -- orthogonal to `χ ∘ det` by `finMean_labelChar_mul_inv_det_hyperplaneGroup`.
  rw [IsClassFunction.commute (isClassFunction_labelIdem_coeff c)]
  obtain hc | hc := em' (IsLabel (Fintype.card n) c)
  · -- If `c` is not a label of degree `|n|`, then `e_c = 0`.
    simp [hc, labelIdem]
  let N := hyperplaneGroup l
  -- `ρ` is the one-dimensional representation `χ⁻¹ ∘ det` of `N`.
  let ρ : Representation ℂ N ℂ :=
    .comp .smulOneHom { toFun g := χ⁻¹ g.val.det, map_one' := by simp, map_mul' := by simp }
  let Ξ : GL n k → ℂ := (labelChar (faithfulChar k) c).evalGL
  have h_isChar := (hc.isIrreducibleChar_labelChar (n := n) (faithfulChar k)).isChar
  have h_orth : finMean (Ξ ∘ N.subtype * ρ.character) = 0 := by
    have h_char (g : N) : ρ.character g = χ⁻¹ g.val.val.det := by simp [ρ, character]
    simpa [Ξ, Pi.mul_def, h_char] using
      finMean_labelChar_mul_inv_det_hyperplaneGroup (faithfulChar k) hc hχ hl
  -- Orthogonality kills every translate of the character, hence every coefficient of the product.
  ext x
  -- The coefficient at `x` is `Ξ 1 / |GL n k|` times this sum, which simp writes over the subtype
  -- of the `g` with `g = 1 + u lᵀ`: that is `N` with its definition unfolded.
  have h_sum_zero : ∑ g : {g : GL n k // ∃ u : n → k, (g : Matrix n n k) = 1 + vecMulVec u l},
      (labelChar (faithfulChar k) c).evalGL (g.val * x⁻¹) * χ⁻¹ g.val.val.det = 0 := by
    change ∑ g : N, Ξ (g.val * x⁻¹) * χ⁻¹ (g : GL n k).val.det = 0
    simpa [ρ, asAlgebraHom_eq_sum, LinearMap.ext_ring_iff] using
      h_isChar.asAlgebraHom_groupAlgElem_eq_zero N.subtype x⁻¹ h_orth
  simp [hc, sum_ite, ← sum_subtype_eq_sum_filter, ← h_isChar.apply_inv, mul_assoc, ← mul_sum,
    labelIdem, hyperplaneSum, coeff_mul_apply_right, Finsupp.sum_fintype, h_sum_zero]

end LabelIdempotents

end New
