module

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

/-! # `Galois.Discharge.Lib.LocalGL.Green.LabelCharacters`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.LocalGL.Green.LabelCharacters`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.LocalGL.Green.LabelCharacters` for the overview. -/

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

section Label

variable (hc : IsLabel r c)

include hc

/-- Let K be an algebraically closed field over the finite field k, with an injective multiplicative
character T : K → ℂ. A label of degree d is a monic squarefree polynomial of degree d with nonzero
constant term. Let c be a label of degree r, and P an irreducible label of degree d that does not
divide c. Then skewing Ξ_c by τ_P in dimension d gives zero: for every class a, the average over
b ∈ GL_d(k) of conj τ_P(b) times the block average of Ξ_c at (a, b) is 0, where the block average is
the mean, over the corner block x, of Ξ_c at the block triangular matrix with diagonal blocks a, b
and corner x. Here τ_P is Green's class function, (−1)^d times the dimension-d part of Green's
cuspidal function, and Ξ_c is the parabolic-induction product of the τ_Q over the irreducible
factors Q of c. -/
lemma skew_greenTau_labelChar_eq_zero {d : ℕ} (hP : Irreducible P)
    (hP_label : IsLabel d P) (h_not_dvd : ¬P ∣ c) :
    skew d (greenTau T P) (labelChar T c) = 0 := by
  -- Induct on the factors of `c`, using that `skew d (greenTau T P)` is a derivation.
  obtain ⟨hP_monic, -, rfl, hP_coeff⟩ := hP_label
  refine hc.induction_irreducible_mul K (fun _ ↦ ?_)
    (fun Q _ c _ hQ_monic hQ_irred hQ_coeff _ ih hnd ↦ ?_) h_not_dvd
  · simpa [map_one] using (skew_mul isCuspidal_greenTau hP.natDegree_pos.ne' :
      skew P.natDegree (greenTau T P) (1 * 1) = _)
  · simp [map_mul, labelChar_eq_greenTau T hQ_irred hQ_monic,
      skew_mul isCuspidal_greenTau hP.natDegree_pos.ne',
      skew_of_isCuspidal isCuspidal_greenTau hP.natDegree_pos.ne',
      (rankInner_greenTau hP hP_coeff hP_monic).1 Q hQ_irred hQ_monic hQ_coeff,
      ih fun h ↦ hnd (h.mul_left Q), show P ≠ Q from fun h ↦ hnd (h.dvd.mul_right c)]

open scoped Classical in
/-- Orthonormality: let T : K → ℂ be an injective multiplicative character of an algebraically
closed field K over the finite field k, and let c, c' be labels of degree r, i.e. monic squarefree
polynomials over k of degree r with nonzero constant term. Ξ_c is the product, by parabolic
induction, of Green's class functions τ_P over the monic irreducible factors P of c. Then the
average over GL_r(k) of conj Ξ_c · Ξ_{c'} (`rankInner r`) is 1 if c = c' and 0 otherwise.

A case of Green's theorem that his characters of general linear groups over a finite field are
irreducible and distinct: the class functions Ξ_c attached to labels of one degree are orthonormal.

This corresponds to the Deligne–Lusztig orthogonality formula, restricted to GL_r and to the class
functions Ξ_c of labels of degree r, which are defined by Green's formula rather than by
Deligne–Lusztig induction. -/
lemma rankInner_labelChar (c' : k[X]) (hc' : IsLabel r c') :
    rankInner r (labelChar T c) (labelChar T c') = if c = c' then 1 else 0 := by
  -- Induct on the factors of `c`. A factor `greenTau T P` moves to the right as the derivation
  -- `skew`, which removes `P` from `c'` if `P ∣ c'` and gives `0` otherwise.
  refine hc.induction_irreducible_mul K (fun c' hc' ↦ ?_)
    (fun P r c _ hP_monic hP_irred hP_coeff _ ih c' hc' ↦ ?_) c' hc'
  · obtain rfl : c' = 1 := hc'.1.natDegree_eq_zero.mp hc'.2.2.1
    simp [rankInner]
  have hP_label : IsLabel P.natDegree P := ⟨hP_monic, hP_irred.squarefree, rfl, hP_coeff⟩
  rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic,
    rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne]
  rcases em' (P ∣ c') with h_not_dvd | ⟨c'', rfl⟩
  · rw [skew_greenTau_labelChar_eq_zero T hc' hP_irred hP_label h_not_dvd,
      ite_eq_right fun h_eq ↦ h_not_dvd ⟨c, h_eq.symm⟩]
    simp [rankInner, finMean]
  · obtain ⟨h_monic, h_sq, h_deg, h_coeff⟩ := hc'
    have hc''_monic := hP_monic.of_mul_monic_left h_monic
    have hc''_label : IsLabel r c'' := ⟨hc''_monic, h_sq.of_mul_right,
      by simpa [hP_monic.natDegree_mul hc''_monic] using h_deg,
      right_ne_zero_of_mul (by rwa [← mul_coeff_zero])⟩
    -- Of the two terms of `skew_mul`, the one acting on `labelChar T c''` vanishes.
    rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic,
      skew_mul isCuspidal_greenTau hP_irred.natDegree_pos.ne',
      skew_greenTau_labelChar_eq_zero T hc''_label hP_irred hP_label
        (hP_irred.isRelPrime_iff_not_dvd.mp (squarefree_mul_iff.mp h_sq).1),
      skew_of_isCuspidal isCuspidal_greenTau hP_irred.natDegree_pos.ne',
      (rankInner_greenTau hP_irred hP_coeff hP_monic).1 P hP_irred hP_monic hP_coeff]
    simp [ih c'' hc''_label, hP_irred.ne_zero]

end Label

/-- This is a case of Green's theorem: let K be an algebraically closed field over the finite field
k, with an injective multiplicative character T : K → ℂ. Let c be a label of degree |n|, i.e. a
monic squarefree polynomial of degree |n| with nonzero constant term. Then Green's class function
Ξ_c, evaluated on GL_n(k), is an irreducible character. Ξ_c is the parabolic-induction product of
τ_P over the monic irreducible factors P of c. -/
lemma IsLabel.isIrreducibleChar_labelChar (hc : IsLabel (Fintype.card n) c) :
    IsIrreducibleChar ((labelChar T c).evalGL (n := n)) := by
  -- `labelChar T c` is a virtual character, as it has a lift over `ℤ` along `k/k`: the Brauer lift
  -- has one (`exists_lift_brauerLift`), and each `greenTau T P` and their products are built
  -- from it.
  obtain ⟨F, hF⟩ : ∃ F : Hall k, Lift ℤ (labelChar T c) F := by
    refine hc.induction_irreducible_mul K ⟨1, by simp⟩
      fun P _r c _ξ hP_monic hP_irred _hP_coeff _hP_root ⟨F, hF⟩ ↦ ?_
    obtain ⟨G, hG⟩ : ∃ G : Hall k, Lift ℤ (greenTau T P) G :=
      ⟨_, (exists_lift_brauerLift ..).choose_spec.rankPart_mulMoebius_mul_constOne⟩
    rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic]
    exact ⟨G * F, hG.mul hF⟩
  have h_virtual : (labelChar T c).evalGL ∈ virtualChars ℤ (GL n k) := hF.evalGL_mem_virtualChars
  have h_norm : classInner ((labelChar T c).evalGL (n := n)) (labelChar T c).evalGL = 1 := by
    simp [classInner_evalGL, rankInner_labelChar T hc c hc]
  have h_degree : 0 ≤ ((labelChar T c).evalGL (n := n) 1).re := (labelChar_degree_bounds K hc).1
  -- With the function itself as test function: norm `1`, a value at `1` with nonnegative real part
  -- and integer inner products with all characters make it irreducible.
  exact isClassFunction_evalGL.isIrreducibleChar_of_classInner_eq_intCast
    isClassFunction_evalGL (h_norm.trans_ne one_ne_zero) h_norm h_degree
    fun χ hχ _ _ ↦ hχ.exists_classInner_eq h_virtual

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

/-- For a Green label `p`, the label idempotent equals the primitive central idempotent of an
irreducible representation with Green character `Ξ_p`. -/
private lemma labelIdem_eq_primitiveCentralIdempotent
    [Invertible (Nat.card (GL n k) : ℂ)] (p : Polynomial k) (hp : IsLabel (Fintype.card n) p)
    (V : FDRep ℂ (GL n k)) [Representation.IsIrreducible V.ρ]
    (hV : V.character = (labelChar (faithfulChar k) p).evalGL) :
    labelIdem n p = TauCeti.Representation.primitiveCentralIdempotent V.ρ := by
  classical
  ext x
  simp only [labelIdem, hp, ite_true, coeff_groupAlgElem,
    Finsupp.equivFunOnFinite_symm_apply_apply,
    TauCeti.Representation.primitiveCentralIdempotent_coeff, ← hV]
  change V.character 1 / Nat.card (GL n k) * starRingEnd ℂ (V.character x) =
    (Nat.card (GL n k) : ℂ)⁻¹ * V.character 1 * V.character x⁻¹
  have hchar : IsChar V.character := ⟨V, rfl⟩
  rw [div_eq_inv_mul, hchar.apply_inv]

/-- Each polynomial c over k gives an element e_c of ℂ[G], where G = GL_n(k). If c is a label of
degree |n| (monic, squarefree, nonzero constant term), e_c = ∑_g (Ξ_c(1)/|G|)·conj Ξ_c(g)·g, with
Green's class function Ξ_c formed with a fixed faithful character. If c is not such a label,
e_c = 0. The family (e_c), indexed by all polynomials c, consists of idempotents, and those of
distinct polynomials have product zero. -/
lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n) := by
  classical
  refine OrthogonalIdempotents.iff_mul_eq.mpr fun c d ↦ ?_
  obtain h | ⟨hc, hd⟩ := em' (IsLabel (Fintype.card n) c ∧ IsLabel (Fintype.card n) d)
  · -- If `c` or `d` is not a label of degree `|n|`, one factor is `0`.
    aesop (add simp labelIdem)
  let : Invertible (Nat.card (GL n k) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  obtain ⟨V, hV_simple, hV⟩ := hc.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
  have := FDRep.isIrreducible_of_simple V
  by_cases hcd : c = d
  · subst d
    rw [ite_eq_left rfl, labelIdem_eq_primitiveCentralIdempotent c hc V hV,
      TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent,
      ite_eq_left ⟨Representation.Equiv.refl _⟩]
  obtain ⟨W, hW_simple, hW⟩ := hd.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
  have := FDRep.isIrreducible_of_simple W
  have hne : ¬ Nonempty (Representation.Equiv V.ρ W.ρ) := by
    rintro ⟨e⟩
    have he := Representation.char_iso e
    change V.character = W.character at he
    have hnorm := (hc.isIrreducibleChar_labelChar (n := n) (faithfulChar k)).classInner_self
    have hzero := rankInner_labelChar (faithfulChar k) hc d hd
    rw [ite_eq_right hcd] at hzero
    rw [← classInner_evalGL, ← hV, ← hW, ← he, hV, hnorm] at hzero
    exact one_ne_zero hzero
  rw [ite_eq_right hcd, labelIdem_eq_primitiveCentralIdempotent c hc V hV,
    labelIdem_eq_primitiveCentralIdempotent d hd W hW,
    TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent,
    ite_eq_right hne]

/-- The coefficients of `e_c = New.labelIdem n c` form a class function on `GL_n(k)`: they are
constant on conjugacy classes. -/
lemma isClassFunction_labelIdem_coeff (c : Polynomial k) :
    IsClassFunction (labelIdem n c).coeff := by
  aesop (add simp [labelIdem, isClassFunction_evalGL])

variable {k : ι → Type _} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)]
  (c : ∀ w : ι, Polynomial (k w))

variable (n) in
/-- For a tuple (c_w) of polynomials over the fields k_w, the tensor product of the label
idempotents e_{c_w} in the group algebra of ∏ GL_n(k_w). -/
noncomputable def tupleIdem : MonoidAlgebra ℂ ((i : ι) → GL n (k i)) :=
  piTensorElem fun w ↦ labelIdem n (c w)

/-- Let `c = (c_w)` be a tuple of polynomials over the finite fields `k w`, and let `tupleIdem n c`
be the tensor product of the label idempotents `e_{c_w}`, an element of the complex group algebra of
`∏_w GL_n(k w)`. This element is a central idempotent (`New.IsCentralProj`): it is idempotent and
its coefficients form a class function on `∏_w GL_n(k w)`. -/
lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c) :=
  .piTensorElem fun w ↦ ⟨labelIdem_orthogonal.idem (c w), isClassFunction_labelIdem_coeff (c w)⟩

/-- For each tuple (c_w) of polynomials over the finite fields k_w, `tupleIdem` is the tensor
product ⊗_w e_{c_w} of the label idempotents of the group algebras of GL_n(k_w). It lies in the
group algebra of ∏_w GL_n(k_w). These elements are idempotents, and those of distinct tuples have
product zero. -/
lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n) := by
  refine ⟨fun c ↦ (isCentralProj_tupleIdem c).left, fun c d hcd ↦ ?_⟩
  -- Distinct tuples differ at some `w`, where the label idempotents are orthogonal.
  obtain ⟨w, hw⟩ : ∃ w : ι, c w ≠ d w := ne_iff.mp hcd
  exact piTensorElem_mul_eq_zero w (labelIdem_orthogonal.ortho hw)

/-- Let `tupleIdem n c` be the tensor product of the label idempotents `e_{c_w}` for a tuple
`c = (c_w)` of polynomials over the finite fields `k w`, an element of the complex group algebra of
`∏_w GL_n(k w)`. For any finite set `s` of such tuples, the sum of `tupleIdem n c` over `c ∈ s` is a
central idempotent of this algebra (`New.IsCentralProj`): it is idempotent and its coefficients form
a class function. -/
lemma isCentralProj_sum_tupleIdem {s : Finset ((w : ι) → Polynomial (k w))} :
    IsCentralProj (∑ c ∈ s, tupleIdem (k := k) n c) :=
  -- A sum of class functions is a class function.
  ⟨tupleIdem_orthogonal.isIdempotentElem_sum, by simp [(isCentralProj_tupleIdem _).right]⟩

end LabelIdempotents

end New
