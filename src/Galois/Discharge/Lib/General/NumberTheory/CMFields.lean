module

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealOrCMSubfield
public import Strip.Lib.Adelic.Adeles.Basic
import Strip.Lib.Adelic.Adeles.IdeleModulus
import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Twist.Lib.General.NumberTheory.CMFields

/-! # `Twist.Lib.General.NumberTheory.CMFields`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Twist.Lib.General.NumberTheory.CMFields`, split out of it in the layered
refactor (stage 3). See `Twist.Lib.General.NumberTheory.CMFields` for the overview. -/

@[expose] public section

open NumberField

/-! ## Intermediate fields of CM extensions -/

/-- Every intermediate field between a totally complex field and a CM number field is CM. -/
lemma New.isCMField_intermediateField {E L : Type*} [Field E] [NumberField E] [IsTotallyComplex E]
    [Field L] [NumberField L] [IsCMField L] [Algebra E L] (K : IntermediateField E L) :
    IsCMField K := by
  have h_complex : IsTotallyComplex K := isTotallyComplex_of_algebra E K
  have h_le : K.toSubfield ≤ TauCeti.NumberField.maximalRealOrCMSubfield L := by
    rw [TauCeti.NumberField.maximalRealOrCMSubfield_eq_top_of_isCMField]
    exact le_top
  obtain h_real | h_cm := TauCeti.NumberField.le_maximalRealOrCMSubfield_iff.mp h_le
  · exact (IsTotallyComplex.not_isTotallyReal (K := K) h_real).elim
  · exact h_cm

/-! ## CM fields obtained by adjoining a root, and their finite adeles -/

section CMAdjoinRoot

open Polynomial AdjoinRoot Algebra ComplexConjugate

namespace New

variable {E : Type*} [Field E] [NumberField E] {P : E[X]} [Fact (Irreducible P)]

variable [IsCMField E]

/-- Let `L = E[X]/(P)` be a CM field. An algebra map `ε` from the polynomials over the finite adeles
`𝔸f E` to `𝔸f L` presents `𝔸f L` as `(𝔸f E)[X]/(P)`, compatibly with `E[X] → L` and with complex
conjugation. -/
structure IsFinAdelePresentation (P : E[X]) [Fact (Irreducible P)] [IsCMField (AdjoinRoot P)]
    (ε : (𝔸f E)[X] →ₐ[𝔸f E] 𝔸f (AdjoinRoot P)) : Prop where
  /-- Every finite adele of `L` is a value of `ε`. -/
  surjective : Function.Surjective ε
  /-- The kernel of `ε` consists of the multiples of `P`. -/
  eq_zero_iff (q : (𝔸f E)[X]) : ε q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q
  /-- On polynomials over `E`, the map `ε` agrees with `E[X] → L`. -/
  apply_map (q : E[X]) : ε (q.map (algebraMap E (𝔸f E))) = AdjoinRoot.mk P q
  /-- If `c` represents the conjugate of the root of `P`, then conjugating the coefficients of `q`
  and substituting `c` for `X` conjugates `ε q`. -/
  apply_map_conj_comp {c : E[X]} (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    ε ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) = star (ε q)

/-- Let `P` be a monic irreducible polynomial over the CM field `E` such that every complex root `r`
of `P`, under every embedding of `E`, satisfies `r * star r = ν` for a fixed rational `ν`. Then
`L = E[X]/(P)` is a CM field, the root of `P` in `L` times its conjugate is `ν`, and evaluation at
the root presents the finite adeles of `L` as the polynomials over `𝔸f E` modulo `P`, compatibly
with `E[X] → L` and with complex conjugation. -/
lemma adjoinRoot_cm_presentation (hP : P.Monic) {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    ∃ _ : IsCMField (AdjoinRoot P),
      root P * star (root P) = ν ∧
      IsFinAdelePresentation P (aeval (root P : 𝔸f (AdjoinRoot P))) := by
  have cm : IsCMField (AdjoinRoot P) := isCMField_adjoinRoot_of_forall_root_mul_star_eq hν
  exact ⟨cm, adjoinRoot_root_mul_star hν,
    { surjective := aeval_root_finAdele_surjective hP
      eq_zero_iff := aeval_root_finAdele_eq_zero_iff hP
      apply_map := aeval_root_finAdele_map
      apply_map_conj_comp := aeval_root_finAdele_map_conj_comp }⟩

end New

end CMAdjoinRoot
