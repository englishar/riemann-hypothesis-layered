module

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
public import Strip.Lib.General.Measure.HaarModulus
public import Strip.Lib.Adelic.Adeles.Basic
public import Strip.Lib.General.Topology
import Strip.Lib.General.Groups.ProfiniteCharacters
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import Strip.Lib.ClassField.Places.Ideles
import all Strip.Lib.ClassField.Places.Ideles

/-! # `Strip.Lib.ClassField.Places.Ideles`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Places.Ideles`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Places.Ideles` for the overview. -/

@[expose] public section

noncomputable section

section Ideles

open IsDedekindDomain Set Units FiniteAdeleRing

namespace New

variable {K : Type*} [Field K] [NumberField K]

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

/-! ### First properties: membership, openness and compactness -/

variable {S a v} {w : FinPlace K}

/-- The principal idele of `x` is a unit outside `S` exactly when `x` is an `S`-unit. -/
lemma principalIdele_mem_idelesUnitOff {x : Kˣ} :
    principalIdele x ∈ idelesUnitOff S ↔ x ∈ S.unit K := by
  aesop

end New

end Ideles

/-!
## Ideles, fractional ideals and the class group

Here `v` is `Valued.v`, the multiplicative valuation of a completion, so the order of an element
at a place is `-log (v _)`.
-/

section IdeleClasses

open NumberField IsDedekindDomain FractionalIdeal WithZero Subgroup ClassGroup HeightOneSpectrum
  Function Units FiniteAdeleRing Valued

namespace New

variable {K : Type*} [Field K] [NumberField K] {R S : Set (FinPlace K)}

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

/-- For finite sets `R`, `R'` of finite places there is a finite set `T` that contains `R`, meets
`R'` only inside `R`, and is such that every finite idele is a principal idele times an idele
that is a unit outside `T`. -/
lemma exists_sup_idelesUnitOff_eq_top (hR : R.Finite) (R' : Set (FinPlace K)) (hR' : R'.Finite) :
    ∃ T : Set (FinPlace K), T.Finite ∧ R ⊆ T ∧ (∀ v ∈ R', v ∈ T → v ∈ R) ∧
      principalIdele.range ⊔ idelesUnitOff T = ⊤ := by
  obtain ⟨T, hT, hRT, hTR', h_sup⟩ :=
    exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top K hR hR'
  refine ⟨T, hT, hRT, fun v hvR' hvT ↦ hTR' ⟨hvT, hvR'⟩, ?_⟩
  rw [idelesUnitOff_eq_sIntegralUnits, sup_comm]
  exact h_sup

/-- Every finite set of places `R` lies in a finite set `S` such that every finite idele is a
principal idele times an idele that is a unit outside `S`. -/
lemma exists_superset_sup_idelesUnitOff_eq_top (hR : R.Finite) :
    ∃ S : Set (FinPlace K), S.Finite ∧ R ⊆ S ∧ principalIdele.range ⊔ idelesUnitOff S = ⊤ := by
  obtain ⟨S, hS, hRS, -, h_sup⟩ := exists_sup_idelesUnitOff_eq_top hR ∅ Set.finite_empty
  exact ⟨S, hS, hRS, h_sup⟩

end New

end IdeleClasses

end
