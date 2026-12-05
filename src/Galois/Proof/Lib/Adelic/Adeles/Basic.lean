module

import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import Mathlib.Algebra.Star.Subsemiring
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
import TauCeti.Topology.Algebra.Module.ModuleTopology
public import Comparison.Lib.Speed
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import Galois.Interface.Lib.Adelic.Adeles.Basic

/-! # `Strip.Lib.Adelic.Adeles.Basic`: `Galois.Proof` part

The `Galois.Proof`-layer declarations of `Strip.Lib.Adelic.Adeles.Basic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Adeles.Basic` for the overview. -/

@[expose] public section

noncomputable section

section AdeleDefs

open NumberField Ideal IsDedekindDomain Filter Valued IsCMField RestrictedProduct Set
  IsLocalRing HeightOneSpectrum WithZeroTopology WithZero adicCompletion
open scoped Classical

namespace New

variable (E : Type*) [Field E]

variable [NumberField E]

variable {E} (w : FinPlace E)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  {w : FinPlace K} (x : 𝓞 K)

attribute [local simp] New.v_algebraMap_eq_valuation

attribute [local fun_prop] New.continuous_v

/-! ### Functoriality in the number field -/

variable {u : FinPlace K} {w : FinPlace L}

/-- The pullback of the valuation at w along the map of completions is equivalent to the valuation
at the place u below w. -/
lemma isEquiv_comap_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    (v.comap (locMap f hw)).IsEquiv v :=
  Valuation.isEquiv_of_val_le_one (by simp)

end New

end AdeleDefs

/-!
## Functoriality under embeddings of number fields

* `New.FinPlace.comap_surjective`: every place has a place above it.

Identities between adelic maps are checked on the field, which is dense
(`New.denseRange_algebraMap_finAdele`).
-/

section AdeleMap

open NumberField

namespace New

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [Field M]
  [NumberField M] (g : L →+* M) (f : K →+* L)

variable [NumberField L]

/-- A finite adele of `K` is integral if and only if its image in the finite adeles of `L` is. -/
@[simp]
lemma adeleMap_mem_Ô {x : 𝔸f K} : adeleMap f x ∈ Ô L ↔ x ∈ Ô K := by
  simp [mem_Ô, adeleMap_apply, (FinPlace.comap_surjective f).forall]

variable [IsCMField K] [IsCMField L]

/-- For CM fields, the place below the conjugate of `u` is the conjugate of the place below `u`. -/
lemma below_star [Algebra K L] (u : FinPlace L) : (star u).below K = star (u.below K) := by
  ext x
  have h_star : RingOfIntegers.mapRingHom (algebraMap K L) (star x) =
      star (RingOfIntegers.mapRingHom (algebraMap K L) x) :=
    RingOfIntegers.ext (map_star_CM (algebraMap K L) x)
  simp [h_star]

end New

end AdeleMap

/-!
## Base change of finite adeles and Galois descent

Base change of finite adeles along an extension `L / K` of number fields.
-/

section AdeleBaseChange

open Algebra Module Basis IsDedekindDomain NumberField
open scoped TensorProduct

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

variable [Algebra K L] {ι : Type*} [Fintype ι] (b : Basis ι K L)

attribute [local simp] New.algebraMap_eq_finAdeleIncl

/-- On the coordinates of `x : L` in the basis `b`, viewed as adeles of `K`, the map
`New.adeleCombination` returns `x`, viewed as an adele of `L`. -/
lemma adeleCombination_repr (x : L) :
    adeleCombination b (Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x)) = (x : 𝔸f L) := by
  conv_rhs => rw [← b.sum_repr x]
  simp [smul_def, Fintype.linearCombination]

end New

end AdeleBaseChange

end
