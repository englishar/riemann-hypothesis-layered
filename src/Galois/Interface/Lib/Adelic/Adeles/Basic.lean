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
public import Twist.Lib.Adelic.Adeles.Basic

/-! # `Strip.Lib.Adelic.Adeles.Basic`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.Adeles.Basic`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Adeles.Basic` for the overview. -/

@[expose] public section

noncomputable section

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

/-- The maps on finite adeles induced by a field isomorphism and its inverse cancel. -/
lemma adeleMap_ringEquiv_symm_apply_apply [NumberField L] (e : K ≃+* L) (x : 𝔸f K) :
    adeleMap e.symm.toRingHom (adeleMap e.toRingHom x) = x := by
  rw [adeleMap_adeleMap, e.symm_toRingHom_comp_toRingHom, adeleMap_id]

end New

end AdeleMap

end
