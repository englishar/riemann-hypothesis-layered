module

public import TauCeti.RingTheory.Norm.Units
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.NumberTheory.NumberField.Global.Adeles.FiniteBaseChange
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.LocalField.Haar.AdicCompletion
import TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar
import TauCeti.Topology.Algebra.Algebra.Norm
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.TotallySplit
public import Strip.Lib.ClassField.Places.Ideles
public import Strip.Lib.General.NumberTheory.EmbeddingsAndDifferent
import Strip.Lib.Adelic.Adeles.StrongApproximation
public import Strip.Lib.Adelic.Adeles.IdeleModulus

/-! # `Strip.Lib.Adelic.Adeles.IdeleModulus`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Adeles.IdeleModulus`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Adeles.IdeleModulus` for the overview. -/

@[expose] public section

/-!
## The norm map on finite adeles

For an extension `L / K` of number fields the finite adeles of `L` are a finite free module over
those of `K` (`New.adeleBasis`), so they have an algebra norm `New.adeleNorm`. It is continuous and
extends the field norm, so identities can be checked on the dense field.
-/

section AdeleNorm

open Module Algebra NumberField Units

namespace New

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

instance instFree𝔸f : Free (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

instance instFinite𝔸f : Module.Finite (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

end New

end AdeleNorm
