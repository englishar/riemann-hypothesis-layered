module

public import TauCeti.Algebra.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
public import Strip.Lib.ClassField.Cohomology.ContinuousCocycles
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Strip.Lib.General.Groups.ProfiniteCharacters

/-! # `Strip.Lib.General.Groups.ProfiniteCharacters`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.Groups.ProfiniteCharacters`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Groups.ProfiniteCharacters` for the overview. -/

@[expose] public section

noncomputable section

/-! ## ℚ/ℤ, embeddings of ZMod n and duals of finite abelian groups -/

section RatModInt

open Nat Function QuotientAddGroup AddCircle CharacterModule ZMod NeZero AddMonoidHom AddMonoid

variable {n : ℕ} {G A B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

namespace New.QZ

/-- The group homomorphism from `ℚ/ℤ`, written multiplicatively, to `ℂˣ` sending the class of `x`
to `exp (2 π i x)`. -/
def expUnit : Multiplicative QZ →* ℂˣ :=
  TauCeti.expCircle.toMonoidHom.toHomUnits

/-- The homomorphism `expUnit : x ↦ exp (2 π i x)` from `ℚ/ℤ` to `ℂˣ` has trivial kernel. -/
lemma expUnit_eq_one_iff {a : Multiplicative QZ} : expUnit a = 1 ↔ a = 1 :=
  Units.ext_iff.trans (TauCeti.expCircle_eq_one_iff (x := a.toAdd))

end QZ

end New

end RatModInt

end
