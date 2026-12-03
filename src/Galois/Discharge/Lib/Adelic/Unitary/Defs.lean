module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import Strip.Lib.Adelic.Hecke.Basic
public import Galois.Discharge.Lib.General.Topology
public import Strip.Lib.Adelic.Adeles.Basic
public import Strip.Lib.General.Groups.CongruenceSubgroups
public import Twist.Lib.Adelic.Unitary.Defs

/-! # `Strip.Lib.Adelic.Unitary.Defs`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.Adelic.Unitary.Defs`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Unitary.Defs` for the overview. -/

@[expose] public section

noncomputable section

section SpaceDefs

open NumberField MeasureTheory Measure Matrix GeneralLinearGroup WithZero Filter Valued

namespace New

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-- Imposing local conditions on a union of places intersects the two local levels. -/
lemma localLevel_union {S T : Set (FinPlace E)}
    {K : (w : FinPlace E) → Subgroup (GL n (LocField w))} :
    localLevel n (S ∪ T) K = localLevel n S K ⊓ localLevel n T K := by
  ext g
  simp only [Subgroup.mem_inf, mem_localLevel, Set.mem_union, or_imp, forall_and]

end

end Levels

end New

end SpaceDefs

end
