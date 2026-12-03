module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import Strip.Lib.Adelic.Hecke.Basic
public import Strip.Lib.General.Topology
public import Strip.Lib.Adelic.Adeles.Basic
public import Strip.Lib.General.Groups.CongruenceSubgroups
public import Strip.Lib.Adelic.Unitary.Defs

/-! # `Strip.Lib.Adelic.Unitary.Defs`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Unitary.Defs`, split out of it in the layered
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

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

attribute [local simp] New.G.adeleMatrix

instance instCompactSpaceSubtypeGfMemSubgroupOfIsLevel [h : IsLevel K] : CompactSpace K := isCompact_iff_compactSpace.1 h.isCompact

end

end Levels

end New

end SpaceDefs

end
