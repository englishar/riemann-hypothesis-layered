module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Data.Matrix.Countable
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.MetricSpace.Polish.Matrix
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import Strip.Lib.Speed
public import Strip.Lib.General.Groups.CongruenceSubgroups
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

/-! # `Strip.Lib.General.Groups.CongruenceSubgroups`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.Groups.CongruenceSubgroups`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Groups.CongruenceSubgroups` for the overview. -/

@[expose] public section

noncomputable section

open Function Matrix MeasureTheory MulOpposite Set Notation Topology Units

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

namespace New

section Matrices

variable {m n R S : Type*} [DecidableEq n]

/-! ### Special matrices -/

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R}

omit [Fintype n] in
lemma one_map_ringHom (f : R →+* S) : (1 : Matrix n n R).map f = 1 :=
  Matrix.map_one f f.map_zero f.map_one

end Matrices

end New

end
