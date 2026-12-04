module

import TauCeti.RingTheory.DiscreteValuationRing.BlockSolutions
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
public import Galois.Interface.Lib.General.Algebra.FittingIdealsAndLengths

/-! # `Galois.Proof.Lib.General.Algebra.BlockFittingBound`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.General.Algebra.BlockFittingBound`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.General.Algebra.BlockFittingBound` for the overview. -/

@[expose] public section

open IsDiscreteValuationRing Matrix Module Submodule Fintype Ideal LinearMap

namespace New.Selmer

variable {O : Type} [CommRing O]

variable (O) in
/-- The divisible module K/O, where K = Frac(O). -/
abbrev DivisibleQuot : Type := FractionRing O ⧸ (1 : Submodule O (FractionRing O))

end New.Selmer
