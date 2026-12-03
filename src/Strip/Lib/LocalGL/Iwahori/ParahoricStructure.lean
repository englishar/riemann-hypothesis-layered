module

import TauCeti.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.UniformSpace.Uniformizable
public import Strip.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.General.Groups.BesselGroups
public import Strip.Lib.General.Topology
import Strip.Lib.Adelic.Unitary.Defs
import Strip.Lib.General.LinearAlgebra.HermiteForm
import TauCeti.RepresentationTheory.Subrepresentation

/-! # `Galois.Discharge.Lib.LocalGL.Iwahori.ParahoricStructure`: `Strip` part

The `Strip`-layer declarations of `Galois.Discharge.Lib.LocalGL.Iwahori.ParahoricStructure`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.LocalGL.Iwahori.ParahoricStructure` for the overview. -/

@[expose] public section

noncomputable section

section IwahoriDefs

open Finset Units Equiv Matrix WithZero Valued IsLocalRing PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

variable {i j : n} (hij : i ≠ j) {F : Type*} [Field F] [Valued F ℤᵐ⁰]

/-- In `𝒪[F]`, `residue 𝒪[F] a = 0` if and only if `v a.val < 1`. -/
@[simp high]
lemma residue_eq_zero_iff_valuation_lt_one {a : 𝒪[F]} : residue 𝒪[F] a = 0 ↔ v a.val < 1 :=
  residue_eq_iff_valuation_sub_lt_one.trans (by simp)

end New

end IwahoriDefs

end
