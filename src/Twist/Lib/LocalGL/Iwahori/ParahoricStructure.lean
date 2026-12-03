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
public import Strip.Lib.General.Groups.BesselGroups
public import Strip.Lib.General.Topology
import Strip.Lib.Adelic.Unitary.Defs
import Strip.Lib.General.LinearAlgebra.HermiteForm
import TauCeti.RepresentationTheory.Subrepresentation
public import Twist.Lib.Adelic.Hecke.ClassSums
public import Strip.Lib.LocalGL.Iwahori.ParahoricStructure

/-! # `Galois.Discharge.Lib.LocalGL.Iwahori.ParahoricStructure`: `Twist` part

The `Twist`-layer declarations of `Galois.Discharge.Lib.LocalGL.Iwahori.ParahoricStructure`, split out of it in the layered
refactor (stage 3). See `Galois.Discharge.Lib.LocalGL.Iwahori.ParahoricStructure` for the overview. -/

@[expose] public section

noncomputable section

section IwahoriDefs

open Finset Units Equiv Matrix WithZero Valued IsLocalRing PEquiv

namespace New

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (σ : Perm n) {O : Subring R}

/-! ### Permutation matrices and residues -/

/-- The homomorphism sending a permutation σ to the permutation matrix in GL_n(R) that maps e_i
to e_{σ(i)}. -/
abbrev permGL : Perm n →* GL n R := permMatrixHom.toHomUnits

lemma permGL_mem_intGL : permGL σ ∈ intGL n O := ⟨permGL σ, by aesop⟩

end New

end IwahoriDefs

end
