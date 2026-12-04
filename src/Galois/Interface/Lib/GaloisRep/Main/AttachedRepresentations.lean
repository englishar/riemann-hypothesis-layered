module

import Mathlib.Analysis.Polynomial.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import Galois.Interface.Lib.GaloisRep.Main.LocalConditions
public import Galois.Interface.Lib.PadicHodge.Characters
public import Strip.Lib.Weil.DualPair.FiniteAction
public import Strip.Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.GLn.SchurModule.SchurNorm
public import Galois.Interface.Lib.Weil.Unramified.SplitHecke
public import Galois.Interface.Lib.General.LinearAlgebra.MatrixPolynomials
public import Galois.Interface.Lib.GaloisRep.Main.Defs

/-! # `Galois.Proof.Lib.GaloisRep.Main.AttachedRepresentations`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.GaloisRep.Main.AttachedRepresentations`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.GaloisRep.Main.AttachedRepresentations` for the overview. -/

@[expose] public section

/-! ## Attached representations and the existence statement -/

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [NumberField E] [Algebra E Ω]
  [Fintype n] [DecidableEq n]

/-- The representation `ρ` of `H`, read in the Galois group through a map `j`, is attached to the
system `P` of complex polynomials indexed by the finite places of `E`: `ρ` is continuous with
non-degenerate trace form, `j` is open, and for every `η > 0` the coefficients of
`det (X - ρ x) - ιℓ (P w)` have norm at most `η` for most Frobenius data `(w, A, s)` and all `x`
with `j x = s`. When `j` is omitted, `H` is the Galois group itself and `j` is the identity. -/
structure Attached (P : FinPlace E → Polynomial ℂ) {H : Type} [Group H] [TopologicalSpace H]
    (ρ : H →* GL n (PadicAlgCl ℓ)) (j : H → Gal(Ω/E) := by exact id) : Prop where
  /-- The representation is continuous. -/
  continuous : Continuous ρ
  /-- The trace form of the representation is non-degenerate. -/
  isTraceNondeg : IsTraceNondeg ρ
  /-- The map to the Galois group is open. -/
  isOpenMap : IsOpenMap j
  /-- Let `η > 0`. For most Frobenius data, with place `w` and Frobenius element `s`, and all `x`
  with `j x = s`, all coefficients of `det (X - ρ x) - ιℓ (P w)` have norm at most `η`. -/
  eventually_norm_coeff_le ⦃η : ℝ⦄ (hη : 0 < η) :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ∀ x : H, j x = y.frob →
      ∀ i : ℕ, ‖((ρ x).val.charpoly - (P y.place).map ιℓ.toRingHom).coeff i‖ ≤ η

end New.GaloisRep
