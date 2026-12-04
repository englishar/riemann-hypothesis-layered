module

import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Strip.Lib.ClassField.Places.DecompositionCompletion
public import Galois.Interface.Lib.PadicHodge.PeriodRings.CrystallineRings
import Strip.Lib.General.LinearAlgebra.MatrixPolynomials
import Strip.Lib.Adelic.Hecke.ClassSums
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.AdicCompletion
import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
public import Galois.Interface.Lib.PadicHodge.Crystalline.Basic

/-! # `Galois.Proof.Lib.GaloisRep.Main.LocalConditions`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Galois.Proof.Lib.GaloisRep.Main.LocalConditions`, split out of it in the layered
refactor (stage 3). See `Galois.Proof.Lib.GaloisRep.Main.LocalConditions` for the overview. -/

@[expose] public section

/-!
## Local conditions at a place

All conditions except those on jumps also have a clause for `A` not above `ℓ` (`A.valuation ℓ = 1`).
-/

namespace New.GaloisRep

open Period

variable (ℓ : ℕ) [ThePrime ℓ] (E m : Type) [Fintype m] [DecidableEq m] [Field E] [Algebra E Ω]

/-- A homomorphism from Gal(Ω/E) to the invertible matrices over ℚ̄_ℓ with rows and columns
indexed by m; continuity is not part of the definition. -/
abbrev _root_.New.GalRep : Type := Gal(Ω/E) →* GL m (PadicAlgCl ℓ)

/-- An embedding of Ω in ℚ̄_ℓ that induces the place A, together with a homomorphism with open image
from the decomposition group of A to Gal(ℚ̄_ℓ/ℚ_ℓ) that goes with it (j(g)(e x) = e(g x) for g in
the decomposition group, the valuation ring of ℚ̄_ℓ pulls back along e to A, and j is an open
embedding) in the sense of `New.GaloisRep.InducesPlace`. -/
class PadicPlaceEmbedding (A : ClosurePlace) (ℓ : outParam ℕ) [ThePrime ℓ] extends OverGp
  (decompGroup Gal(Ω/E) A) ℓ where
  /-- The embedding of Ω in ℚ̄_ℓ. -/
  e : Ω →+* PadicAlgCl ℓ
  /-- The embedding induces the place A, and the map of the decomposition group goes with it. -/
  inducesPlace : InducesPlace E A e toGp

variable {ℓ E m} (r : GalRep ℓ E m)
  (A : ClosurePlace) [NumberField E] [PadicIso ℓ]
  (R : ℕ → ℕ → Prop) (J : (E →+* ℂ) → Multiset ℤ) (w : FinPlace E)

/-- The restriction of r to the decomposition group of A, acting on column vectors over ℚ̄_ℓ. -/
noncomputable abbrev decompRep :
    Representation (PadicAlgCl ℓ) (decompGroup Gal(Ω/E) A) (m → PadicAlgCl ℓ) :=
  matrixRep (r.comp (decompGroup Gal(Ω/E) A).subtype)

/-- The representation r is good at the place A of Ω: r is trivial on the inertia group of A if ℓ
is a unit at A, and its restriction to the decomposition group of A is crystalline along every
local datum `New.GaloisRep.PadicPlaceEmbedding E A ℓ` (an embedding in Q̄_ℓ inducing A). -/
def IsGoodAt : Prop :=
  -- when `ℓ` is a unit at `A`: trivial on the inertia group
  (A.valuation ℓ = 1 → ∀ s ∈ inertiaGroup Gal(Ω/E) A, r s = 1) ∧
  -- for every local datum at `A`: crystalline
  ∀ [PadicPlaceEmbedding E A ℓ], IsCrystalline (decompRep r A)

/-- r is trivial on the inertia elements in a neighbourhood of 1 if ℓ is a unit at A, and
potentially crystalline along every embedding in Q̄_ℓ inducing A.

This corresponds to the classical condition that the Weil–Deligne representation of r at A is
defined and has zero monodromy operator (Grothendieck, Fontaine, Berger). -/
def IsFiniteTypeAt : Prop :=
  -- when `ℓ` is a unit at `A`: trivial on the elements of inertia near `1`
  (A.valuation ℓ = 1 → ∀ᶠ s : Gal(Ω/E) in nhds 1, s ∈ inertiaGroup Gal(Ω/E) A → r s = 1) ∧
  -- for every local datum at `A`: potentially crystalline
  ∀ [PadicPlaceEmbedding E A ℓ], IsPotentiallyCrystalline (decompRep r A)

/-- Comparison of the Hodge–Tate jumps of `r` at `A` with given multisets `J τ`. For each local
datum at `A` with embedding `e`, each `γ` that agrees with an element `g` of `Gal(ℚ̄_ℓ/ℚ_ℓ)`, and
each integer `u`, the relation `R` holds between two multiplicities. The first is the multiplicity
of `u` in `J` at the embedding `ιℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`. The second is the multiplicity of `u`
as a jump of `r` at `γ`. For `R = (· = ·)` the jumps are exactly `J` (`New.GaloisRep.HasJumpsAt`).
For `R = New.GaloisRep.OccursIn` every member of `J` is a jump. The condition holds vacuously if
there is no local datum at `A`. Here `ιℓ : ℂ ≃+* ℚ̄_ℓ` is the isomorphism fixed by `New.PadicIso ℓ`,
and `New.Period.jump` is the dimension of the space of Hodge–Tate maps of weight `u`. -/
def JumpsRelAt : Prop :=
  -- for every local datum at `A`, and for every `γ` induced by an element `g` of `Gp ℓ`
  ∀ ⦃L : PadicPlaceEmbedding E A ℓ⦄ ⦃γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]⦄ ⦃g : Gp ℓ⦄,
    (∀ x : PadicAlgCl ℓ, γ x = ↑(g x)) →
    -- the multiplicity of `u` in `J` at the complex embedding given by `g⁻¹ ∘ e` is related to
    -- its multiplicity as a jump at `γ`
    ∀ u : ℤ, R ((J (RingHom.comp ιℓ.symm
        (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E Ω)) : E →+* PadicAlgCl ℓ))).count u)
      (jump (decompRep r A) γ u)

/-- For each local datum at `A` with embedding `e` and each `g` in `Gal(ℚ̄_ℓ/ℚ_ℓ)`, the Hodge–Tate
jumps of `r` at `g`, with multiplicity, are `J` at the embedding `ιℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`. -/
abbrev HasJumpsAt : Prop := JumpsRelAt r A Eq J

end New.GaloisRep
