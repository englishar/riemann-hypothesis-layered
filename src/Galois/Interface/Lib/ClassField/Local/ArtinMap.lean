module

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import Strip.Lib.Adelic.Adeles.IdeleModulus
public import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
public import Strip.Lib.ClassField.Places.DecompositionCompletion
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.ClassField.Local.InvariantMap
import Strip.Lib.ClassField.Places.LocalFields
import TauCeti.NumberTheory.Padics.Cardinality
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Topology.Algebra.Nonarchimedean.Completion
import TauCeti.RingTheory.Huber.Pair
import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import TauCeti.RingTheory.WittVector.Cyclotomic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Strip.Lib.ClassField.Local.ArtinMap
public import Galois.Interface.Lib.ClassField.Places.TameInertia

/-! # `Strip.Lib.ClassField.Local.ArtinMap`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.ClassField.Local.ArtinMap`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.Local.ArtinMap` for the overview. -/

@[expose] public section

noncomputable section

/-!
## The global Artin map and algebraic Hecke characters

* `New.star_locIdele`: complex conjugation of a CM field carries an idele with one component at `v`
  to the idele with the conjugate component at the conjugate place.
-/

namespace New

variable (Γ K : Type) [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]

/-- The character of the finite ideles of an algebraic Hecke character `θ = (χ, n)`: the map `χ`. -/
abbrev AlgHeckeChar.character {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (𝔸f K)ˣ →* ℂˣ :=
  θ.val.1

/-- The infinity type of an algebraic Hecke character `θ = (χ, n)`: the integer `n σ` for each
embedding `σ : K → ℂ`, with `χ x = ∏ σ, σ x ^ (-n σ)` for `x` in `Kˣ`. -/
abbrev AlgHeckeChar.infinityType {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) :
    (K →+* ℂ) → ℤ :=
  θ.val.2.toAdd

end New

namespace New

open Filter WithZero Units Module LinearMap Subgroup Cohomology DFunLike QZChar
  IsProGalois Valued
open scoped Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

/-- The union of all inertia groups in the Galois group of Ω over K at places of Ω above the
places in S. -/
def inertiaAbove (S : Set (FinPlace K)) : Set Gal(Ω/K) :=
  {g : Gal(Ω/K) | ∃ v ∈ S, ∃ A : ClosurePlace, IsPlaceOver A v ∧ g ∈ inertiaGroup Gal(Ω/K) A}

end

namespace IsPlaceOver

open Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w)

include h

/-- A tame generator exists: if `A` lies over `w`, some `γ` in the inertia group of `A` has the
following property for every `n` that is a unit at `A` (prime to the residue characteristic): there
are a uniformiser `π` of `K` and `y` with `y ^ n = π` such that `γ • y / y` is a primitive `n`-th
root of unity.

This is the existence of tame generators of inertia (Serre, Local Fields, IV §2), for one generator
at a place of a number field; the uniformiser may depend on `n` and the primitive root of unity is
not prescribed. -/
lemma exists_tameGenerator :
    ∃ γ : inertiaGroup Gal(Ω/K) A, ∀ n : ℕ, A.valuation n = 1 → ∃ π : Kˣ, ∃ y : Ω,
      IsUniformizer A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n := by
  -- Fix a uniformiser `π` and, for each `n` prime to `w`, a root `y n ^ n = π`. The condition that
  -- `g • y n / y n` be a primitive `n`-th root of unity is closed and inertia is compact, so it
  -- is enough to meet finitely many conditions; one element for the product of the `n` does this.
  obtain ⟨π, hπ_val, hπ_unif⟩ := h.exists_uniformizer Gal(Ω/K)
  -- The exponents `n` that are units at `A`.
  let I : Type := {n : ℕ // A.valuation n = 1}
  have h_pos (n : I) : 0 < n.val := Nat.pos_of_ne_zero fun hn ↦ by simpa [hn] using n.property
  choose y hy using fun n : I ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω π) (h_pos n)
  have hy_ne (n : I) : y n ≠ 0 := (ne_zero_of_tame_root n.property (hy n)).1
  let good (n : I) : Set Gal(Ω/K) := {g | IsPrimitiveRoot (g • y n / y n) n}
  have h_closed (n : I) : IsClosed (good n) :=
    isClosed_setOf_smul (y n) fun z ↦ IsPrimitiveRoot (z / y n) n.val
  have h_finite (T : Finset I) : (↑(inertiaGroup Gal(Ω/K) A) ∩ ⋂ n ∈ T, good n).Nonempty := by
    let N : I := ⟨∏ n ∈ T, n.val, by
      rw [Nat.cast_prod, map_prod, T.prod_eq_one fun n _ ↦ n.property]⟩
    have hN_ne : NeZero N.val := ⟨(h_pos N).ne'⟩
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := HasEnoughRootsOfUnity.prim
    -- Inertia permutes the `N`-th roots of `π` transitively.
    obtain ⟨s, hs, hs_root⟩ : ∃ s ∈ inertiaGroup (decompGroup Gal(Ω/K) A) A, s • y N = ζ * y N :=
      (h.isLocalGalois_decompGroup _).exists_inertia_smul_eq_of_pow_eq hπ_unif (h_pos N) (hy N)
        (by rw [mul_pow, hζ.pow_eq_one, one_mul])
    refine ⟨s, hs, Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
    -- With `N = k n`, `y N ^ k` is another `n`-th root of `π`, and `s` multiplies both by `ζ ^ k`.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, N.val = k * n.val :=
      exists_eq_mul_left_of_dvd (T.dvd_prod_of_mem _ hn)
    have h_move : s • y n = s • y N ^ k / y N ^ k * y n :=
      smul_root_eq_ratio_mul hs n.property (by rw [← pow_mul, ← hk, hy]) (hy n)
    have h_ratio : s • y n / y n = ζ ^ k := by simp [h_move, hs_root, mul_pow, hy_ne]
    change IsPrimitiveRoot (s • y n / y n) n.val
    simpa only [h_ratio] using hζ.pow (h_pos N) hk
  obtain ⟨g, hg, hgood⟩ :=
    isClosed_inertiaGroup.isCompact.inter_iInter_nonempty good h_closed h_finite
  exact ⟨⟨g, hg⟩, fun n hn ↦ ⟨π, y ⟨n, hn⟩, h.isUniformizer_iff.mpr hπ_val, hy ⟨n, hn⟩,
    Set.mem_iInter.mp hgood ⟨n, hn⟩⟩⟩

/-- A chosen generator of tame inertia at the place `A` above `w`, as an element of the inertia
group. Its defining property is `New.IsPlaceOver.exists_isPrimitiveRoot_tameGenerator_smul_div`. -/
noncomputable def tameGenerator : inertiaGroup Gal(Ω/K) A := h.exists_tameGenerator.choose

end IsPlaceOver

end New

end
