module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.GroupTheory.FiniteAbelian.Duality
import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
public import Strip.Lib.ClassField.Cohomology.TateIndexFormula
import Strip.Lib.ClassField.Places.LocalFields
public import Strip.Lib.ClassField.LocalDuality.KummerFiniteness
public import Galois.Discharge.Lib.ClassField.Cohomology.KummerCyclicClasses

/-! # `Strip.Lib.ClassField.LocalDuality.KummerFiniteness`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.ClassField.LocalDuality.KummerFiniteness`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.ClassField.LocalDuality.KummerFiniteness` for the overview. -/

@[expose] public section

/-!
## Kummer count and finiteness of continuous 1-cocycles

`New.DiscreteUnits` is Ωˣ written additively, `New.unitsModule` the same as a discrete Γ-module, and
`New.Z1` the module of continuous 1-cocycles.
-/

section LocalFiniteness

open Nat Function HasEnoughRootsOfUnity NeZero LinearMap CommGroup Ideal

namespace New.IsLocalGalois

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

/-- Kummer theory. Assume `New.IsLocalGalois Γ k A`: `Ω` is algebraically closed of characteristic
0, `Γ` is the Galois group of `Ω` over `k` and stabilises the valuation subring `A`, and
`O = New.valRingBelow k A = A ∩ k` is a discrete valuation ring with finite residue field (`k` need
not be complete). For `n ≠ 0`, let `c` be the number of continuous 1-cocycles `Γ → Ωˣ` killed by `n`
(those with values in the `n`-th roots of unity). Then (a) `c > 0`, which says that the group is
finite, since `Nat.card` of an infinite type is `0`; (b) `c = n² · #(O / n O)`.

It is proved from Hilbert 90, the multiplicativity of `New.cokerKerIndex` along
`1 → kˣ → Ωˣ → Z¹ → 1`, and `New.cokerKerIndex_local_units` on `kˣ`, not from Tate's local Euler
characteristic formula; it is a variant of Kummer theory; it counts 1-cocycles rather than
cohomology classes with values in the n-th roots of unity. -/
lemma card_kummer_cocycles [hLocal : IsLocalGalois Γ k A] (n : ℕ) [NeZero n] :
    let c := Nat.card (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker
    -- (a)
    0 < c ∧
    -- (b)
    c = n ^ 2 * Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) := by
  -- By Hilbert 90 the sequence `1 → kˣ → Ωˣ → Z¹ → 1` is exact, and the index `#coker / #ker` of
  -- multiplication by `n` is multiplicative in it. On `kˣ`, the group `K` of invariants of `Ωˣ`,
  -- it is `n · #(O / n)`.
  have h_surj : Surjective (unitsModule Γ).coboundary :=
    fun f ↦ (hilbert90_unitsRep f).imp (by aesop)
  let K : Submodule ℤ (DiscreteUnits Ω) := (unitsRep (Γ := Γ) (Ω := Ω)).invariants
  obtain ⟨h_ne, h_units⟩ : cokerKerIndex (n : Module.End ℤ K) ≠ 0 ∧
      cokerKerIndex (n : Module.End ℤ K) =
        n * Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) :=
    cokerKerIndex_local_units hLocal n
      (AddEquiv.ofBijective _ (DiscreteUnits.ofBase_bijective Γ)).symm
  -- The invariants are the kernel of the coboundary map `x ↦ (g ↦ g • x - x)`.
  have h_exact : Exact K.subtype (unitsModule Γ).coboundary := by
    simp [K, Exact, funext_iff, Subtype.ext_iff, sub_eq_zero]
  have h_mul :
      cokerKerIndex (n : Module.End ℤ (DiscreteUnits Ω)) =
        cokerKerIndex (n : Module.End ℤ K) *
          cokerKerIndex (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)) :=
    cokerKerIndex_mul_of_exact K.subtype _ K.subtype_injective h_exact h_surj h_ne
  -- `Ωˣ` is divisible, hence so is its quotient `Z¹`; and `Ωˣ` has `n` elements killed by `n`.
  have h_div : Surjective fun x : DiscreteUnits Ω ↦ n • x := fun x ↦ x.exists_nsmul out
  have h_div' : Surjective fun f : Z1 (unitsModule Γ).ρ ↦ n • f :=
    .of_comp (by simpa [comp_def] using h_surj.comp h_div)
  -- The `n`-torsion of `DiscreteUnits Ω` is `rootsOfUnity n Ω` after unfolding.
  rw [h_units, cokerKerIndex, cokerKerIndex, range_eq_top.mpr h_div, range_eq_top.mpr h_div',
    show Nat.card (LinearMap.ker (n : Module.End ℤ (DiscreteUnits Ω))) = n from
      natCard_rootsOfUnity Ω n] at h_mul
  -- What is left is an equation in `ℚ` for `c`, the number of cocycles killed by `n`.
  replace h_mul : (1 : ℚ) / n = n * Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) *
      (1 / Nat.card (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker) := by
    simpa [Nat.card_unique] using h_mul
  qify
  grind

/-- Let `k` be a local field with absolute Galois group `Γ` (`New.IsLocalGalois Γ k A`) and let
`n ≠ 0`. The continuous 1-cocycles `Γ → Ωˣ` killed by `n` form a finite group. -/
lemma finite_ker_natCast_Z1_unitsModule [IsLocalGalois Γ k A] (n : ℕ) [NeZero n] :
    Finite (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker :=
  Nat.finite_of_card_ne_zero (card_kummer_cocycles n).left.ne'

/-- Assume `New.IsLocalGalois Γ k A`: `Ω` is algebraically closed of characteristic 0, `Γ` is the
Galois group of `Ω` over `k` and stabilises the valuation subring `A`, and
`O = New.valRingBelow k A = A ∩ k` is a discrete valuation ring with finite residue field (`k` need
not be complete). Then for `n ≠ 0`, the number of continuous 1-cocycles `Γ → Ωˣ` killed by `n` is
`n² · #(O / n O)`. -/
lemma card_ker_natCast_Z1_unitsModule [IsLocalGalois Γ k A] (n : ℕ) [NeZero n] :
    Nat.card (n : Module.End ℤ (Z1 (unitsModule Γ).ρ)).ker =
      n ^ 2 * Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) :=
  (card_kummer_cocycles n).right

/-- If `k` is a local field with absolute Galois group `Γ` (`New.IsLocalGalois Γ k A`), then for
every finite discrete `Γ`-module `M` over a commutative ring `R`, the module `Z¹(Γ, M)` of
continuous 1-cocycles is finite.

A case of the finiteness of Galois cohomology of a local field: degree one, in characteristic 0,
stated for continuous 1-cocycles of a finite module rather than for H¹. -/
lemma finite_Z1 [IsLocalGalois Γ k A] ⦃R : Type⦄ [CommRing R] (M : DiscreteModule R Γ)
    [Finite M] : Finite (Z1 M.ρ) := by
  -- Let `U` be an open subgroup acting trivially on `Hom(M, Ωˣ)`. A cocycle `z` is determined by
  -- its values on representatives of `Γ / U` and by the cocycles `f ∘ z` of `U` in `Ωˣ`, for `f`
  -- in `Hom(M, Ωˣ)`. These are killed by `#M`, so Kummer theory over the fixed field of `U`
  -- leaves finitely many of them.
  obtain ⟨⟨U, hU_normal⟩, hU⟩ := exists_openNormalSubgroup_apply_eq M.cartierDual.continuous
  -- On `U` every `f : M →+ DiscreteUnits Ω` is equivariant (`using!`: the action on
  -- `M.cartierDual` in `hU` gives this equation only after unfolding).
  have h_equiv (f : M →+ DiscreteUnits Ω) (u : U.toSubgroup) (x : M) :
      f (M.ρ u x) = unitsRep u.val (f x) := by
    simpa using! congr($(hU _ u.property f) (M.ρ u x)).symm
  -- Over the fixed field of `U` the cocycles killed by `#M` form a finite group.
  let := (of_finite U).isLocalGalois.finite_ker_natCast_Z1_unitsModule (Nat.card M)
  have hz_mul (z : Z1 M.ρ) (g h : Γ) : z.val (g * h) = z.val g + M.ρ g (z.val h) :=
    z.property.right g h
  -- Restrict to `U` and compose with each character of `M`. The resulting cocycles lie in
  -- the finite Kummer kernel, so there is no need to enumerate that kernel.
  let res (z : Z1 M.ρ) (f : M →+ DiscreteUnits Ω) :
      (Nat.card M : Module.End ℤ (Z1 (unitsModule U.toSubgroup).ρ)).ker :=
    ⟨⟨fun u ↦ f (z.val u),
      continuous_of_discreteTopology.comp (z.property.left.comp continuous_subtypeVal),
      fun g g' ↦ by simpa [hz_mul z] using! h_equiv f g _⟩,
      by simp [Subtype.ext_iff, funext_iff, ← map_nsmul]⟩
  refine .of_injective (fun z ↦ (fun q : Γ ⧸ U.toSubgroup ↦ z.val q.out, res z)) fun y z hyz ↦ ?_
  have h_out_eq : (fun q : Γ ⧸ U.1 ↦ y.val q.out) = fun q ↦ z.val q.out := congrArg Prod.fst hyz
  have h_res_eq : res y = res z := congrArg Prod.snd hyz
  ext g
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
  -- Characters with values in `Ωˣ` separate the points of `M`, so `y` and `z` agree on `U`.
  have h_res : y.val u = z.val u := by
    refine (CommGroup.forall_apply_eq_apply_iff (Multiplicative M) (M := Ω)).mp fun f ↦ ?_
    exact congrArg (fun c ↦ c.val.val u) (congrFun h_res_eq f.toAdditiveRight)
  -- On the representative `g * u` of the class of `g`, the two cocycles agree.
  have h_rep : y.val (g : Γ ⧸ U.1).out = z.val (g : Γ ⧸ U.1).out := congrFun h_out_eq g
  simpa [hz_mul y, hz_mul z, hu, h_res] using h_rep

end New.IsLocalGalois

end LocalFiniteness
