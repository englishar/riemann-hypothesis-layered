module

import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.FieldTheory.Galois.IsometricAction
public import TauCeti.NumberTheory.Padics.RingHoms
public import Galois.Proof.Lib.PadicHodge.Crystalline.HodgeTateJumps
public import Strip.Lib.ClassField.Cohomology.ShapiroCorestriction
public import Strip.Lib.ClassField.Places.DecompositionCyclotomic
public import Galois.Proof.Lib.General.Algebra.FittingIdealsAndLengths
import Strip.Lib.ClassField.Cohomology.KummerCyclicClasses
import Strip.Lib.ClassField.Places.DecompositionCompletion
import Strip.Lib.General.Measure.HaarModulus
import Galois.Proof.Lib.PadicHodge.Crystalline.FixedRatios
import Galois.Proof.Lib.PadicHodge.Crystalline.HodgeTateForms
public import Galois.Proof.Lib.ClassField.Cohomology.KummerCyclicClasses
public import Galois.Proof.Lib.ClassField.Cohomology.ContinuousCocycles
public import Galois.Proof.Lib.ClassField.Places.DecompositionCyclotomic
public import Galois.Interface.Lib.ClassField.Places.GaloisDefs
public import Galois.Proof.Lib.ClassField.Cohomology.ShapiroCorestriction
public import Galois.Proof.Lib.PadicHodge.BlochKato
public import Galois.Derivation.Boundary.CrystallineRank

/-!
# Consequences of the Bloch–Kato rank, under the classical input

Copies of `New.Period.crysCocycles.fg`, `New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`
and `New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp` that take the rank formula as the classical
input `[Fact New.Classical.CrystallineCocycleRank]` (box 3 of the Galois re-cut) instead of the library
proof `New.Period.crysCocycles.finrank_eq`. The originals stay in `BlochKato`, where the proof of
box 2b (crystalline local duality) uses them.
-/

-- The classical inputs of the Galois re-cut enter as `[Fact _]` instances on closed propositions.
set_option linter.concreteInstances false

@[expose] public section

noncomputable section

namespace New.Period

open Function Module IsScalarTower Submodule Multiset Bmax crysCocycles Algebra IsFractionRing
  LinearMap QuotientAddGroup NeZero algebraMap PadicInt Matrix
variable {p : ℕ} [ThePrime p]
  {Γ R T T' : Type} [Group Γ] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup T] [Module R T]
  [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [𝒥 : OverGp Γ p]
  {ρ : Representation R Γ T} [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]

/-- If j: Γ → G_p is a homomorphism with open image and the R[Γ]-module T is finite free over
Z_p and potentially crystalline, then the R-module Z_f(T) of crystalline cocycles is
finitely generated. -/
lemma crysCocycles.fg_of_classical [Fact New.Classical.CrystallineCocycleRank] (h : IsPotentiallyCrystalline ρ) : Module.Finite R (crysCocycles ρ) := by
  obtain ⟨J, -, hJ⟩ := IsPotentiallyCrystalline.exists_hasJumps (ρ := overZp ρ) h (ofId ℤ_[p] ℂ_[p])
  exact (New.Classical.crysCocycles_finrank_eq h hJ).1.of_restrictScalars_finite ℤ_[p] R (crysCocycles ρ)

/-- If `ρ` is potentially crystalline and all Hodge–Tate jumps of `ρ` (read over ℤ_p) are positive,
a crystalline cocycle `c` is torsion modulo coboundaries: there are `t ≠ 0` in ℤ_p and `x` in `T`
with `ρ g x - x = t • c g` for all `g`. -/
lemma IsPotentiallyCrystalline.exists_coboundary_eq_smul_of_classical [Fact New.Classical.CrystallineCocycleRank] (h : IsPotentiallyCrystalline ρ)
    (h_pos : ∀ u : ℤ, jump (overZp ρ) (ofId ℤ_[p] ℂ_[p]) u ≠ 0 → 0 < u) {c : Γ → T}
    (hc : c ∈ crysCocycles ρ) :
    ∃ t ≠ (0 : ℤ_[p]), ∃ x : T, (fun g : Γ ↦ ρ g x - x) = t • c := by
  -- There are no negative jumps, so `crysCocycles ρ` has the rank of `T`. The coboundary map `d` is
  -- injective, so its image has the same rank and the quotient is torsion.
  change IsPotentiallyCrystalline (overZp ρ) at h
  obtain ⟨J, -, hJ⟩ := h.exists_hasJumps (ofId ℤ_[p] ℂ_[p])
  obtain ⟨h_fin, h_rank⟩ := New.Classical.crysCocycles_finrank_eq h hJ
  have h_nonneg : J.countP (· < 0) = 0 := by simp_all [HasJumps, countP_eq_zero, le_of_lt]
  let d : T →ₗ[ℤ_[p]] crysCocycles (overZp ρ) :=
    (coboundaryMap (overZp ρ)).codRestrict _ coboundary_mem
  have hd : Function.Injective d := by
    refine (injective_iff_map_eq_zero d).2 fun x hx ↦ ?_
    by_contra hx_ne
    -- A nonzero invariant `x` embeds the trivial representation: its jump `0` violates `h_pos`.
    have h_jump : ∃ _ : Unit, jump (overZp ρ) (ofId ℤ_[p] ℂ_[p]) 0 ≠ 0 :=
      exists_jump_of_jointly_injective (fun _ ↦ h) (ρ := 1) (γ := ofId ..) (u := 0)
        (fun () ↦ toSpanSingleton _ _ x) ?_ ?_ ?_
    · exact h_jump.elim fun _ h_jump_zero ↦ (h_pos 0 h_jump_zero).false
    · -- `x` is invariant, so `a ↦ a • x` is equivariant from the trivial representation
      intro () g a
      have hx_fix : overZp ρ g x = x := sub_eq_zero.mp (congrFun (congrArg Subtype.val hx) g)
      change a • x = overZp ρ g (a • x)
      rw [map_smul, hx_fix]
    · -- `T` is torsion free and `x ≠ 0`
      exact fun a ha ↦ (smul_eq_zero.mp (ha ())).resolve_right hx_ne
    · -- the trivial representation has the jump `0`
      simp [hasJumps_of_cyclotomicGp_zpow 0 ..]
  have h_quot : finrank ℤ_[p] (crysCocycles (overZp ρ) ⧸ d.range) = 0 := by
    simp [finrank_quotient, finrank_range_of_inj hd, h_rank, h_nonneg]
  -- The quotient by the image of `d` has rank `0`, so the class of `c` is torsion.
  have h_torsion : ∃ t ≠ (0 : ℤ_[p]), t • d.range.mkQ ⟨c, hc⟩ = 0 :=
    finrank_eq_zero_iff.1 h_quot (d.range.mkQ ⟨c, hc⟩)
  simpa [← Quotient.mk_smul, Subtype.ext_iff] using! h_torsion

/-- Let `x ∈ Ainf` and `y ∈ Bmax` with `p ^ n y - x` equal to a `p`-adic number `r`, and let
`g ∈ Gp p` move `y` by `t ∈ ℤ_[p]`. Then `g` moves `x` by `p ^ n t`, in `Ainf`. -/
private lemma coe_pow_mul_add_eq_smul {g : Gp p} {t : ℤ_[p]} {n : ℕ} {x : Ainf} {y : Bmax}
    {r : ℚ_[p]} (hr : (r : Bmax) = p ^ n * y - x)
    (hy : algebraMap ℤ_[p] Bmax t + y = g • y) :
    ↑(p ^ n * t) + x = g • x := by
  refine (algebraMap.coe_inj ..).1 (injective_BPlus_Bmax ?_)
  have h_r_fixed : g • (p ^ n * y - x : Bmax) = p ^ n * y - x := by
    rw [← hr, smul_algebraMap]
  have hp_fix : g • ((p : Bmax) ^ n) = (p : Bmax) ^ n := by
    rw [← map_natCast (algebraMap ℚ_[p] Bmax), ← map_pow, smul_algebraMap]
  rw [smul_sub, smul_mul', hp_fix, ← hy, mul_add] at h_r_fixed
  have h_eq : p ^ n * algebraMap ℤ_[p] Bmax t + (x : Bmax) = g • (x : Bmax) := by
    rw [add_sub_right_comm, add_comm] at h_r_fixed
    exact eq_of_sub_eq_zero (by
      rw [← sub_eq_zero] at h_r_fixed
      convert h_r_fixed using 1
      abel)
  change algebraMap BPlus Bmax (algebraMap Ainf BPlus (↑(p ^ n * t) + x)) =
    algebraMap BPlus Bmax (algebraMap Ainf BPlus (g • x))
  have h_sx : algebraMap Ainf Bmax (g • x) = g • algebraMap Ainf Bmax x :=
    (smul_algebraMap_eq_algebraMap_smul g x).symm
  rw [← IsScalarTower.algebraMap_apply Ainf BPlus Bmax,
    ← IsScalarTower.algebraMap_apply Ainf BPlus Bmax, _root_.map_add,
    ← IsScalarTower.algebraMap_apply ℤ_[p] Ainf Bmax, map_mul, map_pow, map_natCast, h_sx]
  exact h_eq

/-- Let Γ act on T, finite free over ℤ_p, through χ^(−a) with a ≥ 0, where χ is the cyclotomic
character of Γ. A crystalline cocycle vanishes at every s with ρ(s) = 1, provided that, when a = 0,
j(s) = `toGp s` lies in inertia (`IsWeilPair (toGp s) 0`).

This is a consequence, on cocycles, of the Bloch–Kato computation of H¹_f of Tate twists. -/
lemma crysCocycles.apply_eq_zero_of_cyclotomicGp_of_classical [Fact New.Classical.CrystallineCocycleRank] {a : ℕ}
    (h_twist : ∀ (g : Γ) (x : T), ρ g x = (χ g ^ (-a : ℤ)).val • x) {c : Γ → T}
    (hc : c ∈ crysCocycles ρ) {s : Γ} (hρs : ρ s = 1)
    (hs_mem_inertia : a = 0 → IsWeilPair (toGp s) 0) :
    c s = 0 := by
  rcases a with _ | a
  · -- Trivial action: test against a linear form `l`; then `l (c g) = g y - y` for a period `y`.
    refine (forall_dual_apply_eq_zero_iff ℤ_[p] _).1 fun l ↦ ?_
    have h_l_equivariant (g : Γ) (x : T) :
        l (ρ g x) = Representation.trivial ℤ_[p] Γ ℤ_[p] g (l x) := by simp [h_twist]
    obtain ⟨y, hy⟩ : ∃ y : Bmax, ∀ g : Γ, algebraMap ℤ_[p] _ (l (c g)) + y = toGp g • y := by
      simpa [reindex_equiv (TensorProduct.rid ..).symm, tensorAction, crysCocycles,
        ← (TensorProduct.rid ..).apply_eq_iff_eq, Algebra.smul_def, eq_sub_iff_add_eq] using
        comp_mem hc (σ := .trivial ℤ_[p] ..) l h_l_equivariant
    -- `φ y - y` is invariant, so `p ^ n` times it is a Witt vector `w` over the field with `p ^ f`
    -- elements, and `w = φ x - x` has a solution `x` in `Ainf`.
    have h_inv (g : Γ) : toGp g • (frobEnd y - y) = frobEnd y - y := by
      simp [← hy, smul_sub, frobEnd_algebraMap_padicInt]
    obtain ⟨f, n, w, hw⟩ := exists_witt_ratio (a := frobEnd y - y) (ne 1)
      (nhds_one_le_map_nearOne Γ (by simp [h_inv]))
    obtain ⟨x, hx⟩ := Ainf.exists_frobEnd_sub_xi_pow_mul_eq 0 w
    -- `y` is invariant modulo `BdRPlus`, so `y = z + b` with `z` in `BdRPlus` and `b` algebraic.
    obtain ⟨b, z, hz⟩ : ∃ (b : PadicAlgCl p) (z : BdRPlus), (y : BdR) = z + b := by
      obtain ⟨b, z, hz⟩ := BdR.exists_sub_mem_of_smul_sub_mem Γ 1 (x := y) fun g ↦
        ⟨l (c g), by simp [← hy, ← IsScalarTower.algebraMap_apply]⟩
      exact ⟨b, z, eq_add_of_sub_eq (by simpa [eq_comm, Algebra.smul_def] using hz)⟩
    -- Thus `p ^ n * y - x` is fixed by `φ` and lies in `BdRPlus`: it is a `p`-adic number `r`.
    have h_phi : frobEnd (p ^ n * y - x : Bmax) = p ^ n * y - x := by
      have hx' : algebraMap Ainf Bmax (frobEnd x) - algebraMap Ainf Bmax x =
          p ^ n * frobEnd y - p ^ n * y := by
        have h1 : (frobEnd x - x : Ainf) = w := by rwa [pow_zero, one_mul] at hx
        calc algebraMap Ainf Bmax (frobEnd x) - algebraMap Ainf Bmax x
            = algebraMap Ainf Bmax (frobEnd x - x) := (map_sub ..).symm
          _ = algebraMap Ainf Bmax w := congrArg (algebraMap Ainf Bmax) h1
          _ = p ^ n * (frobEnd y - y) := by rw [← mul_one (algebraMap Ainf Bmax w), ← hw]
          _ = p ^ n * frobEnd y - p ^ n * y := mul_sub ..
      have h_fx : frobEnd (x : Bmax) = algebraMap Ainf Bmax (frobEnd x) :=
        frobEnd_algebraMap x
      rw [map_sub, map_mul, map_pow, map_natCast, h_fx, sub_eq_sub_iff_sub_eq_sub]
      exact hx'.symm
    obtain ⟨r, hr⟩ : ∃ r : ℚ_[p], (r : Bmax) = p ^ n * y - x :=
      exists_padic_eq_of_frobEnd_fixed h_phi (x := p ^ n * (z + b) - x) <| by
        change algebraMap Bmax BdR (p ^ n * y - algebraMap Ainf Bmax x) =
          algebraMap BdRPlus BdR (p ^ n * (z + algebraMap (PadicAlgCl p) BdRPlus b) -
            algebraMap Ainf BdRPlus x)
        rw [map_sub, map_mul, map_pow, map_natCast, map_sub, map_mul, map_pow, map_natCast,
          _root_.map_add, ← IsScalarTower.algebraMap_apply Ainf Bmax BdR,
          ← IsScalarTower.algebraMap_apply Ainf BdRPlus BdR,
          ← IsScalarTower.algebraMap_apply (PadicAlgCl p) BdRPlus BdR]
        exact congrArg (fun t : BdR ↦ (p : BdR) ^ n * t - algebraMap Ainf BdR x) hz
    -- As `toGp s` fixes `r`, it moves `x` by `p ^ n * l (c s)`, in `Bmax` and so in `Ainf`.
    have h_move : ↑(p ^ n * l (c s)) + x = toGp s • x := coe_pow_mul_add_eq_smul hr (hy s)
    -- Inertia acts trivially after reduction to the Witt vectors of the residue field.
    have h_residue : toWittResidue (↑(p ^ n * l (c s)) + x) = toWittResidue x :=
      (congrArg _ h_move).trans (toWittResidue_smul_of_isFrob (hs_mem_inertia rfl) x)
    simpa [-map_mul, ne] using h_residue
  · -- Every jump equals `a + 1 > 0`, so some `t • c` is a coboundary, which vanishes at `s`.
    have h_pos : ∀ u : ℤ, jump (overZp ρ) (ofId ℤ_[p] ℂ_[p]) u ≠ 0 → 0 < u := by
      simp [mem_replicate, hasJumps_of_cyclotomicGp_zpow (ρ := overZp ρ) _ h_twist _]
    obtain ⟨t, ht, x, hx⟩ := IsPotentiallyCrystalline.exists_coboundary_eq_smul_of_classical
      (isAdmissible_of_cyclotomicGp_zpow _ h_twist) h_pos hc
    simpa [hρs, ht] using (congrFun hx s).symm


end New.Period

end
