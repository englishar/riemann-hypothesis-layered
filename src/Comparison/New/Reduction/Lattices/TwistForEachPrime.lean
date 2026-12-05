module

import Mathlib.RingTheory.PiTensorProduct
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Normed.Ring.Ultra
public import Comparison.Lib.General.LinearAlgebra.GramDeterminant
public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import Comparison.New.Reduction.Lattices.Heights
public import Comparison.Lib.ClassField.Places.ComplexToCp
import Comparison.Lib.General.LinearAlgebra.FischerInequality
public import Comparison.New.Reduction.Lattices.TwistedLattice
public import Comparison.Lib.General.LinearAlgebra.GramDeterminantComp

/-! # A twist for each prime

The comparison theorem for twisted lattices, `New.TwistedLattice.covolume_add_index_nonneg`: sizes
are read through the untwisted map, valuations at each prime through a twist chosen for that prime.
The second half of `Comparison.New.Reduction.Lattices.TwistedLattice` (see there for the
overview). It was split off in the layered refactor (stage 3), when it belonged to `Twist`. -/

@[expose] public section

noncomputable section

open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder
open New

namespace TauCeti.PrimePadicIso

-- These extensions belong to this project. They use Tau Ceti’s namespace so that
-- `ι.bar`, `ι.place` and `ι.valuationSubring` can use dot notation.
variable (ι : PrimePadicIso)

/-- Let `ι` consist of a prime `l` and an isomorphism `ℂ ≃ ℚ̄_l`, and let
`𝒪_ι = ι.valuationSubring` be the ring of complex numbers `x` with `‖ι x‖ ≤ 1`. If `u` carries `y`
into `M` with loss `a` and `u'` carries `y'` into `M` with loss `a'`, then the block diagonal matrix
with blocks `u` and `u'` carries the union of the two families into `M` with loss `a + a'`. -/
lemma Carries.fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ι.valuationSubring W]
    {M : Submodule ι.valuationSubring W} {u : Matrix S S ι.valuationSubring}
    {u' : Matrix S' S' ι.valuationSubring}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : ι.Carries u y M a) (hu' : ι.Carries u' y' M a') :
    ι.Carries (fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') := by
  constructor
  · rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast ι.fact_prime.out.pos),
      MulMemClass.coe_mul, map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using hu'.sum_smul_mem i

end TauCeti.PrimePadicIso

namespace New

namespace TwistedLattice

section Index

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

variable {L}

lemma IndexLe.mono {y : S → V} {δ δ' : ℝ} (hy : L.IndexLe y δ) (hδ : δ ≤ δ') : L.IndexLe y δ' := by
  obtain ⟨e, he_nonneg, he_sum, hu⟩ := hy
  exact ⟨e, he_nonneg, fun U hU ↦ (he_sum U hU).trans hδ, hu⟩

/-- Let `L` be a twisted lattice on `V`. The index does not depend on the numbering of the family:
if `y ∘ f` has index at most `δ` for a bijection `f`, then so has `y`. -/
lemma IndexLe.of_comp_equiv {y : S → V} {δ : ℝ} (f : S' ≃ S) (hy : L.IndexLe (y ∘ f) δ) :
    L.IndexLe y δ := by
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_carries ι
  refine ⟨u.submatrix f.symm f.symm, by simpa using hu.le_norm_det, fun i ↦ ?_⟩
  simpa [← f.sum_comp] using hu.sum_smul_mem (f.symm i)

/-- Let `L` be a twisted lattice on `V`. If two families have index at most `δ` and `δ'`, then their
union `Sum.elim y y'` has index at most `δ + δ'`. -/
lemma IndexLe.sumElim {y : S → V} {y' : S' → V} {δ δ' : ℝ} (hy : L.IndexLe y δ)
    (hy' : L.IndexLe y' δ') : L.IndexLe (Sum.elim y y') (δ + δ') := by
  -- Add the numbers `δ_l` and put the two matrices in diagonal blocks.
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  obtain ⟨e', he'_nonneg, he'_sum, h_carries'⟩ := hy'
  refine ⟨e + e', fun l ↦ add_nonneg (he_nonneg l) (he'_nonneg l), fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · simpa [add_mul, sum_add_distrib] using add_le_add (he_sum U hU) (he'_sum U hU)
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries' ι
    exact ⟨fromBlocks u 0 0 u', hu.fromBlocks hu'⟩

/-- Let `t` be a finite set of indices, and suppose that for each `s ∈ t` every finite family in the
set `A s ⊆ V` has index at most `δ`. Then a finite family `y` with all its members in the union of
these sets has index at most `#t δ`. -/
lemma indexLe_card_mul {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) → L.IndexLe z δ)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.IndexLe y (#t * δ) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    exact ⟨0, fun _ ↦ le_rfl, by simp, fun ι ↦ ⟨1, by simp, isEmptyElim⟩⟩
  | cons s t hs ih =>
    -- Split the family into the members of `A s` and the rest.
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have h_mem : L.IndexLe (fun i : {i : S // p i} ↦ y i) δ :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.IndexLe (fun i : {i : S // ¬p i} ↦ y i) (#t * δ) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, p] using hy i
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p)]
    exact h_mem.sumElim h_rest

end Index

section Twist

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  (L : TwistedLattice V T)

/-- The number `Z(ξ) = det (Θ_ξ* Θ_ξ)`, the Gram determinant of the images of an orthonormal basis
of `V`. -/
def volume (ξ : T) : ℂ := (L.lift ξ).normDet ^ 2

variable {L}

lemma volume_ne_zero {ξ : T} (h_inj : Function.Injective (L.lift ξ)) : L.volume ξ ≠ 0 := by
  simp [volume, LinearMap.normDet_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.2 h_inj]

/-- Height of the forward volume ratio for a completed basis. Suppose the completed family
`y, z` has log squared covolume at most `a` at every complex conjugate. An index bound `δ`
for `y` and a common clearing scalar for the `n'` added vectors give the finite-place cost
`2 δ + n' b_denom`. The lift maps may be noninjective. -/
lemma heightLe_volume_div {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {a δ b_denom : ℝ} (ha : L.CovolumeLe (Sum.elim y z) a) (hδ : L.IndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ ι i, γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ ι i, γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar)
    (hγ : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) b_denom) :
    HeightLe (fun ι ↦ L.volume (θ ι) / L.volume 1) (a + (2 * δ + n' * b_denom)) := by
  let G (ξ : T) := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have hG (ξ : T) : G ξ = L.volume ξ * (gram ℂ (Sum.elim y z)).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_inv : HeightLe (fun _ ↦ (G 1)⁻¹) a := .inv_const ha.norm_map_det_gram_le
  have h_fin : HeightLe (fun ι ↦ ((‖γ ι‖ : ℂ) ^ 2) ^ n' * G (θ ι)) (2 * δ) :=
    heightLe_pow_mul_det_gram hδ hθ hz_int hz_conj
  -- The common basis determinant and the powers of the clearing scalar cancel in the ratio.
  convert h_inv.mul (h_fin.mul (hγ.pow n')) using 1
  funext ι
  have h_norm : (‖γ ι‖ : ℂ) ≠ 0 := by simpa using hγ_ne ι
  simp [hG, field]
  exact (mul_div_mul_right _ _ (det_gram_ne_zero_iff_linearIndependent.2 h_indep)).symm

/-- **A twist for each prime.** Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`.
Let `y_1, …, y_n, z_1, …, z_n'` be a basis of `V`, and let `ξ_ι = θ ι` be allowed at the prime of
`ι`. Only the untwisted map must be injective, and only the selected volumes `Z(ξ_ι)` must be
nonzero. Write `ῑ = ι.bar`. Suppose that
* `y` has covolume at most `c` and index at most `δ`;
* `γ_ι ≠ 0`, and `γ_ι Θ_{ξ_ι} z_i` is integral at both `ι` and `ῑ`;
* `⟨σ Θ₁ z_i, σ Θ₁ z_i⟩ ≤ exp b_short` for all automorphisms `σ` of `ℂ`;
* the families `|γ_ι| ^ (-2)` and `Z(1) / Z(ξ_ι)` have height at most `b_denom` and `b_volume`
  respectively.

Then `c + 2 δ + n' (b_short + b_denom) + b_volume ≥ 0`. -/
theorem covolume_add_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) b_denom)
    (hZ : HeightLe (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) b_volume) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  have h_forward := heightLe_volume_div h_indep h_card hθ
    (hc.sumElim (covolumeLe_of_normSqAt_le hz_short)) hδ hγ_ne hz_int hz_conj hγ
  -- The forward and inverse ratios use the same twist at each place, so their product is one.
  have h_one : HeightLe 1 ((c + n' * b_short) + (2 * δ + n' * b_denom) + b_volume) := by
    convert h_forward.mul hZ using 1
    funext ι
    simp [field, volume_ne_zero h_inj, h_volume_ne ι]
  linarith [h_one.nonneg_of_one]

end Twist

end TwistedLattice

end New

end
