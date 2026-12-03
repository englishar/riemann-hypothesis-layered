module

import Mathlib.Topology.Sheaves.Presheaf
public import Strip.Lib.Weil.Construction.ProductsAndTransport
public import Strip.Lib.Weil.Construction.VacuumProjections
import Strip.Lib.General.Measure.HaarNormalisation
public import Strip.Lib.Weil.MixedModel.NamedData

/-! # `Strip.Lib.Weil.MixedModel.NamedData`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Weil.MixedModel.NamedData`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.MixedModel.NamedData` for the overview. -/

@[expose] public section

noncomputable section

/-! ## The Weil action on names and names over disjoint sets of places -/

namespace New.Space

open Matrix Gf stdLattice Finset

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)} (hS : S.IsConjDisjoint) (V : Space E n s)
  {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat (n := n) S Ψ]

/-- Let S, T be disjoint sets of finite places with S ∪ T disjoint from its conjugate, let Ψ be
Schwartz–Bruhat above S and Ψ′ above T, and let f ∈ 𝒮(V). Then `V.schrodingerOp (S ∪ T) (Ψ * Ψ')`
f = `V.schrodingerOp S Ψ` (`V.schrodingerOp T Ψ'` f). Here `schrodingerOp S Ψ` is the operator Ψ⊗ on
𝒮(V) given by the combination ∑ c_y ϱ(αy₊) P^S (`heisenbergCombination`) for coefficients c whose
matching function `schrodingerCombination S c` equals Ψ. -/
lemma schrodingerOp_union {Ψ' : (n → 𝔸f E) → ℂ} {T : Set (FinPlace E)}
    (h_half : (S ∪ T).IsConjDisjoint) (h_disj : Disjoint S T) [hΨ' : IsSchwartzBruhat T Ψ']
    (f : 𝒮 V) :
    V.schrodingerOp (S ∪ T) (Ψ * Ψ') f = V.schrodingerOp S Ψ (V.schrodingerOp T Ψ' f) := by
  obtain ⟨hS, hT⟩ : S.IsConjDisjoint ∧ T.IsConjDisjoint := by simp_all [Set.IsConjDisjoint]
  -- Write each function as a combination of translates of its box function.
  obtain ⟨c, rfl⟩ := mem_range_schrodingerCombination hS hΨ
  obtain ⟨c', rfl⟩ := mem_range_schrodingerCombination hT hΨ'
  -- Both sides are bilinear in the coefficients, so it suffices to take one translate of each box.
  have h_term (z y : n → 𝔸f E) :
      V.schrodingerOp (S ∪ T)
          (schrodingerAct S z (boxIndicator n S) * schrodingerAct T y (boxIndicator n T)) f =
        V.schrodingerOp S (schrodingerAct S z (boxIndicator n S))
          (V.schrodingerOp T (schrodingerAct T y (boxIndicator n T)) f) := by
    -- The product is the box function of `S ∪ T` translated by the part of `y` above `T ∪ T̄` and
    -- then by that of `z` above `S ∪ S̄`; the sets `S`, `S̄`, `T`, `T̄` are pairwise disjoint.
    have h_prod :
        schrodingerAct S z (boxIndicator n S) * schrodingerAct T y (boxIndicator n T) =
          schrodingerAct (S ∪ T) (idem S.conjClosure • z)
            (schrodingerAct (S ∪ T) (idem T.conjClosure • y) (boxIndicator n (S ∪ T))) := by
      ext x
      simp_all [schrodingerAct, ← ite_and, Set.disjoint_left, Finsupp.sum.eq_1]
      -- One goal for the box and one for each of the two phases.
      congr! 3 <;> simp [mem_integralBox, idem_mul_mem_Ô, DFunLike.ext_iff, idem_apply] <;> grind
    -- The translation by the part of `y` vanishes above `S ∪ S̄`, so it commutes with `projOn S`.
    have h_off : ∀ i, ∀ w ∈ S.conjClosure, (finVec (idem T.conjClosure • y) i).2 w = 0 := by
      simp_all [Set.disjoint_left, finVec, Finsupp.sum.eq_1, idem_apply]
      grind [star_star]
    have h_idem (U : Set (FinPlace E)) (hU : U ⊆ S ∪ T) :
        idem (S ∪ T).conjClosure * idem U.conjClosure = idem U.conjClosure := by
      have h_subset : U.conjClosure ⊆ (S ∪ T).conjClosure :=
        Set.union_subset_union hU (Set.preimage_mono hU)
      rw [idem_mul_idem, Set.inter_eq_right.2 h_subset]
    rw [h_prod, ← rho_schrodingerOp h_half, schrodingerOp_schrodingerAct_boxIndicator h_half,
      schrodingerOp_schrodingerAct_boxIndicator hT, schrodingerOp_schrodingerAct_boxIndicator hS]
    simp [projOn_union, projOn_rho _ h_off, smul_smul, h_idem]
  simp [sum_mul, mul_sum, Finsupp.sum.eq_1, h_term]

end New.Space

end
