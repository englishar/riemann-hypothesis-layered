module

import TauCeti.Analysis.Normed.Module.Bases.Auerbach
public import Strip.Lib.GLn.SchurModule.GramMatrix
import Strip.Lib.GLn.SchurModule.WeylKernel
public import Strip.Lib.General.LinearAlgebra.MatrixNormBounds

/-! # `Strip.Lib.General.LinearAlgebra.MatrixNormBounds`: `Galois.Discharge` part

The `Galois.Discharge`-layer declarations of `Strip.Lib.General.LinearAlgebra.MatrixNormBounds`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.LinearAlgebra.MatrixNormBounds` for the overview. -/

@[expose] public section

namespace New

/-! ## Auerbach's lemma for a compact family of linear forms -/

section Auerbach

open Module Basis

/-- Auerbach's lemma. Let `ℓ a` (`a` in a compact topological space `A`) be linear forms on a
finite-dimensional `K`-space `U` whose only common zero is `0`. Let `φ : K →+* L` map to a normed
field, and let `a ↦ φ (ℓ a v)` be continuous for every `v`. Then there are indices `S k` and a
basis `z` such that the coordinates of `z` are the forms `ℓ (S k)` and `‖φ (ℓ a (z k))‖ ≤ 1` for
all `a`, `k`. The result depends on the basis `b` only through its index type `ι`. The topology
`topA` of `A` is implicit: it is found from the continuity hypothesis. -/
lemma exists_auerbach {K U A L ι : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] {topA : TopologicalSpace A} [CompactSpace A] [NormedField L]
    (b : Basis ι K U) (ℓ : A → Dual K U) (h_sep : ∀ v : U, (∀ a : A, ℓ a v = 0) → v = 0)
    (φ : K →+* L) (hℓ_cont : ∀ v : U, Continuous fun a : A ↦ φ (ℓ a v)) :
    ∃ (S : ι → A) (z : Basis ι K U),
      (∀ k : ι, z.coord k = ℓ (S k)) ∧ ∀ (a : A) (k : ι), ‖φ (ℓ a (z k))‖ ≤ 1 := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  obtain ⟨a, z₀, h_dual, h_bound⟩ := φ.exists_auerbachBasis ℓ hℓ_cont h_sep
  let e : Fin (Module.finrank K U) ≃ ι :=
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  refine ⟨a ∘ e.symm, z₀.reindex e, fun k ↦ ?_, fun x k ↦ ?_⟩
  · refine (z₀.reindex e).ext fun j ↦ ?_
    simp [h_dual, Finsupp.single_apply, eq_comm]
  · simpa using h_bound x (e.symm k)

end Auerbach

end New
