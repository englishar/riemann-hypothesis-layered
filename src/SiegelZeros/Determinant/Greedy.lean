import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Lex

/-!
# Greedy selection of rows

Order a finite family of vectors `v i`, `i ∈ C`, and keep `v i` exactly when it is not in the span of
the earlier vectors. The kept vectors are linearly independent, every `v i` is in the span of the
kept vectors up to `i`, and so the kept vectors span what the whole family spans. This is the row
selection of §4 of the paper, with the order by weight.

## Main definitions

* `SiegelZeros.greedy C v`: the kept indices.

## Main results

* `SiegelZeros.mem_span_greedy_le`: `v i` is in the span of the kept `v j`, `j ≤ i`.
* `SiegelZeros.linearIndependent_greedy`: the kept vectors are independent.
* `SiegelZeros.span_greedy`: they span the same space as the family.
-/

namespace SiegelZeros

open Submodule

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [LinearOrder ι]

/-- The indices `i ∈ C` kept by the greedy selection: `v i` is not in the span of the `v j`,
`j ∈ C`, `j < i`. -/
noncomputable def greedy (C : Finset ι) (v : ι → V) : Finset ι := by
  classical
  exact C.filter fun i ↦ v i ∉ span k (v '' {j | j ∈ C ∧ j < i})

theorem mem_greedy {C : Finset ι} {v : ι → V} {i : ι} :
    i ∈ greedy (k := k) C v ↔ i ∈ C ∧ v i ∉ span k (v '' {j | j ∈ C ∧ j < i}) := by
  classical
  simp [greedy]

theorem greedy_subset (C : Finset ι) (v : ι → V) : greedy (k := k) C v ⊆ C :=
  fun _ hi ↦ (mem_greedy.1 hi).1

/-- Every vector of the family is in the span of the kept vectors up to its index. -/
theorem mem_span_greedy_le [WellFoundedLT ι] (C : Finset ι) (v : ι → V) {i : ι} (hi : i ∈ C) :
    v i ∈ span k (v '' {j | j ∈ greedy (k := k) C v ∧ j ≤ i}) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
  by_cases hk : i ∈ greedy (k := k) C v
  · exact subset_span ⟨i, ⟨hk, le_rfl⟩, rfl⟩
  · have hmem : v i ∈ span k (v '' {j | j ∈ C ∧ j < i}) := by
      by_contra h
      exact hk (mem_greedy.2 ⟨hi, h⟩)
    refine (span_le.2 ?_) hmem
    rintro _ ⟨j, ⟨hjC, hji⟩, rfl⟩
    exact span_mono (Set.image_mono fun l (hl : l ∈ {l | l ∈ greedy (k := k) C v ∧ l ≤ j}) ↦
      (⟨hl.1, hl.2.trans hji.le⟩ : l ∈ {l | l ∈ greedy (k := k) C v ∧ l ≤ i})) (ih j hji hjC)

/-- The kept vectors are linearly independent. -/
theorem linearIndependent_greedy (C : Finset ι) (v : ι → V) :
    LinearIndependent k fun i : greedy (k := k) C v ↦ v i := by
  classical
  suffices h : ∀ s : Finset ι, s ⊆ greedy (k := k) C v → LinearIndepOn k v (s : Set ι) from
    h _ subset_rfl
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro; simp
  | insert a s ha ih =>
    intro hsub
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [Finset.coe_insert, linearIndepOn_insert has]
    refine ⟨ih ((Finset.subset_insert a s).trans hsub), fun hmem ↦ ?_⟩
    have haG := mem_greedy.1 (hsub (Finset.mem_insert_self a s))
    refine haG.2 (span_mono (Set.image_mono fun j hj ↦ ?_) hmem)
    exact ⟨greedy_subset C v (hsub (Finset.mem_insert_of_mem hj)), ha j hj⟩

/-- The kept vectors span what the family spans. -/
theorem span_greedy [WellFoundedLT ι] (C : Finset ι) (v : ι → V) :
    span k (v '' (greedy (k := k) C v : Set ι)) = span k (v '' (C : Set ι)) := by
  refine le_antisymm (span_mono (Set.image_mono (greedy_subset C v))) (span_le.2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact span_mono (Set.image_mono fun j (hj : j ∈ {j | j ∈ greedy (k := k) C v ∧ j ≤ i}) ↦ hj.1)
    (mem_span_greedy_le C v hi)

end SiegelZeros
