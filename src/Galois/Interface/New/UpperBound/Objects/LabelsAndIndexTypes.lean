module

public import Galois.Interface.Lib.LocalGL.Green.LabelCharacters
public import Strip.New.Reduction.Data.LevelAndTwists
import Strip.Lib.General.NumberTheory.FrobeniusOrbits
public import Strip.New.UpperBound.Objects.LabelsAndIndexTypes
public import Galois.Interface.Lib.LocalGL.Green.TauFunctions

/-! # `Strip.New.UpperBound.Objects.LabelsAndIndexTypes`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.New.UpperBound.Objects.LabelsAndIndexTypes`, split out of it in the layered
refactor (stage 3). See `Strip.New.UpperBound.Objects.LabelsAndIndexTypes` for the overview. -/

@[expose] public section

noncomputable section

/-! ## Primitive polynomials and good tuples at one prime -/

namespace New

open Polynomial Finset Nat

variable {k : Type*} [Field k] [Finite k] {c : k[X]} {r : ℕ}

omit [Finite k] in
/-- An allowed polynomial does not vanish at an `M`-th root of unity of `k`. -/
lemma IsAllowedPolynomial.not_isRoot {M : ℕ} (hc : IsAllowedPolynomial M r c) {x : k}
    (hx : x ^ M = 1) :
    ¬c.IsRoot x := hc.2 x hx

end New

section IndexTypes

open Fintype

namespace New

variable {S T α : Type}

variable [Fintype S] [Fintype T]

namespace Data

variable {P : Parameters} (D : Data P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

/-! ### The finite group and the good idempotent -/

open scoped Classical in
/-- Let `c = (c_w)` be a family of polynomials over the residue fields at the chosen places `w`, the
finite places of E that divide `D.piM` and one of the two level primes p₀, p₁ of the data `D`. Then
`c` lies in `New.Data.goodTupleFamilies` exactly when, for `i = 0, 1`, the `c_w` with `w` above p_i
form a good tuple (`New.goodTuples`): each is a label of degree `r = card D.RowIndex` with no
`q₂`-th root of unity of the residue field as a root, and at least one is primitive. -/
lemma mem_goodTupleFamilies
    {c : (x : (i : Fin 2) × D.ChosenPlace i) → Polynomial (ResField
      (D.chosenPlace ⟨x.fst, x.snd⟩))} :
    c ∈ D.goodTupleFamilies ↔
      ∀ i : Fin 2, (fun w : D.ChosenPlace i ↦ c ⟨i, w⟩) ∈
        goodTuples (P.q₂ D.towerExp) (card D.RowIndex) := by
  rw [goodTupleFamilies, Finset.mem_map_equiv, mem_piFinset]
  rfl

end Data

end New

end IndexTypes

/-! ## Centrality of e₀ and hyperplane sums -/

namespace New.Data

open Finset

variable {P : Parameters} (D : Data P)

open scoped Classical in
/-- The idempotent `e₀` kills a pure tensor that has a hyperplane sum as a factor. Let `x = (x_v)`
be a family of elements of the group algebras ℂ[GL_r(𝔽_v)], where `v` runs over the chosen places
(the finite places of E that divide `D.piM` and one of the two level primes p₀, p₁) and 𝔽_v is the
residue field. Suppose that at one place `v` the member `x_v` is `New.hyperplaneSum χ l`, the sum of
`χ(det h)⁻¹ h` over the invertible `h = 1 + u lᵀ`, where `l ≠ 0` and `χ` is a character of 𝔽_v with
`χ ^ q₂ = 1` for `q₂ = (q₀ d) ^ (s + 6)` (`q₀`, `d` the parameters of `P`, `s = D.towerExp`). Then
`(⊗ x_v) * e₀ = 0`. -/
lemma hyperplaneSum_mul_e₀
    {x : ∀ v : Σ i : Fin 2, D.ChosenPlace i,
      MonoidAlgebra ℂ (GL D.RowIndex (ResField (D.chosenPlace v)))}
    (v : Σ i : Fin 2, D.ChosenPlace i) {χ : MulChar (ResField (D.chosenPlace v)) ℂ}
    {l : D.RowIndex → ResField (D.chosenPlace v)} (hχ : χ ^ P.q₂ D.towerExp = 1) (hl : l ≠ 0)
    (hx : x v = hyperplaneSum χ l) : piTensorElem x * D.e₀ = 0 := by
  obtain ⟨i, w⟩ := v
  rw [e₀, mul_sum]
  refine sum_eq_zero fun c hc ↦ ?_
  rw [tupleIdem]
  refine piTensorElem_mul_eq_zero ⟨i, w⟩ ?_
  -- A good label has no `q₂`-th root of unity of the residue field as a root, and the unit
  -- `charName χ`, the image of `χ` under the isomorphism of characters with units, is such a root.
  obtain ⟨h_allowed, -⟩ := mem_goodTuples.1 (D.mem_goodTupleFamilies.1 hc i)
  rw [hx]
  exact hyperplaneSum_mul_labelIdem ((h_allowed w).not_isRoot (charName_pow_eq_one hχ)) hl
end New.Data

end
