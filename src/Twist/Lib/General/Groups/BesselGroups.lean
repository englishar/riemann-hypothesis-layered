module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Strip.Lib.General.Groups.CongruenceSubgroups
import TauCeti.LinearAlgebra.Matrix.LDU
public import Strip.Lib.General.Groups.BesselGroups

/-! # `Strip.Lib.General.Groups.BesselGroups`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.General.Groups.BesselGroups`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Groups.BesselGroups` for the overview. -/

@[expose] public section

noncomputable section

namespace New

open Matrix Fin Finset IsLocalRing

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S : Type*} [Fintype S]
  {a b c : S → Type} (A : ∀ s : S, Matrix (a s) (b s) R)
  {R' : Type*} [CommRing R'] (φ : R →+* R')

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

variable {𝔰} (T : 𝔰.Form R)

/-! ### Block triangular groups -/

/-- For the order `False < True` on propositions, the level `· ∉ s` of `j` is below that of `i`
exactly when `j` is in `s` and `i` is not. -/
lemma notMem_lt_notMem_iff {α : Type*} {s : Set α} {i j : α} :
    (j ∉ s) < (i ∉ s) ↔ j ∈ s ∧ i ∉ s := by
  grind [lt_iff_le_not_ge, le_Prop_eq]

/-- With the indices in `s` as the first block, a matrix is block upper triangular exactly when
every entry with row outside `s` and column in `s` vanishes. -/
lemma blockTriangular_notMem_iff {α β : Type*} [Zero β] (M : Matrix α α β) (s : Set α) :
    M.BlockTriangular (· ∉ s) ↔ ∀ i ∉ s, ∀ j ∈ s, M i j = 0 := by
  constructor
  · intro h i hi j hj
    exact h (notMem_lt_notMem_iff.2 ⟨hj, hi⟩)
  · intro h i j hij
    obtain ⟨hj, hi⟩ := notMem_lt_notMem_iff.1 hij
    exact h i hi j hj

end New

end
