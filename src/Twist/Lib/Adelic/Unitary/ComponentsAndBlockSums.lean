module

public import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Strip.Lib.Adelic.Witt.WittTheorem
public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums

/-! # `Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums` for the overview. -/

@[expose] public section

noncomputable section

/-!
## Components at sets of places and elements at split places

Conventions: `star` is complex conjugation, on places too; `New.Gf.supportedOn` is the subgroup
trivial outside `S ∪ S̄` and `New.Gf.trivialOn` the one trivial on `S`; `New.localIntGL` is
`GL_n(O_w)`, and `New.stdLevel` is the subgroup of `New.Gf` of integral matrices with integral
inverse.
-/

namespace New

open Gf NumberField Filter Matrix MonoidHom

section ComponentsAtPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

variable [IsCMField E] (S : Set (FinPlace E)) {g k : Gf E n} {u : FinPlace E} (w : FinPlace E)

/-- The component map `g ↦ g.atPlace w` of the finite adelic unitary group is continuous. -/
@[fun_prop]
lemma Gf.continuous_atPlace : Continuous (Gf.atPlace (n := n) w) := by
  simp only [atPlace, MonoidHom.coe_comp]
  fun_prop

variable {S w}

/-! ### Integrality and supports in the unitary group -/

/-- Elements supported on `S` and its conjugates are trivial at `T` when the two conjugation
closures are disjoint. -/
lemma Gf.supportedOn_le_trivialOn_of_disjoint {T : Set (FinPlace E)}
    (h : Disjoint S.conjClosure T.conjClosure) : supportedOn n S ≤ trivialOn n T := by
  rw [← supportedOn_compl]
  exact supportedOn_mono (Set.disjoint_left.1 (h.mono_left Set.subset_union_left))

end ComponentsAtPlaces

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {w : FinPlace E} (hw : star w ≠ w) (g : GL n (LocField w))

/-! ### Split places -/

attribute [local simp] New.atPlace_ofSplitPlace_of_ne

/-- For a split place `w`, the embedding `ofSplitPlace hw` of `GL_n(E_w)` into the finite adelic
unitary group is continuous. -/
@[fun_prop]
lemma continuous_ofSplitPlace : Continuous (ofSplitPlace (n := n) hw) := by
  -- the matrix of `singleGL w g` is `1` plus the matrix `g - 1` embedded entrywise at `w`
  have h_locGL : Continuous (singleGL w : GL n (LocField w) → GL n (𝔸f E)) :=
    Continuous.units_map _
      (by fun_prop : Continuous fun g : Matrix n n (LocField w) ↦ 1 + (g - 1).map (singleAdele w))
  -- `ofSplitPlace hw g` is `singleGL w g * star (singleGL w g⁻¹)`
  exact Continuous.subtype_mk
    (f := fun g : GL n (LocField w) ↦ singleGL w g * star (singleGL w g⁻¹)) (by fun_prop) _

end SplitPlaces

end New

section SpaceOperations

open NumberField Matrix

namespace New

section

variable {m n R : Type*} [DecidableEq m] [DecidableEq n] [CommRing R]

/-! ### Sign matrices, and blocks and reindexing over a ring -/

variable [Fintype m] [Fintype n] [StarRing R] (e : m ≃ n) {J : Matrix m m R}

/-- The block embedding a ↦ diag(a, 1) of U(diag ε) into the unitary group of the concatenated
signs (ε, η). -/
@[simps! apply_coe_val]
noncomputable def U.inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ε : n → ℤˣ) (η : m → ℤˣ) :
    U (signMatrix ε) →* U (signMatrix (Sum.elim ε η)) :=
  (sum (signMatrix_sum ε η)).comp (MonoidHom.inl (U (signMatrix ε)) (U (signMatrix η)))

end

end New

end SpaceOperations

end
