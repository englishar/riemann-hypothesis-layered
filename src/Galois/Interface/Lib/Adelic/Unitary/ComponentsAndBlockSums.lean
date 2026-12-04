module

public import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Strip.Lib.Adelic.Witt.WittTheorem
public import Twist.Lib.Adelic.Unitary.ComponentsAndBlockSums

/-! # `Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums`, split out of it in the layered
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

/-- A place and its conjugate already form a set closed under conjugation. -/
lemma _root_.Set.conjClosure_pair_star :
    ({w, star w} : Set (FinPlace E)).conjClosure = {w, star w} := by
  ext u
  simp [star_involutive.eq_iff, or_comm]

end ComponentsAtPlaces

end New

end
