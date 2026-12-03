module

public import Strip.Lib.DiscreteSeries.Bruhat.FloorGroups
public import Strip.New.Spanning.Frames.Lengths

/-! # `Strip.New.Spanning.Frames.Lengths`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Frames.Lengths`, split out of it in the layered
refactor (stage 5: the local bounds move up). See `Strip.New.Spanning.Frames.Lengths` for the overview. -/

@[expose] public section

noncomputable section

namespace New.Floors

section Size

open Matrix BesselIndex Sum Fintype FloorGroups Finset Fin

variable {A l n : Type} [CommRing A] [StarRing A] {𝔰 : Shape} (T : 𝔰.Form A) {α β : A}

variable {T} {i j : ℕ}
  {s g x u : T.G} {v w : 𝔰.BesselIndex → A} {a : Fin 𝔰.ϱ} {p q : ℕ → Aˣ} {r : Aˣ} {S : Size T}
  {X Z : Matrix l 𝔰.BesselIndex A}

/-! ### Quotients along the frame

For `l ≤ ϱ` the space Y^(l) is the quotient of the vectors orthogonal to e_0, …, e_(l-1) by the span
of these vectors, so e_a lies in Y^(a). Its elements are handled through their lifts. -/

section Lifts

variable {l : ℕ} {ω ω' o : 𝔰.BesselIndex → A}

namespace CongrBelow

/-- Congruence modulo the e_b, b < l, is symmetric. -/
lemma symm {A : Type} {𝔰 : Shape} {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') : CongrBelow l ω' ω :=
  fun k hk ↦ (h k hk).symm

end CongrBelow

end Lifts

namespace Size

/-- At the point 1, having length at most L^i means having size i. -/
lemma lengthLeAt_one_iff : S.LengthLeAt 1 i v ↔ v ∈ S.vecsOfSize i := by
  rw [LengthLeAt, inv_one]
  change (1 : Matrix _ _ _) *ᵥ v ∈ S.vecsOfSize i ↔ _
  rw [one_mulVec]

end Size

end Size

end New.Floors

end
