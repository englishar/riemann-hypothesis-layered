module

public import ConditionalH.HypothesisJoint
public import ConditionalH.Sanity

/-!
# Sanity: the existing library implies joint (H)

The joint form of (H) (`New.HypothesisHJoint`, with the joint clause (CCdet))
holds, by the existing library: `New.hypothesisH` and
`New.hypothesisHJoint_of_H`. The proof of GRH is Levent Alpöge's, with Claude.

This file uses the Galois input and its discharge (through `ConditionalH.Sanity`), so it is outside
the closure of `New.riemannHypothesis_of_HJoint`.
-/

@[expose] public section

namespace New

/-- **Joint (H) holds**, by the existing library: it is consistent and nonvacuous. -/
theorem hypothesisHJoint : HypothesisHJoint := hypothesisHJoint_of_H hypothesisH

/-- The Riemann hypothesis by the joint (H) route. -/
theorem riemannHypothesis_via_HJoint : RiemannHypothesis :=
  riemannHypothesis_of_HJoint hypothesisHJoint

end New
