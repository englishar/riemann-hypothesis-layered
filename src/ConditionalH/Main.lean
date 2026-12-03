module

public import ConditionalH.Hypothesis
public import RH.New.Main

/-!
# The Riemann hypothesis from (H)

`New.riemannHypothesis_of_H : New.HypothesisH → RiemannHypothesis`. Its dependency closure contains
no theorem of the Galois library: the only arithmetic input beyond the Galois-free argument is the
hypothesis (H) (`ConditionalH.Hypothesis`). This module imports `RH.New.Main` only for
`New.zeta_zeros_on_line`; the import is not part of the declaration closure.
-/

@[expose] public section

/-- **The Riemann hypothesis from (H)** (`New.HypothesisH`). -/
theorem New.riemannHypothesis_of_H (h : New.HypothesisH) : RiemannHypothesis :=
  New.zeta_zeros_on_line (New.grh_of_H h)
