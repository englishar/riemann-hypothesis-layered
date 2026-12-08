module

public import Galois.Proof.Lib.PadicHodge.Kisin.FrameTheorem

/-!
# Boundary box 4: the frame theorem for Kisin modules

`New.Classical.FrameTheorem`: every lattice datum `L` over a Kummer chart has the nine properties
of `New.Lift.KummerChart.JumpLattice.FrameProperties`.

**Weaker than the textbook statement.** This is part of Kisin's theorem on the Breuil–Kisin module
of a crystalline lattice: it gives `E ^ a φ N ⊆ N`, but not the finite-height inclusion
`E ^ n N ⊆ S φ N`.

Source: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006); B. Bhatt,
M. Morrow, P. Scholze, Integral p-adic Hodge theory, Publ. IHÉS 128 (2018), 4.26–4.34. The statement
is copied from `New.Lift.KummerChart.JumpLattice.frame_theorem`.
-/

-- The classical inputs of the Galois re-cut enter as `[Fact _]` instances on closed propositions.
set_option linter.concreteInstances false

@[expose] public section

namespace New.Classical

/-- **Box 4 (Kisin, the frame theorem).** See the module docstring. -/
def FrameTheorem : Prop :=
  ∀ {p : ℕ} [New.ThePrime p] [Γ : New.Period.GroupOverGp p] [New.Lift.KummerChart Γ]
    {O : New.Lift.KummerChart.Coeffs} {L : New.Lift.KummerChart.JumpLattice O}, L.FrameProperties

/-- `FrameTheorem` as a lemma, for use under `[Fact FrameTheorem]`: the hypothesis that the code
threads in place of the library proof. -/
theorem frame_theorem [h : Fact FrameTheorem] :
    ∀ {p : ℕ} [New.ThePrime p] [Γ : New.Period.GroupOverGp p] [New.Lift.KummerChart Γ]
      {O : New.Lift.KummerChart.Coeffs} {L : New.Lift.KummerChart.JumpLattice O}, L.FrameProperties
          :=
  h.out

end New.Classical
