module

public import Strip.Lib.Weil.DualPair.ShortIsotropicVectors
import Strip.Lib.Adelic.Reduction.DefiniteClassSums
import Strip.Lib.Base
import Strip.Lib.Weil.DualPair.ThetaLiftConvergence
import Strip.Lib.Weil.DualPair.WeilAction
public import Strip.Lib.Weil.DualPair.KernelDecay

/-! # `Strip.Lib.Weil.DualPair.KernelDecay`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Weil.DualPair.KernelDecay`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Weil.DualPair.KernelDecay` for the overview. -/

@[expose] public section

noncomputable section

namespace New

section OrthogonalSumHeight

open Space

variable {E n n' : Type*} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {S : Space E n s} {T : Space E n' s'}

/-- Adding a definite summand leaves the height of the first summand unchanged. -/
lemma Space.height_sum_of_definite_right (h_definite : ∀ i j : n', s' i = s' j)
    (g : G E s) (h : G E s') :
    (S.sum T).height (G.sum (g, h)) = S.height g := by
  simp only [height, Rows.firstMinimum_sum, firstMinimum_move_eq_one h_definite,
    inf_eq_left.mpr (firstMinimum_le_one (V := S.move g))]

end OrthogonalSumHeight

end New

end
