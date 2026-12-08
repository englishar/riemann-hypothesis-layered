module

public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.WeakApproximation
import Strip.Lib.Base
public import Strip.Lib.Adelic.Unitary.RationalPoints

/-! # `Strip.Lib.Adelic.Unitary.RationalPoints`: `Twist` part

The `Twist`-layer declarations of `Strip.Lib.Adelic.Unitary.RationalPoints`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.Adelic.Unitary.RationalPoints` for the overview. -/

@[expose] public section

open Matrix Topology

namespace New

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

namespace Space

variable {E : Type*} [Field E] [CMType E] (V : Space E n s) (W : Space E m t)

attribute [local simp] New.Space.mem_Gamma_iff_range

/-! ### Sums, relabelling and moves -/

/-- Let `E` contain a primitive 5040th root of unity and let `e` be a bijection of indices that
carries the signs `s` to `t`. If the space `V` has the same point as the standard space
`New.signedSpace E s` of matrix `diag(s)`, then relabelling `V` along `e` gives the standard space
`New.signedSpace E t`. -/
lemma signedSpace_eq_reindex [HasEnoughRootsOfUnity E 5040] {e : n ≃ m} {h : s ∘ e.symm = t}
    (hV : V.x = (signedSpace E s).x) : signedSpace E t = V.reindex e h := by
  -- A space is determined by its point (`ext`), and the two points have the same entries.
  subst h
  ext : 2
  simp [signedSpace, reindex, hV]

end Space

end New
