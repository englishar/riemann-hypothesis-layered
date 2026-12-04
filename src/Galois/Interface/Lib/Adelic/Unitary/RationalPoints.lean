module

public import Strip.Lib.Adelic.Unitary.ComponentsAndBlockSums
import Strip.Lib.Adelic.Adeles.StrongApproximation
import Strip.Lib.Adelic.Unitary.WeakApproximation
import Strip.Lib.Base
public import Twist.Lib.Adelic.Unitary.RationalPoints

/-! # `Strip.Lib.Adelic.Unitary.RationalPoints`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.Adelic.Unitary.RationalPoints`, split out of it in the layered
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

/-- `g` is a rational point of the space moved by `a` if and only if `a g a⁻¹` is a rational
point of the space. -/
lemma mem_move_Gamma (a : G E s) {g : G E s} : g ∈ (V.move a).Γ ↔ a * g * a⁻¹ ∈ V.Γ := by
  simp [move, G.adeleMatrix, mul_assoc]

end Space

end New
