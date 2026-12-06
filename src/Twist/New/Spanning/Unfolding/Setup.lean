module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.NumberTheory.NumberField.Countable
public import Strip.New.Spanning.Bessel.Basic
public import Strip.Lib.Adelic.Reduction.DefiniteClassSums
public import Strip.New.Spanning.Unfolding.Setup
public import Twist.New.Exponents

/-! # `Strip.New.Spanning.Unfolding.Setup`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Spanning.Unfolding.Setup`, split out of it in the layered
refactor (stage 3). See `Strip.New.Spanning.Unfolding.Setup` for the overview. -/

@[expose] public section

noncomputable section

open Finset Set NumberField MeasureTheory Matrix Real Fintype Fin Complex Valued

namespace New

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

namespace Filling

/-- The decay loss `dexp = 4 · 10¹⁰ n⁴` is at least `10¹⁰ n⁴` and at most `k`. -/
lemma dexp_chain (S : Filling E 𝔰) [S.IsQuartic] : 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.dexp ∧ 𝔰.dexp ≤ 𝔰.k := by
  refine ⟨by simp only [Shape.dexp]; omega, S.pow_chain.2.2⟩

/-- The size hypothesis of the main term of Theorem B: `10¹⁷ (2ϱ + 2)⁶ ≤ k`. It holds for the
profiles of RH and of the strip `Re s > 6/7` (both `k ≈ m⁶`), but not for the strips `Re s > 5/6`,
`4/5` and `3/4` (`k ≈ m⁵`, `m⁴`, `m³`), which do not use the main term. -/
class HasMainScale (S : Filling E 𝔰) : Prop where
  /-- `10¹⁷ (2ϱ + 2)⁶ ≤ k`. -/
  pow_six_le_k : 10 ^ 17 * (2 * 𝔰.ϱ + 2) ^ 6 ≤ 𝔰.k

/-- `4 · 10¹⁸ n⁶ ≤ k`, the form of `HasMainScale` used for the error unit `uexp₆ = 10¹³ n⁶` of the
main term. -/
lemma uexp_le_k (S : Filling E 𝔰) [S.HasMainScale] : 4 * 10 ^ 5 * 𝔰.uexp₆ ≤ 𝔰.k := by
  have h := HasMainScale.pow_six_le_k (S := S)
  have h2 : (2 * 𝔰.ϱ + 2) ^ 6 = 64 * 𝔰.n ^ 6 := by unfold Shape.n; ring
  rw [h2] at h
  simp only [Shape.uexp₆]
  omega

end Filling

end New

end
