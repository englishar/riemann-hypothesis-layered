module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
public import Twist.New.Spanning.Frames.RealShells
import Strip.New.Spanning.Frames.Depth
import Strip.New.Spanning.Frames.Gains
import Strip.New.Spanning.Frames.TwoGauges

/-!
# The arithmetic of the linear depth relation at ℂ

Depth relations at ℂ with exponents `(C, 2 C)` independent of `n` are false for `ϱ ≥ 6 C + 4`: a
chain of unipotents of size `t` in the Siegel Levi has height `t ^ (ϱ - 1)` and all depths `≤ ρ² (2
+ t²)`. The exponent `D = Θ(n)` is forced; the linear relation `New.Floors.RealPlaceLinearDepth`
(exponents `(100 n, 1000 n)`) is proved in `Twist.New.Spanning.Frames.BlockStep`. This file holds its
scale arithmetic:

* `IsCutBessel.two_mul_pow_le_of_linear`: at the scale `T = 2 L ^ 19 / τ`, the condition
  `L ^ (2000 n) ≤ τ ^ (100 n) H` gives `2 T ^ (99 n) ≤ H`.
-/

@[expose] public section

noncomputable section

namespace New.Floors

section LinearDepth

open MeasureTheory Size Fintype Real PlaceData Shape ENNReal Finset Gauge RealPlaceSizes

variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {F : C(𝔰.G₁, EuclideanSpace ℂ I)} {p q : ℕ → ℂˣ} {ρ L b : ℝ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* Matrix.unitaryGroup I ℂ} {F₀ : C(𝔰.G₁, EuclideanSpace ℂ I)}
  {f : ℕ}

namespace IsCutBessel

/-- The arithmetic of the linear shells: if `2 ≤ L`, `0 < τ ≤ 1`, `n ≥ 1` and
`L ^ (2000 n) ≤ τ ^ (100 n) H`, then `2 (2 L ^ 19 / τ) ^ (99 n) ≤ H`. -/
lemma two_mul_pow_le_of_linear {n : ℕ} (hn : 1 ≤ n) {L τ H : ℝ} (two_le_L : 2 ≤ L)
    (τ_pos : 0 < τ) (τ_le : τ ≤ 1) (h_le : L ^ (2000 * n) ≤ τ ^ (100 * n) * H) :
    2 * (2 * L ^ 19 / τ) ^ (99 * n) ≤ H := by
  have one_le_L : 1 ≤ L := one_le_two.trans two_le_L
  refine le_of_mul_le_mul_left ?_ (pow_pos τ_pos (100 * n))
  calc τ ^ (100 * n) * (2 * (2 * L ^ 19 / τ) ^ (99 * n))
      = τ ^ n * (2 * (2 ^ (99 * n) * L ^ (19 * (99 * n)))) := by
        rw [div_pow, mul_pow, ← pow_mul, show 100 * n = n + 99 * n by ring, pow_add]
        field_simp
    _ ≤ 1 * (L * (L ^ (99 * n) * L ^ (19 * (99 * n)))) := by
        gcongr
        · exact pow_le_one₀ τ_pos.le τ_le
    _ = L ^ (1980 * n + 1) := by rw [one_mul, ← pow_add, ← pow_succ']; ring_nf
    _ ≤ L ^ (2000 * n) := pow_le_pow_right₀ one_le_L (by lia)
    _ ≤ τ ^ (100 * n) * H := h_le

end IsCutBessel

end LinearDepth

end New.Floors
