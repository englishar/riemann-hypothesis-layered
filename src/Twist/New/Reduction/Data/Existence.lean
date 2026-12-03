module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Combinatorics.Additive.NoRelation
public import Strip.New.Reduction.Data.AdmissibleData
import Strip.Lib.Analytic.Primes
public import Strip.New.Reduction.Data.Existence
public import Twist.New.ExponentProfile

/-! # `Strip.New.Reduction.Data.Existence`: `Twist` part

The `Twist`-layer declarations of `Strip.New.Reduction.Data.Existence`, split out of it in the layered
refactor (stage 3). See `Strip.New.Reduction.Data.Existence` for the overview. -/

@[expose] public section

namespace New

open Finset Real Filter NumberField ClassGroup NeZero QuadField

/-! ### Admissible data -/

/-- **Existence of the data** for the proof of the Riemann hypothesis
(`eventually_exists_data_of_profile` at `ExponentProfile.rh`): the data have the profile of RH,
`m` is the least power of `2` with `m ≥ √x` and `r` the least power of `3` with
`r ≥ e⁵⁰ x^{7/2}`. -/
theorem eventually_exists_data (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.profile = ExponentProfile.rh ∧
      D.natX = x ∧
      D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ exp (7 * log (x : ℝ) / 2 + 50) ≤ n} D.r ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  filter_upwards [eventually_exists_data_of_profile P ExponentProfile.isStandard_rh hε hε_lt,
    eventually_gt_atTop 0] with x ⟨D, hD, h1, h2, h3, h4, h5, h6, h7⟩ hx0
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast hx0
  have hμ : ((ExponentProfile.rh.mDen : ℕ) : ℝ) = 2 := by simp [ExponentProfile.rh]
  have hν : ((ExponentProfile.rh.rNum : ℕ) : ℝ) = 7 := by simp [ExponentProfile.rh]
  rw [hμ, exp_half, exp_log hx_pos] at h4
  rw [hμ, hν] at h5
  exact ⟨D, hD, h1, h2, h3, h4, h5, h6, h7⟩

end New
