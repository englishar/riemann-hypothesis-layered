module

import TauCeti.NumberTheory.Padics.Factorial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import TauCeti.RingTheory.MvPowerSeries.Derivative
public import Strip.Lib.GLn.SchurModule.Basic
public import Galois.Interface.Lib.General.Algebra.AdicCompletion
public import Strip.Lib.General.Algebra.IntegralPowerSeries

/-! # `Strip.Lib.General.Algebra.IntegralPowerSeries`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.General.Algebra.IntegralPowerSeries`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.General.Algebra.IntegralPowerSeries` for the overview. -/

@[expose] public section

/-! ## The exponential of a series and p-adic norms of factorials -/

section PadicExp

open PowerSeries Nat List

namespace New

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- The `p`-adic norm of a finite product of nonzero natural numbers. -/
lemma norm_prod_natCast_eq_rpow_neg_sum {X : Type*} [Fintype X] {n : X → ℕ}
    (hn : ∀ x, n x ≠ 0) :
    ‖∏ x, (n x : ℂ_[p])‖ = (p : ℝ) ^ (-∑ x, (padicValNat p (n x) : ℝ)) := by
  simp [norm_natCast_eq_inv_pow_padicValNat, hn, Real.rpow_neg p.cast_nonneg,
    ← Nat.cast_sum, Finset.prod_pow_eq_pow_sum]

/-- For `p` prime and `n < p ^ K` one has `n / (p - 1) - K ≤ v_p(n!) ≤ n / (p - 1)`, a consequence
of Legendre's formula. -/
lemma padicValNat_factorial_mem_Icc {n K : ℕ} (hn : n < p ^ K) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc ((n : ℝ) / (p - 1) - K) (n / (p - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.padicValNat_def]
  rw [Set.mem_Icc, Nat.padicValNat_def]
  refine ⟨?_, TauCeti.multiplicity_factorial_le_div p n⟩
  have hlog : Nat.log p n + 1 ≤ K := Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hn0 hn)
  exact (sub_le_sub_left (by exact_mod_cast hlog) _).trans
    (TauCeti.div_sub_log_le_multiplicity_factorial p n)

end New

end PadicExp
