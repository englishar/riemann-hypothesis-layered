module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import Galois.Interface.Lib.General.Algebra.AdicCompletion
public import Strip.Lib.General.NumberTheory.ImaginaryQuadraticField
import TauCeti.Data.Nat.GCD
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import Strip.Lib.General.NumberTheory.PadicLimitsValuation
import Galois.Interface.Lib.General.NumberTheory.SUnitsAndClassNumber
public import Strip.Lib.CM.FormalGroup.PrimeNotation

/-! # `Strip.Lib.CM.FormalGroup.PrimeNotation`: `Galois.Interface` part

The `Galois.Interface`-layer declarations of `Strip.Lib.CM.FormalGroup.PrimeNotation`, split out of it in the layered
refactor (stage 3). See `Strip.Lib.CM.FormalGroup.PrimeNotation` for the overview. -/

@[expose] public section

section PrimeNotation

open ComplexConjugate

namespace New

/-! ### The numbers `v(π_p)`, `ρ_p` and `γ_p` -/

/-- For primes `d` and `p`, the number `ρ_p = varpiValuation d p` is at most `1 / (p - 1)`. -/
lemma varpiValuation_le_one_div_sub_one (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    varpiValuation d p ≤ 1 / ((p : ℝ) - 1) := by
  have h_le : p ≤ primeNorm d p := by grind [Nat.le_self_pow]
  exact div_le_div₀ zero_le_one (piPrimeValuation_le_one d p)
    (sub_pos.2 (mod_cast (Fact.out : p.Prime).one_lt)) (sub_le_sub_right (mod_cast h_le) 1)

/-- For primes `d` and `p`, the number `γ_p = gammaPrime d p` is nonnegative. -/
lemma gammaPrime_nonneg (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : 0 ≤ gammaPrime d p :=
  sub_nonneg.2 (varpiValuation_le_one_div_sub_one d p)

/-- For primes `d` and `p`, the number `γ_p = gammaPrime d p` is at most `1`. -/
lemma gammaPrime_le_one (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : gammaPrime d p ≤ 1 := by
  have hp : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
  exact (gammaPrime_le_one_div d p).trans (div_le_one_of_le₀ (by linarith) (by linarith))

end New

end PrimeNotation
