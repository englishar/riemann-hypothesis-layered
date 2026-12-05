import TauCeti.NumberTheory.DirichletCharacter.LFunction.PrimeBias

/-!
# The prime bias forced by a real zero (Lemma 2)

Let `χ` be a primitive nonprincipal quadratic Dirichlet character of conductor `q` and `β > 0` a
real zero of `L(s, χ)`. Landau's argument, with the Hadamard product of the completed
`L`-function, shows that the primes with `χ(p) = 1` carry little of the Mertens weight
`∑_{p ≤ X} log p / p`, so the inert primes (`χ(p) = -1`) carry almost all of it:

`∑_{p ≤ X, χ(p) = -1} log p / p ≥ log X - A (log q + (1 - β) (log X) ^ 2)`.

This is OpenAI, *Uniform exclusion of Landau–Siegel zeros* (1 October 2026), Lemma 2. Tau Ceti
proves it (`DirichletCharacter.exists_log_sub_le_sum_primesLE_filter_eq_neg_one_log_div_of_LFunction_eq_zero`).
Here we only drop the primes `p ≤ H`, at the cost of `H`, as in (2.2) of the paper: the
determinant argument uses inert primes `p > H` only.

**In the proof of RH** the same weight appears as `Λ(n) (1 - χ_K(n))`: the prime sums there are
over the primes inert in the imaginary quadratic field `K`, where the CM theta jets are forced to
be divisible.

## Main results

* `SiegelZeros.exists_log_sub_le_sum_inert`: (2.2), with the primes `p ≤ H` removed.
-/

namespace SiegelZeros

open Finset Real

/-- **Lemma 2, (2.2).** There is an absolute constant `A > 0` such that for every primitive
nonprincipal quadratic character `χ` of conductor `q`, every real zero `β > 0` of `L(s, χ)`, every
`H : ℕ` and every `X ≥ e`, the inert primes `H < p ≤ X` satisfy
`log X - A (log q + (1 - β) (log X) ^ 2) - H ≤ ∑_{H < p ≤ X, χ(p) = -1} log p / p`. -/
theorem exists_log_sub_le_sum_inert :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      χ.IsQuadratic → ∀ β : ℝ, 0 < β → χ.LFunction β = 0 → ∀ (H : ℕ) (X : ℝ), exp 1 ≤ X →
        log X - A * (log q + (1 - β) * log X ^ 2) - H ≤
          ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ H < p ∧ χ (p : ZMod q) = -1),
            log p / p := by
  obtain ⟨A, hA, hbias⟩ :=
    DirichletCharacter.exists_log_sub_le_sum_primesLE_filter_eq_neg_one_log_div_of_LFunction_eq_zero
  refine ⟨A, hA, fun q _ χ hχ h1 hquad β hβ hzero H X hX ↦ ?_⟩
  have h := hbias q χ hχ h1 hquad β hβ hzero X hX
  set P := (Nat.primesLE ⌊X⌋₊).filter fun p : ℕ ↦ χ (p : ZMod q) = -1
  -- the inert primes `p ≤ H` carry at most `H`: each term is at most `1`
  have hsplit := sum_filter_add_sum_filter_not P (fun p : ℕ ↦ H < p) fun p : ℕ ↦ log p / p
  have hsmall : ∑ p ∈ P.filter (fun p : ℕ ↦ ¬H < p), log p / p ≤ H := by
    calc ∑ p ∈ P.filter (fun p : ℕ ↦ ¬H < p), log p / p
        ≤ ∑ _p ∈ P.filter (fun p : ℕ ↦ ¬H < p), (1 : ℝ) := by
          refine sum_le_sum fun p hp ↦ ?_
          have hp0 : (0 : ℝ) < p := by
            have := (Nat.mem_primesLE.1 (mem_filter.1 (mem_filter.1 hp).1).1).2.pos
            exact_mod_cast this
          rw [div_le_one hp0]
          linarith [Real.log_le_sub_one_of_pos hp0]
      _ = (P.filter fun p : ℕ ↦ ¬H < p).card := by simp
      _ ≤ (Finset.Icc 1 H).card := by
          refine Nat.cast_le.2 (card_le_card fun p hp ↦ ?_)
          obtain ⟨hpP, hpH⟩ := mem_filter.1 hp
          have hprime := (Nat.mem_primesLE.1 (mem_filter.1 hpP).1).2
          exact mem_Icc.2 ⟨hprime.one_lt.le, not_lt.1 hpH⟩
      _ = H := by simp
  have hfilter : P.filter (fun p : ℕ ↦ H < p) =
      (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ H < p ∧ χ (p : ZMod q) = -1) := by
    ext p
    simp only [P, mem_filter]
    tauto
  rw [← hfilter]
  linarith

end SiegelZeros
