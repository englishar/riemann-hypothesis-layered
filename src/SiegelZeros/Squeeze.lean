import SiegelZeros.Divisibility
import TauCeti.Analysis.Matrix.DeterminantBound
import SiegelZeros.TwistedComparison

/-!
# Two bounds for the determinant, and the squeeze (§5)

`Δ` is a nonzero algebraic integer. Its conjugates are at most `M! X^{S₁ + S₂}`, with
`X = N (1 + √|d|) (1 + √|e|)` (5.1; we use the factorial determinant bound in place of Hadamard's),
and at every admissible prime `p` a change of rows of determinant `1` makes row `α` divisible by
`p^{⌊α₀/p⌋}` (Lemma 7). The twisted comparison then gives

`∑_p E_p log p ≤ log M! + (S₁ + S₂) log X`.

**This is the comparison of the strips and of GRH.** The squeeze is an instance of
`New.TwistedLattice.covolume_add_index_nonneg` (`SiegelZeros.sum_mul_log_le_of_rowChange`), with one
twist at each inert prime. S1 (`New.Data.covolume_add_index_nonneg_one`) is the untwisted case of the
same argument, proved directly without calling the twisted comparison; Theorem C
(`New.Data.integral_forms_long`) calls it with `m`-fold twists.

## Main results

* `SiegelZeros.Radicands.matrix_mem_ring`: the entries of `Δ` are in `ℤ[a, b]`.
* `SiegelZeros.Radicands.norm_map_Δ_le`: (5.1), at every automorphism of `ℂ`.
* `SiegelZeros.Radicands.sum_le_log_factorial_add`: the squeeze.
-/

namespace SiegelZeros

open Finset Real TauCeti

namespace Radicands

variable {K : Radicands}

/-- The entries of the determinant are in `ℤ[a, b]`. -/
theorem matrix_mem_ring (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u)
    (i j : K.kept u h) : K.matrix hK hh hhu i j ∈ K.ring := by
  show K.rowE u (exponent i) (K.keptEquiv hK hh hhu j) ∈ K.ring
  rw [rowE_apply]
  exact mul_mem (mul_mem (pow_mem (K.θ_mem_ring _) _) (pow_mem (K.θσ_mem_ring _) _))
    (pow_mem (K.θστ_mem_ring _) _)

/-- **(5.1)** At every automorphism `σ` of `ℂ`, `|σ(Δ)| ≤ M! X^{S₁ + S₂}`. -/
theorem norm_map_Δ_le (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (K.Δ hK hh hhu)‖ ≤
      (u ^ 12).factorial * K.size (u ^ 3) ^ (K.S₁ u h + K.S₂ u h) := by
  set X := K.size (u ^ 3)
  have hX : 1 ≤ X := K.one_le_size (Nat.one_le_pow _ _ (hh.trans hhu))
  have hmap : σ (K.Δ hK hh hhu) = ((σ : ℂ →+* ℂ).mapMatrix (K.matrix hK hh hhu)).det := by
    rw [← RingEquiv.coe_toRingHom]
    exact RingHom.map_det _ _
  have hentry (i j : K.kept u h) :
      ‖((σ : ℂ →+* ℂ).mapMatrix (K.matrix hK hh hhu)) i j‖ ≤
        X ^ (exponent i 0 + exponent i 1 + exponent i 2) := by
    show ‖σ (K.rowE u (exponent i) (K.keptEquiv hK hh hhu j))‖ ≤ _
    rw [rowE_apply, map_mul, map_mul, map_pow, map_pow, map_pow, norm_mul, norm_mul, norm_pow,
      norm_pow, norm_pow, pow_add, pow_add]
    have hb := ν_bounds (K.keptEquiv hK hh hhu j)
    gcongr
    · exact K.norm_map_θ_le σ hb
    · exact K.norm_map_θσ_le σ hb
    · exact K.norm_map_θστ_le σ hb
  rw [hmap]
  refine (Matrix.norm_det_le_factorial_prod _ fun i j ↦ hentry i j).trans (le_of_eq ?_)
  rw [Fintype.card_coe, card_kept hK hh hhu, prod_pow_eq_pow_sum]
  congr 2
  rw [sum_coe_sort (K.kept u h) fun k ↦ exponent k 0 + exponent k 1 + exponent k 2]
  simp only [S₁, S₂, ← sum_add_distrib, add_assoc]

/-- **The squeeze.** Let `Ps` be a finite set of odd primes `p > H` at which `d` is not a square
and `e` is a unit. Then `∑_{p ∈ Ps} E_p log p ≤ log M! + (S₁ + S₂) log X`, where
`E_p = ∑_{α kept} ⌊α₀ / p⌋`, `M = u¹²` and `X = N (1 + √|d|) (1 + √|e|)`.

This is the twisted comparison of the strips and of GRH (`SiegelZeros.sum_mul_log_le_of_rowChange`,
from `New.TwistedLattice.covolume_add_index_nonneg`), with one twist at each `p ∈ Ps`: the change of
rows of Lemma 7 (`exists_rowChange`). -/
theorem sum_le_log_factorial_add (hK : K.Independent) {u h : ℕ} (hh : 1 ≤ h) (hhu : h ≤ u)
    (Ps : Finset ℕ) (hPs : ∀ p ∈ Ps, p.Prime ∧ p ≠ 2 ∧ h ^ 3 < p ∧
      (K.d : ZMod p) ^ (p / 2) = -1 ∧ ((K.e : ZMod p) ^ (p / 2) = 1 ∨
        (K.e : ZMod p) ^ (p / 2) = -1)) :
    ∑ p ∈ Ps, ((∑ k ∈ K.kept u h, exponent k 0 / p : ℕ) : ℝ) * log p ≤
      log (u ^ 12).factorial + (K.S₁ u h + K.S₂ u h) * log (K.size (u ^ 3)) := by
  -- the twist at each `p ∈ Ps`: Lemma 7 as a change of rows
  have h_row (p : ℕ) (hp : p ∈ Ps) : ∃ L Y : Matrix (K.kept u h) (K.kept u h) ℂ, L.det = 1 ∧
      (∀ i j, Y i j ∈ K.ring) ∧
      L * K.matrix hK hh hhu =
        Matrix.of fun i j : K.kept u h ↦ (p : ℂ) ^ (exponent i 0 / p) * Y i j := by
    obtain ⟨hprime, hp2, hpH, hd, he⟩ := hPs p hp
    have : Fact p.Prime := ⟨hprime⟩
    rcases he with he | he
    · exact exists_rowChange hK hh hhu p hp2 hpH hd (Or.inl rfl) (by simpa using he)
    · exact exists_rowChange hK hh hhu p hp2 hpH hd (Or.inr rfl) (by simpa using he)
  choose! L Y hL hY hLM using h_row
  -- the size of `Δ` at every automorphism, (5.1)
  have h_size (σ : ℂ ≃+* ℂ) : ‖σ (K.matrix hK hh hhu).det‖ ≤
      exp (log (u ^ 12).factorial + (K.S₁ u h + K.S₂ u h) * log (K.size (u ^ 3))) := by
    have hX : 0 < K.size (u ^ 3) :=
      zero_lt_one.trans_le (K.one_le_size (Nat.one_le_pow _ _ (hh.trans hhu)))
    rw [exp_add, exp_log (by positivity), ← Nat.cast_add, ← log_pow, exp_log (by positivity)]
    exact norm_map_Δ_le hK hh hhu σ
  have h_cmp := sum_mul_log_le_of_rowChange (R := K.ring)
    (fun ι x hx ↦ (PrimePadicIso.mem_integers).1 (K.ring_le_integers ι hx))
    (Δ_ne_zero hK hh hhu) (matrix_mem_ring hK hh hhu) (fun p hp ↦ (hPs p hp).1) hL hY hLM h_size
  have h_sum (p : ℕ) : ∑ i : K.kept u h, exponent i 0 / p = ∑ k ∈ K.kept u h, exponent k 0 / p :=
    sum_coe_sort (K.kept u h) fun k ↦ exponent k 0 / p
  simpa only [h_sum] using h_cmp

end Radicands

end SiegelZeros
