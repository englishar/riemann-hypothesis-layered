# `SiegelZeros`: uniform exclusion of Landau–Siegel zeros

*Library `SiegelZeros` (`src/SiegelZeros/`). Not a default build target: build it with `lake build SiegelZeros`.*

## What this library proves

| theorem | statement | file |
|---|---|---|
| `SiegelZeros.uniform_exclusion` | `∃ c > 0, ∀ q χ, χ.IsPrimitive → χ ≠ 1 → χ.IsQuadratic → ∀ β > 0, L(β, χ) = 0 → c ≤ (1 − β) log q` | `SiegelZeros/Main.lean` |
| `SiegelZeros.exists_le_mul_log_of_large` | the same for `q ≥ Q₀`, by the determinant method alone | same |

This is Theorem 1 of OpenAI, *Uniform exclusion of Landau–Siegel zeros* (1 October 2026). It is stated against
Mathlib's `DirichletCharacter.LFunction`. It adds no new theorem to this repository: the 3/4 strip of `Strip`
(`New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34`) already gives `β ≤ 3/4`, so `(1 − β) log q ≥ (log 3)/4`
for `q ≥ 3`. The point of the library is the proof. In Alpöge's reading it is the same "divisibility against size"
squeeze as the proof of RH, with multiplicity one ("Stepanov without multiplicity", in his words), and here it can be
read in about 2,200 lines. Its last step is a theorem of the proof of RH: the squeeze is an instance of
the twisted comparison `New.TwistedLattice.covolume_add_index_nonneg` of the bottom layer `Comparison`.

**Machine checks.** `#print axioms SiegelZeros.uniform_exclusion` gives `[propext, Classical.choice, Quot.sound]`.
No `sorry`; `leanchecker` passes on every `SiegelZeros` module. No human mathematician has reviewed it, and it has not
been compared line by line with the paper by an independent reviewer.

## Inputs

Mathlib, Tau Ceti and the bottom layer `Comparison`, which `Strip` and `Twist` also import. No module of `Strip`,
`Twist`, `Galois` or `RH` is imported, and nothing imports this library.

- **The twisted comparison.** `New.TwistedLattice.covolume_add_index_nonneg` (`Comparison`), the theorem Theorem C
  uses with `m`-fold twists. S1 in the strips is its untwisted case, proved directly from the same finite-place bound.
- **Frobenius on a square root.** `New.pow_prime_eq_mul_of_sq_eq` (`Comparison`): if `x² = D` in a ring where
  `p = 0`, and `D^{(p−1)/2} ≡ c` mod `p`, then `x^p = c·x`. It rests on `New.intCast_pow_div_two_eq_of_natCast_eq_zero`
  (Euler's criterion where `p = 0`), which the strips use for `√-d`.
- **Lemma 2 (the prime bias)** is Tau Ceti's
  `DirichletCharacter.exists_log_sub_le_sum_primesLE_filter_eq_neg_one_log_div_of_LFunction_eq_zero`
  (`LFunction/PrimeBias.lean`, which cites this paper). It rests on Tau Ceti's Hadamard product for the completed
  Dirichlet `L`-function. We only drop the primes `p ≤ H` (`SiegelZeros/PrimeBias.lean`).
- **The field of `χ`.** Tau Ceti's `IsPrimitive.exists_squarefree_apply_natCast_eq_jacobiSym`: `χ(p) = (d/p)` for a
  squarefree `d ≠ 1` with `|d| ≤ q`. With Mathlib's Euler criterion `legendreSym.eq_pow`.
- **The size of a determinant.** Tau Ceti's `Matrix.norm_det_le_factorial_prod` (`n!` in place of Hadamard's
  `n^{n/2}`; the difference is lower order).
- **Small conductors.** Mathlib's `L(1, χ) ≠ 0` and the continuity of `L(·, χ)`.

## The argument in one paragraph

Let `χ` have a real zero `β` with `δ = (1 − β) log q` small. Then the inert primes (`χ(p) = −1`) carry almost all of
`∑_{p ≤ U} log p / p` (Lemma 2). Put `a = √d`, `b = √e`, and form the determinant `Δ` whose rows are
`(θ^{α₀} σθ^{α₁} στθ^{α₂})` at the `N⁴` points `θ = n₀ + n₁a + n₂b + n₃ab`, chosen greedily by the weight
`α₀ + H(α₁ + α₂)`. An interpolation lemma on the projected box makes `Δ ≠ 0` with degrees `≈ N^{4/3} = U`. At an
inert prime `p > H` the Frobenius acts as a conjugation, `θ^p ≡ σθ` or `στθ` mod `p`, so a change of rows of
determinant `1` makes `Δ` divisible by `p^{∑⌊α₀/p⌋}`. The twisted comparison, with this change of rows as the
twist at `p`, compares the divisibility, `≈ S₁ log U`, with the size of the conjugates,
`≈ (S₁ + S₂) log N = (3/4)(1 + O(1/H)) S₁ log U`. They are incompatible, so `δ` is bounded below.

## Key ideas in reading order

1. **The squeeze.** `SiegelZeros/Squeeze.lean`, `SiegelZeros.Radicands.sum_le_log_factorial_add`:
   `∑_p E_p log p ≤ log M! + (S₁ + S₂) log X`, from (5.1) `norm_map_Δ_le` and Lemma 7, by
   `SiegelZeros/TwistedComparison.lean`: `SiegelZeros.sum_mul_log_le_of_rowChange` is
   `New.TwistedLattice.covolume_add_index_nonneg` for the columns of a square matrix, with one twist per prime
   (`rowChangeLattice`). This is the GRH workbook's §7.4 in Lean.
2. **The endgame.** `SiegelZeros/Main.lean`: `exists_le_mul_log_of_large` combines the squeeze, Lemma 2, Chebyshev's
   bound and Lemma 6, with `H = 450³` and `N = q^{3g}`, `g = 4⌈A⌉ + 12`. The arithmetic of §6 is the real-number lemma
   `SiegelZeros.endgame`. Bounded conductors: `exists_le_mul_log_of_small`.
3. **Frobenius = conjugation at inert primes.** `SiegelZeros/Biquadratic.lean`, `Radicands.θ_pow_sub_mem` (5.2), in the
   ring `ℤ[a, b] ⊆ ℂ`, from `New.pow_prime_eq_mul_of_sq_eq` for `a` and `b`. We take `e = 2` unless `d = 2`, then `e = −1`, so no field has to be excluded.
4. **Lemma 7.** `SiegelZeros/Divisibility.lean`, `Radicands.exists_rowChange`: the binomial row replacement is a
   change of rows `L` with `det L = 1` (`exists_det_eq_one_of_sub_mem_span_lt`), after which row `α` is divisible
   by `p^{⌊α₀/p⌋}`. `Radicands.Δ_mem_pow_mul` is the paper's form, `Δ ∈ p^{E_p} ℤ[a, b]`.
5. **The determinant and Lemma 6.** `SiegelZeros/Determinant/`: the greedy selection (`Greedy.lean`), the kept rows,
   `Δ ≠ 0`, and `S₁ ≥ M h² U / (8·97²)`, `S₂ ≤ 96 M U / h` (`Weighted.lean`).
6. **Lemma 3 (interpolation on a projected box).** `SiegelZeros/Interpolation/`: the nearest-point argument
   (`NearestPoint.lean`: nearest point of `4 conv(S)`, supporting face, Carathéodory, a rational hyperplane through
   the face) and the polynomial part (`Lemma.lean`: dimension count, Nullstellensatz, Lagrange on the face; Corollary 4
   `span_rows_eq_top`).

## How it maps onto the proof of RH

The proof of GRH in `Strip` and `Twist` bounds a weighted prime sum by measuring one algebraic number in two ways.
This library does the same with one value per point instead of jets. Two rows are shared code, marked ✓: the
squeeze is the same theorem, and Frobenius on a square root is the same lemma. The other rows are analogies.

| this library | the proof of RH (`Strip`) |
|---|---|
| the prime bias: the inert primes carry `∑ log p / p` (Lemma 2, `PrimeBias.lean`) | the weight `Λ(n)(1 − χ_K(n))` (`lambdaKResidueClass`, `Strip/New/Reduction/PrimeSums.lean`), which gives the primes inert in `K` weight `2 log p` and the split ones `0` |
| ✓ Frobenius multiplies `√d` by `(d/p)` (`New.pow_prime_eq_mul_of_sq_eq`), so at inert `p` it acts as conjugation, `θ^p ≡ σθ` | the same step, Euler's criterion where `p = 0` (`New.intCast_pow_div_two_eq_of_natCast_eq_zero`), for `√-d` in `ℚ(√-d)` (`New.QuadField.chiK_eq_pow_of_sq_eq_neg`) |
| a change of rows makes `Δ` divisible by `p^{E_p}` (Lemma 7, `Divisibility.lean`) | forced divisibility of CM theta jets at inert primes (`Strip/New/Derivatives/`), with Frobenius on a CM formal group, feeding the index bound of Theorem A |
| the size of `Δ` at every embedding (5.1) | the covolume bound of the short forms (Theorem A, `Strip/New/UpperBound/Size/`) |
| the interpolation lemma makes `Δ ≠ 0` (Lemma 3, §4) | B1: one translate has nearly full rank, so the Gram determinant is nonzero (`Strip/New/Spanning/`) |
| ✓ the squeeze: `New.TwistedLattice.covolume_add_index_nonneg` with one twist per inert prime, the change of rows of Lemma 7 (`TwistedComparison.lean`) | the same theorem with `m`-fold twists in Theorem C (`New.Data.integral_forms_long`, `Twist/New/Determinant/Twist/LongForms.lean`); S1 (`New.Data.covolume_add_index_nonneg_one`, `Strip/New/Strip/Linear.lean`) is the untwisted case, proved directly from the same finite-place bound and not marked ✓ |
| `log N = (3/4) log U` beats `log U` once `S₂/S₁ = O(1/H)` | `h_main` fits the error budget only in a strip, `New.Data.mainAmount_le_budget` |

The last row is where the analogy stops. Here the multiplicity is one, the exponent gap `3/4 < 1` is fixed by the
geometry of the box, and nothing has to be traded against a main term. *(The rows without ✓ are our reading;
they are not Lean-checked, and no human mathematician has reviewed them.)*

## Lib vs New

There is no `Lib`/`New` split. The reusable pieces are `Interpolation/` (Lemma 3, for any `A : ℂ⁴ → ℂ³` whose kernel
meets no rational hyperplane), `Determinant/Greedy.lean`, `det_eq_of_sub_mem_span_lt` and
`TwistedComparison.lean` (any square matrix of algebraic integers made divisible by changes of rows).

## Size

10 modules, 2,932 physical lines, **2,196 code lines** (blank, comment and docstring lines excluded):
`Interpolation` 775 (`Lemma.lean` 464, `NearestPoint.lean` 311), `Main` 353, `Biquadratic` 301, `Determinant` 290,
`TwistedComparison` 205, `Divisibility` 164, `Squeeze` 69, `PrimeBias` 39. Reused rather than written: Tau Ceti's
Lemma 2 with its Hadamard product, the classification of primitive quadratic characters, the determinant bound and
the height calculus; and from `Comparison`, the twisted comparison and Frobenius on a square root.

## Related work

- OpenAI, *Uniform exclusion of Landau–Siegel zeros* (1 October 2026), the source of this library. Not verified by
  us beyond this formalisation.
- B. Green, *On Landau–Siegel zeros* (hexagon 2610.00311), a version with multiplicities. We did not use it.
