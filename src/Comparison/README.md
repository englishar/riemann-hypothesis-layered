# `Comparison`: size against divisibility (the bottom layer)

*Library `Comparison` (`src/Comparison/`). Declaration names keep the upstream namespaces (`New.*`); the
folder gives the layer.*

## What this library proves

The final comparison of divisibility against size: a nonzero algebraic number, or a Gram
determinant, cannot be small at every place.

| theorem | statement | file |
|---|---|---|
| `New.TwistedLattice.covolume_add_index_nonneg` | **a twist for each prime**: for a basis of a twisted lattice, `c + 2 δ + n' (b_short + b_denom) + b_volume ≥ 0`, with sizes read through the untwisted map and valuations at each `ι` through a twist allowed at its prime | `Comparison/New/Reduction/Lattices/TwistForEachPrime.lean` |
| `New.TwistedLattice.heightLe_pow_mul_det_gram` | the finite places of a Gram determinant, from the index and the pairing condition | `Comparison/New/Reduction/Lattices/TwistedLattice.lean` |
| `New.intCast_pow_div_two_eq_of_natCast_eq_zero` | **Euler's criterion where `p = 0`**: the shared step of Frobenius on a square root; `New.pow_prime_eq_mul_of_sq_eq` gives `x ^ p = c x` from `x ^ 2 = D` and `D ^ ((p − 1)/2) ≡ c` | `Comparison/Lib/General/NumberTheory/FrobeniusSquareRoot.lean` |
| `New.fischer_det_inequality`, `New.hadamard_det_inequality` | `\|det z\| ≤ \|det z₁₁\| \|det z₂₂\|` and `\|det z\| ≤ ∏ \|z_ii\|` for positive semidefinite `z` | `Comparison/Lib/General/LinearAlgebra/FischerInequality.lean` |

**Who uses it.**
- `Strip`: S1 (`New.Data.covolume_add_index_nonneg_one`, `Strip/New/Strip/Linear.lean`) is the
  untwisted case, proved directly from `heightLe_pow_mul_det_gram` and the product formula.
- `Twist`: Theorem C (`New.Data.integral_forms_long`, `Twist/New/Determinant/Twist/LongForms.lean`)
  applies the twisted comparison with `m`-fold twists.
- `SiegelZeros` (a side library): the Siegel determinant is an instance with one twist per inert
  prime.

Euler's criterion in a ring where `p = 0` is the elementary core of "Frobenius is conjugation at inert
primes". Strip uses it for `√-d` in `ℚ(√-d)` (`New.QuadField.chiK_eq_pow_of_sq_eq_neg`), and SiegelZeros,
through `New.pow_prime_eq_mul_of_sq_eq`, for `√d` and `√e` in `ℤ[√d, √e]`
(`SiegelZeros.Radicands.θ_pow_sub_mem`). `New.pow_prime_eq_legendreSym_mul`, its Legendre-symbol form,
is currently unused.

## Inputs

Mathlib and Tau Ceti only. Nothing here imports `Statements` or any other library of this
repository.

## Contents

- `Lib/Speed.lean`: the instance and `simp` settings that every file of the development uses.
- `Lib/General/Algebra/AdicCompletion.lean`: `PadicPlace` (a p-adic place of ℂ, a ring map `ℂ → ℂ_p`) and
  p-adic valuation rings.
- `Lib/ClassField/Places/ComplexToCp.lean`: `New.complexToCp`, from `ℂ ≃ ℚ̄_p` to `ℂ → ℂ_p`.
- `Lib/General/NumberTheory/FrobeniusSquareRoot.lean`: Euler's criterion in a ring where `p = 0`.
- `Lib/General/LinearAlgebra/`:
  - `FischerInequality.lean`;
  - `GramDeterminant.lean` and `GramDeterminantComp.lean`: Gram determinants, the ultrametric
    bound, and Gram determinants under a linear map.
- `New/Reduction/Lattices/`:
  - `Heights.lean`: heights of families over the pairs `ι`;
  - `TwistedLattice.lean`: twisted lattices, index, covolume and the finite-place bound;
  - `TwistForEachPrime.lean`: the comparison theorem.

Seven files were moved here from `Strip` and `Twist` with no proof changes, only new imports and headers; two
were renamed on the way (`Twist`'s `TwistedLattice.lean` is now `TwistForEachPrime.lean`, and `Twist`'s
`GramDeterminant.lean` is now `GramDeterminantComp.lean`). `FischerInequality.lean` and `ComplexToCp.lean` were split
out of `Strip/Lib/General/LinearAlgebra/MinorProducts.lean` and `Strip/Lib/ClassField/Places/ValuationSubrings.lean`.
`FrobeniusSquareRoot.lean` is new.
