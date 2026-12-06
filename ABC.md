# Theorems A, B and C, with their Lean names

*Short statements of the three theorems of the proof, written to be read on their own. Each statement paraphrases
the Lean declaration beside it; when they differ, the Lean is authoritative.
Notation follows Nelson's workbook (*GRH via exercises*, Overview §9 and Ch. 36) where it has a symbol, and
Rubinstein's outline (v1.5, §§9, 12–14) otherwise; the table is in `OVERVIEW.md`. These are written in the
style Will Sawin asked for on the G.R.H. Polymath Zulip (short, precise, one claim each). They are not part of that
effort and have not been reviewed there.*

## Setting

Fix a modulus `q₀` (a multiple of 18480) and a prime `d ≡ q₀/2 − 1 (mod q₀)`; let `K = ℚ(√−d)`. For each large `x`
there are **data** `D` (Lean `New.Data`):
- scales `x < x₁ < b`, `a = x·b`, `L = log b`;
- the CM field `E = K(ζ_{q₁})` with `f` infinite places, split into `Φ_a` (weight `a`), `Φ_b` (weight `b`) and the
  rest (weight `a/x₁`); `κ(τ)` is the weight of the place `τ`;
- the chain length `m`, ranks `k`, `r = k + m − 1` and `t`;
- a finite group `G` of translations (`D.chosenGL`).

The sizes of `m` and `r` are fixed by an exponent profile (`New.ExponentProfile`): for RH, `m ≈ x^{1/2}` and
`r ≈ e⁵⁰ x^{7/2}`, so `k ≈ e⁵⁰ m⁷`.

- **Source.** `S = S_ram`, the ramified source forms on the definite space `X₀` (`D.ramifiedSourceForms`); `S_ℤ ⊂ S`,
  those integral at every `ι : ℂ ≃ ℚ̄_ℓ` (`D.integralRamified`).
- **Target.** The good forms on `Y₀`, of dimension `d_T` (`D.targetForms`, `D.targetDim`).
- **Maps.** `𝔭 : S → target`, the normalised projected Poincaré series, and its translates `g𝔭`
  (`D.normalizedPoincare g`). `Θ_ϑ` is the chain of `m` theta lifts `Y₀ → Y_m` twisted by an `m`-fold twist `ϑ`
  (`D.Θ ϑ`); `Θ₁` is the untwisted chain.
- **Quantities.**
  - `h_main = m·k·h_dir` (`D.mainAmount`), the main amount, with `h_dir` the direction amount (`D.directionAmount`).
    It is never computed: it cancels.
  - `rem` (`D.totalRemainder`), the total remainder of the prime sums.
  - `U = f a L³` (`D.errorUnit`), the error unit.
- **Covolume and index** of a family `y₁, …, y_n` of target forms (`New.TwistedLattice.CovolumeLe`, `IndexLe`):
  - covolume `≤ c` if the Gram determinant of `σΘ₁y` is at most `e^c` for every automorphism `σ` of ℂ;
  - index `≤ δ = Σ_ℓ δ_ℓ log ℓ` if at each `ι` over `ℓ` one `ι`-integral matrix of determinant valuation `≤ δ_ℓ`
    makes the lifts `Θ_ϑ y` integral at `ι` for all twists `ϑ` of conductor prime to `ℓ`.

## Why definite unitary groups, and what it costs

The arithmetic of the proof (lengths, covolumes, divisibility) is measured on **definite** unitary groups, while the
analysis runs on indefinite ones; the seesaw identity (`New.Data.seesaw_identity`) links them. Our exploration of
the code (dependency probes and source reading, refereed by AI agents; the notes are not published) gives this
account of why.

**What definiteness buys.** In the Lean it is a single hypothesis, all signs equal, with two effects. There are no
short vectors (the first minimum is `≥ 1` at every adelic point), and the group at infinity is compact (so the
stabilisers are trivial at a neat level). Together these make three steps elementary:
1. one short-basis bound valid for every class, giving Theorem A's short integral forms (`span_isShort_eq_top`);
2. forms are functions on a finite set, so a chain of lifts is a finite sum, and integrality and divisibility are
   checked term by term (`chainCombination_eq_sum`);
3. the pairing on the definite end of the chain is ℚ-rational, so Theorem C's product formula applies to an
   algebraic Gram determinant (`D.targetLattice`). On a non-compact group the natural pairing takes period values.

**What it does not do.** It does not set the exponent: ½ comes from the costs that are quadratic in `m` (see
below).

**What it costs.** Definite unitary groups exist only over CM fields. So the choice that keeps the arithmetic
elementary is also what ties this route, Galois-free or not, to CM fields, and keeps it from extending to number
fields with no CM structure.

## Theorem A (short forms)

**(a)** The forms `φ ∈ S_ℤ` with `‖σΘ₁(g𝔭 φ)‖² ≤ exp(h_main − m·rem + f a L⁴)` for every `g ∈ G` and every
automorphism `σ` of ℂ span `S`.

> Lean: `New.Data.span_short_integralRamified_eq_top` (`src/Strip/New/Reduction/ShortAndEnough.lean`).

**(b)** For a finite `T ⊂ G`, every family of target forms taken from `⋃_{g ∈ T} g𝔭(S_ℤ)` has index at most
`|T| · dim S · 2U`.

> Lean: `New.Data.indexLe_normalizedPoincare` (`src/Twist/New/Reduction/ShortAndEnough.lean`); for one
> translate, `New.Data.indexLe_of_mem_image_normalizedPoincare` (`src/Strip/New/Reduction/ShortAndEnough.lean`).

*Where it lives:* `Strip`, Galois-free. *Ingredients:* the seesaw identity; forced divisibility of CM theta jets at
inert primes; elementary divisors of a Hecke operator at exceptional primes; the level prime `N`; short bases of the
definite source lattice (Minkowski and weak transference).

## Theorem B (enough forms)

`d_T > 0`, and there is `T ⊂ G` with `|T| · dim S ≤ 5 d_T log(1 + 2b²)` such that the images `g𝔭(S)`, `g ∈ T`,
together span a subspace of dimension at least `(1 − 4/b²) d_T`.

> Lean: `New.Data.enough_forms` (`src/Twist/New/Reduction/ShortAndEnough.lean`), for every profile except
> `strip56` and `strip45`: it needs the main-term scale `k ≳ m⁶` (`New.Filling.HasMainScale`).

*Where it lives:* `Twist`. *Ingredients:* near-isometry and second moment of the Poincaré map (unfolding, Bessel
functions, the remaining terms, the main-term sieve), and equal multiplicities from a simple trace formula.

**Strip variant (B1).** One translate already has rank `≥ (1 − 10 b⁻⁴) dim S` on `S`.

> Lean: `New.Data.le_finrank_range_normalizedPoincare_one` (`src/Strip/New/Strip/Linear.lean`), from the
> near-isometry `New.Data.isNearIsometry_e₀_comp_scaledPoincare`.

## Theorem C (integral forms are long)

If `y₁, …, y_n` are independent target forms with `n ≥ (1 − 4/b²) d_T`, index at most `δ` and covolume at most
`c`, then `c + 2δ ≥ d_T · (h_main − 3 f a L⁴)`.

> Lean: `New.Data.integral_forms_long` (`src/Twist/New/Determinant/Twist/LongForms.lean`), with the hypothesis
> `New.LiftHeightsExist`.

Its proof splits in two. This is Daniel Rui's "TwistyC" cut, and it is the boundary between `Twist` and `Galois`:

- **(Aut) evaluation, Galois-free.** Complete the family to a basis by auxiliary forms. Apply the product formula
  with a twist `θ_ι` chosen for each `ι` (`New.TwistedLattice.covolume_add_index_nonneg`). Write the chain
  determinant `Z(ϑ) = det(Θ_ϑ* Θ_ϑ)` as a constant times a product of single-lift determinants `Z_j(ϑ^j)`
  (`New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`). This reduces Theorem C to:
- **(G) single-lift heights.** There are twists `θ_ι`, one for each `ι`, with small L-value ratios, such that for
  `1 ≤ j ≤ m` the family `Z_j(1)/Z_j(θ_ι^j)` has height at most `d_T (f a L⁴/m − k·h_dir)`.

> Lean: `New.Data.LiftHeights`, `New.LiftHeightsExist` (`src/Twist/New/Determinant/Twist/LongForms.lean`).
> Proved from the Galois input through `New.exists_isRegularFamily_of_galoisInput` and
> `New.RegularTwistsExist.liftHeightsExist` (`Galois/Interface`), with `New.galoisInput` (`Galois/Proof`).

**Strip variant (S1).** At the trivial twist, with no completion: an independent family of index `≤ δ` and covolume
`≤ c` has `0 ≤ c + 2δ`.

> Lean: `New.Data.covolume_add_index_nonneg_one` (`src/Strip/New/Strip/Linear.lean`).

## The main inequality

A, B and C give `m · rem ≤ f a L⁵`. The upper bound (A, B) and the lower bound (C) are both relative to `h_main`,
which cancels.

> Lean: `New.star_inequality` (`src/Twist/New/Reduction/MainInequality.lean`; hypothesis `LiftHeightsExist`).
> Strip version, from A, B1, S1 and `h_main ≤ 3 f a L⁴ − b`: `New.Strip.star_inequality`
> (`src/Strip/New/Strip/Linear.lean`).

From there, `R_{q₀}(x) ≤ C x^{−1/2+ε}` (RH profile) or `≤ C x^{−1/μ+ε}` (strip profiles), and Landau's one-sided
criterion (`New.LFunction_ne_zero_of_primeRemainder_le`) gives the zero-free half-plane. Both steps are one
theorem for every profile, `New.ExponentProfile.HasMainInequality.dirichletL_ne_zero`
(`src/Strip/New/Reduction/OneSidedBound.lean`).

## Where the exponent ½ is set

The prime error is at most `polylog · (1/m + m/x)`: `1/m` is the reward for `m` lifts, and `m/x` is the price of
the costs that grow like `m²`, about `m` per lift. In the proof as written there are three such costs:
- the crystalline loss above ℓ (`Galois/Proof`): every lift has exactly `m` low Hodge–Tate weights, and each is
  charged at every ℓ. That the count is `m` is a theorem of the proof (in Lean it follows from the definitions);
  whether a lift must carry, or be charged for, all `m` of them is open;
- the comparison operator at the archimedean places: an upper bound counting `3m` carrier coordinates per lift,
  not shown to be necessary;
- the level prime `N`. One global `N` is chosen with `m L ≤ log N ≤ 30 m L`
  (`New.Data.log_N_mem_Icc`), and the chain loses at most `2mfb` powers of it
  (`New.Data.gaugeLe_compositeLift_at_N`), so its cost is about `60 m² f b L`, quadratic in `m`, as Rui pointed
  out (`src/Strip/New/UpperBound/Size/Estimates.lean`, `sum_allowedLoss_mul_log_le`). A redesign with a level
  prime used only at the last transition would make this cost linear; it is not built here, and it would not
  move the exponent. Paying `N` at every lift is an artefact of the proof as written.

So the best `m` is about `√x`, and the error is about `x^{−1/2}`. *(Our reading. The budget inequalities are
Lean-checked, and the per-lift charges above have been collected into a small Lean ledger of our own, not part of
this repository; which of these costs are intrinsic to the method is only partly understood.)*
