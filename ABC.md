# The mathematics: the method, and Theorems A, B and C

*The method behind the proof, its notation, and short statements of the three theorems (A, B and C) with their Lean names, written to be read on their own. Each statement paraphrases
the Lean declaration beside it; when they differ, the Lean is authoritative. The notation table is under "Notation".
These are written in the style Will Sawin asked for on the G.R.H. Polymath Zulip (short, precise, one claim each).
They are not part of that effort and have not been reviewed there.*

## Where the method comes from

Alpöge describes the argument as "a descendant of Stepanov's" ([remark](https://alpo.ge/remark.pdf)): Stepanov
proved the Riemann hypothesis for curves over finite fields by building an auxiliary object that vanishes to high
order *m* at many points, bounding its size, and comparing. Over a finite field the multiplicity comes for free, by
differentiating, and the balance gives exactly the square root. Over ℚ one cannot differentiate whole numbers, so
multiplicity is the hard part.

| setting | divisibility from | multiplicity | result | here |
|---|---|---|---|---|
| curves over finite fields (Stepanov) | vanishing at points | m, by differentiating | RH for curves | not formalised |
| ℚ, Chebyshev | every prime in (n+1, 2n+1] divides C(2n+1, n); C(n, k) divides lcm(1, …, n), as p divides C(n, k) at most ⌊log_p n⌋ times | none: one floor per prime | Chebyshev's bounds, ψ(x) ≍ x | Mathlib: `Chebyshev.theta_le_log4_mul_x`, `Chebyshev.psi_ge_of_seven_le` |
| ℚ, OpenAI's Siegel-zero proof | prime powers at inert primes, Frobenius acting as conjugation | 1 | no Siegel zeros | `SiegelZeros` |
| ℚ, this proof | the same, through CM theta values | m ≈ √x, from a chain of m theta lifts | GRH | `Strip`, `Twist`, `Galois` |

*(Our summary of Alpöge's remark and of the two proofs; not Lean-checked.)*

Chebyshev's bounds sit at the bottom of this ladder, in Mathlib. The prime number theorem is also in Mathlib
(`Chebyshev.tendsto_psi_div_atTop`), but by an analytic route (Wiener–Ikehara), not by divisibility against size.

**Multiplicity in Weil's language.** Alpöge has also phrased the argument through Weil's self-pairing `W(h) = Σ_ρ
ĥ(ρ)·ĥ(1 − ρ)` (`ĥ` the Mellin transform of `h`; `W(h) ≥ 0` under RH): item 6 of the timeline in his Remark says that
positivity of `W` on `1_(0,1] + X^η·1_(0,1/X]` gives `Re s > 1 − η` (COMMUNITY.md §3, "Remark"; see also "A post by
L.A."). Written out, on two nested scales `W` is a binary quadratic form: `W(1_(0,1] + c·1_(0,1/X]) = C₀(1 + c²/X) +
(2c/X)·S(X)`, with `S(X) = Σ_ρ X^ρ/(ρ(1 − ρ))` and `C₀ = 2 + γ − log 4π`. Positivity at `c = ±m` reads `±S(X) ≥
−(C₀/2)(X/m + m)`: Stepanov's trade-off, best at `m ≈ √X`. If it held at `m = X^θ` for all large `X`, Landau's
theorem would give no zeros in `Re s > 1 − min(θ, 1 − θ)`, the same dependence on the chain length as here.
Positivity is assumed in this remark, not proved. The match with the chain's budget is structural only; any budget of
the form `X/m + m` has it. *(The family is Alpöge's; the explicit form and the two-sided statement are our
calculation, checked numerically against the first 3000 zeros and prime powers up to 10⁹, and AI-refereed; not
Lean.)*

## Setting

Fix a modulus `q₀` (a multiple of 18480) and a prime `d ≡ q₀/2 − 1 (mod q₀)`; let `K = ℚ(√−d)`. For each large `x`
there are **data** `D` (Lean `New.Data`):
- scales `x < x₁ < b`, `a = x·b`, `L = log b`;
- the CM field `E = K(ζ_{q₁})` with `f` infinite places, split into `Φ_a` (weight `a`), `Φ_b` (weight `b`) and the
  rest (weight `a/x₁`); `κ(τ)` is the weight of the place `τ`;
- the chain length `m`, ranks `k`, `r = k + m − 1` and `t`;
- a finite group `G` of translations (`D.chosenGL`).

The sizes of `m` and `r` are fixed by an exponent profile (`New.ExponentProfile`): for RH, `m ≈ x^{1/2}` and
`r ≈ e⁵⁰ x³`, so `k ≈ e⁵⁰ m⁶`.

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

## Notation

We use the names of Nelson's workbook (*GRH via exercises*, Overview §9 and Ch. 36) where it has one, and
Rubinstein's outline (v1.5, §§9, 12–14) otherwise.

| meaning | symbol here (workbook) | Rubinstein | Lean |
|---|---|---|---|
| modulus, prime, quadratic field, character | `q₀`, `d`, `K = ℚ(√−d)`, `χ_K` | same | `P.q₀`, `P.d`, `chiK d` |
| prime-sum remainder | `R_{q₀}(y)` | `R_{q₀}(x)` | `New.primeRemainder d q y` |
| cut-offs, scale, long order, `log b` | `x`, `x₁`, `b`, `a = xb`, `L = log b` | `x`, `x₁`, `b`, `a`, `log b` | `D.x`, `D.x₁`, `D.b`, `D.a`, `D.logB` |
| CM field, number of infinite places, place sets | `E = K(ζ_{q₁})`, `f`, `Φ_a`, `Φ_b` | same | `D.E`, `D.f`, `D.aPlaces`, `D.bPlaces` |
| weight of a place | `κ(τ)` | `κ(σ)` | `D.weight τ` |
| chain length, ranks | `m`, `r`, `k = r + 1 − m`, `t`, `n_j` | `m`, `r`, `k`, `t` | `D.m`, `D.r`, `D.k`, `D.t`, `D.n j` |
| levels | `M = p₀p₁`, `N` | `M`, `N` | `D.M`, `D.N` |
| direction amount, main amount | `h_dir`, `h_main = m k h_dir` | `h_main` (= `h`) | `D.directionAmount`, `D.mainAmount` |
| total remainder | `rem` | `rem` | `D.totalRemainder` |
| error unit, denominator budget | `U = f a L³`, `B = U/(mk)` | `E₀` | `D.errorUnit`, `D.denominatorBudget` |
| one twist, a family of twists | `ϑ`, `θ = (θ_ι)` | `ξ`, `ξ_ι` | `ϑ : D.MFoldTwist`, `θ : PrimePadicIso → D.MFoldTwist` |
| source forms, target dimension | `S`, `S_ram`, `d_T` | `S`, `S_ℤ`, `D` | `D.SourceForm`, `D.ramifiedSourceForms`, `D.targetDim` |
| chain determinant, single-lift determinant | — | `Z(ξ)`, `Z_j(ξ^j)` | `D.chainDeterminant`, `D.liftDeterminant` |
| height bound | (word only) | height | `HeightLe` (Tau Ceti) |
| Theorems A, B, C; main inequality | named (Thm 63.3.2, 39.4.2, 82.1.1; Thm 38.1.1) | (A), (B), (C); (M) | see Theorems A, B and C below |

The workbook column was read from its Overview §9 and Chapters 8, 36 and 38 (version of 3 Dec 2026). The RH
profile here (`ExponentProfile.rh`; see Setting) is not the workbook's `x⁵ ≤ r ≤ 3x⁵`.

## Why definite unitary groups, and what it costs

The arithmetic of the proof (lengths, covolumes, divisibility) is measured on **definite** unitary groups, while the
analysis runs on indefinite ones; the seesaw identity (`New.Data.seesaw_identity`) links them. Our reading of the
code, with a dependency probe run on this tree (`scripts/probes/DefiniteGroups.lean`, output beside it), gives
this account of why.

**What definiteness buys.** In the Lean it is a single hypothesis, all signs equal, with two effects. There are no
short vectors (the first minimum is `≥ 1` at every adelic point), and the group at infinity is compact (so the
stabilisers are trivial at a neat level). Together these make three steps elementary:
1. one short-basis bound valid for every class, giving Theorem A's short integral forms (`span_isShort_eq_top`);
2. forms are functions on a finite set, so a chain of lifts is a finite sum, and integrality and divisibility are
   checked term by term (`chainCombination_eq_sum`);
3. the pairing on the definite end of the chain is ℚ-rational, so Theorem C's product formula applies to an
   algebraic Gram determinant (`D.targetLattice`). On a non-compact group the natural pairing takes period values.

**What it does not do.** It does not set the exponent: ½ comes from the costs that are quadratic in `m` (see below).
Nor, on our reading, is it forced by the method. The two effects can separate: a unitary group can be anisotropic and
still non-compact at a real place, and then the first-minimum bound survives but forms are no longer functions on a
finite set. Finiteness of the class set alone is not what definiteness buys: by Borel's theorem it holds for any
reductive group. On a non-definite group the same three steps would need integral models, period relations for the
pairing, and (with cusps) slope or arithmetic Hilbert–Samuel estimates; this is argued from general theory, and we
have carried none of it out. Alpöge's original archive contains a large arithmetic Hilbert–Samuel library; we have
not checked what it is used for there, nor whether the final theorems depend on it. This edition reaches none of it
(`src/Strip/README.md`, "Hilbert–Samuel"). Definiteness is the choice that keeps the arithmetic elementary. *(Our
reasoning, AI-refereed, not Lean; the archive was searched by module name only.)*

**What it costs.** Definite unitary groups exist only over CM fields. So the choice that keeps the arithmetic
elementary is also what ties this route, Galois-free or not, to CM fields, and keeps it from extending to number
fields with no CM structure.

## Principle U: classical inputs in uniform form

The comparison at the end of the proof is the product formula, which sums `log |·|_v` over every place `v`. The
parameters (rank, degree, weights) also grow with `x`. So a classical theorem helps only in a form that is
**uniform, explicit, and integral at every prime at once**: a bound that holds "for ℓ large", or with a constant
that depends on ℓ or on the conductor, leaves a term the product formula cannot control. We call this Principle U.
It is why many borrowed theorems in `Lib` look bespoke: some are stronger than the textbook in uniformity, and some
are *weaker* than the textbook, keeping only what the product formula reads. Four examples:
- **One integer for every ℓ.** `New.Selmer.OddClassSpec N t E X`
  (`src/Galois/Interface/New/Congruences/FirstOrder/TraceRelations.lean`) asks for a single `X`, at most `2 ^ (4 (N +
  t + 3) ^ 27) h_E`, whose `ℓ`-adic valuation bounds the length of the odd classes at every prime `ℓ`. The Galois
  input supplies it as the field `New.GaloisInput.oddClasses`, and the denominator budget uses its size.
- **Weaker than the textbook.** `New.Variety.Model.exists_galois_rep` (`src/Galois/Proof/Lib/Shimura/Eigenspace.lean`)
  attaches a Galois representation of undetermined dimension whose Frobenius is killed by the Hecke polynomial only
  at the safe places, with Hodge–Tate weights controlled at one embedding only.
- **Uniform in the conductor.** `New.Exchange.exists_equalRankThetaRatio_eq_const`
  (`src/Strip/New/Determinant/Exchange/TheoremForPartners.lean`), in the exchange identity of Siegel–Weil type: one
  nonzero constant `C` serves every split tame character of the given weight, whatever its set of ramified places.
- **Chowla–Selberg, read one-sidedly.** `New.CMLattice.chowla_selberg` (`src/Strip/Lib/CM/ChowlaSelberg.lean`)
  gives a number `u`, a unit at every `p`, such that every Galois conjugate of the CM lattice, scaled by the
  matching conjugate of `u`, has one and the same area. So every conjugate of the jet scale has the same size,
  `Ω^{-1/2}`. The exact value of `Ω`, `exp (γ − Re L′/L(1, χ_K)) · 2π / rd_E`, is used only to prove
  `0 < Ω ≤ 1` and `b²⁰ ≤ M/Ω ≤ b²³`. The strip reads the equal sizes only as an upper bound, and reads the unit
  only as `p`-integrality of the jet scale. `New.Parameters.cmScale_strip_input`
  (`src/Explanations/CMScale.lean`) states exactly those two facts. The Galois input reads the equality itself,
  because the sizes of the Hecke L-value ratios are computed through the same scale
  (`New.Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul`). So both halves of the proof rest on this
  one CM size.

*(Our reading; the four statements are Lean. A graded table of the classical inputs, made for Sernau's readable
edition, is in `notes/ARCHITECTURE.md` §5b.)*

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

The size estimate itself (`New.Data.weylNormSq_compositeLift_le`) is algebraic: finite class sums and theta-function
jets. It uses neither Siegel–Weil nor the Rallis inner product formula. The Rallis inner product formula and the
non-vanishing of lifts enter only through Theorem C. *(A closure probe, `scripts/probes/ConstantClosure.lean`, run
on this tree: output in `scripts/probes/ConstantClosure.out`.)*

## Where the multiplicity lives in the Lean

The chain's multiplicity is divisibility that adds up lift by lift.
- **The target.** `New.Data.gain` (`src/Strip/New/UpperBound/Size/ShortColumns.lean`) is the divisibility asked of
  the chain at a prime `p`. It is `m` times a per-lift amount, built from the prime sums (`New.Data.localPrimeSum`)
  `s_p(y, σ) = v(π_p) Σ_{e ∈ I_p} (y/p^e − w(u(−p^e)σ))⁺`.
- **One lift.** `New.Data.le_divisibilityBound` (`src/Strip/New/UpperBound/Divisibility/JetExponent.lean`) shows
  that, for non-split `p < x₁`, the divisibility bound of each lift is at least `gain p / m`, less collision and
  logarithmic losses. This is the step that plays the part of vanishing to order one more.
- **The chain.** `IsWeakChainDatum.gaugeLe_chain` (`src/Strip/New/UpperBound/Divisibility/ChainValuation.lean`)
  composes the lifts. If lift `j` multiplies gauges by at most `p^{r_j}`, the chain multiplies them by at most
  `p^{Σ r_j}`, so the exponents add.

The divisibility itself comes from CM theta functions at inert primes (`src/Strip/Lib/CM/`).
- **Self-contained.** That library and everything it imports, about 24,000 lines, use nothing from the argument in
  `src/Strip/New`.
- **Checked by computation, outside Lean.** On jets of a CM theta function at inert primes, one lift attains the
  predicted divisibility to within one, and composites of two or three lifts attain the sum of the single-lift
  gains (exactly in 18 of the 20 tested composites through increasing ranks, one more in the other 2), with no
  systematic bonus. This is a computation, not Lean-checked: `scripts/probes/cm_two_lifts/` (PARI/GP for the
  jets, Python for the lifts), run for this edition, with its output `two_lifts.out`.

## Theorem B (enough forms)

`d_T > 0`, and there is `T ⊂ G` with `|T| · dim S ≤ 5 d_T log(1 + 2b²)` such that the images `g𝔭(S)`, `g ∈ T`,
together span a subspace of dimension at least `(1 − 4/b²) d_T`.

> Lean: `New.Data.enough_forms` (`src/Twist/New/Reduction/ShortAndEnough.lean`), for the profiles `rh` and
> `strip` only: it needs the main-term scale `k ≳ m⁶` (`New.Filling.HasMainScale`), which excludes `strip56` and
> `strip45`, and the full-scale class `ExponentProfile.IsFullScale`, which excludes `strip34`.

*Where it lives:* `Twist`. *Ingredients:* near-isometry and second moment of the Poincaré map (unfolding, Bessel
functions, the remaining terms, the main-term sieve), and equal multiplicities from a simple trace formula.

*Why it holds.* Theorem B is a covering argument for a near tight frame. The Poincaré map is almost an isometry, and
the Hilbert–Schmidt second moment of its translates is almost as small as Cauchy–Schwarz allows. Together these say
that, for any space of target forms with share `α` of the dimension, some translate meets it in at most about a `(1 +
α)/2` share of the source (`New.Data.isSpread_goodPoincare`). So each new translate fills a fixed share of what is
still missing, and a greedy choice of about `(d_T / dim S) · log b` translates fills all but `2/b²`
(`TauCeti.IsSpread.exists_card_mul_finrank_le_and_le_finrank_biSup_range`); passing to the ramified source forms
costs another `2/b²`. The number theory is in the two analytic inputs and in the bound on `d_T` from equal
multiplicities; the condition `k ≳ m⁶` is paid by the second moment's main-term sieve alone. *(Our reading of the
Lean, AI-refereed.)*

**Strip variant (B1).** One translate already has rank `≥ (1 − 10 b⁻⁴) dim S` on `S`.

> Lean: `New.Data.le_finrank_range_normalizedPoincare_one` (`src/Strip/New/Strip/Linear.lean`), from the
> near-isometry `New.Data.isNearIsometry_e₀_comp_scaledPoincare`.

## Theorem C (integral forms are long)

If `y₁, …, y_n` are independent target forms with `n ≥ (1 − 4/b²) d_T`, index at most `δ` and covolume at most
`c`, then `c + 2δ ≥ d_T · (h_main − 3 f a L⁴)`.

> Lean: `New.Data.integral_forms_long` (`src/Twist/New/Determinant/Twist/LongForms.lean`), with the hypothesis
> `New.LiftHeightsExist`.

Its proof splits in two, an evaluation part and a Galois part. This is Daniel Rui's "TwistyC" cut (its cleanest public
statement is his post on the G.R.H. Polymath Zulip), and it is the boundary between `Twist` and `Galois`:

- **(Aut) evaluation, Galois-free.** Complete the family to a basis by auxiliary forms. Apply the product formula
  with a twist `θ_ι` chosen for each `ι` (`New.TwistedLattice.covolume_add_index_nonneg`). Write the chain
  determinant `Z(ϑ) = det(Θ_ϑ* Θ_ϑ)` as a constant times a product of single-lift determinants `Z_j(ϑ^j)`
  (`New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`). This reduces Theorem C to:
- **(G) single-lift heights.** There are twists `θ_ι`, one for each `ι`, with small L-value ratios, such that for
  `1 ≤ j ≤ m` the family `Z_j(1)/Z_j(θ_ι^j)` has height at most `d_T (f a L⁴/m − k·h_dir)`.

> Lean: `New.Data.LiftHeights`, `New.LiftHeightsExist` (`src/Twist/New/Determinant/Twist/LongForms.lean`).
> Proved from the Galois input through `New.exists_isRegularFamily_of_galoisInput` and
> `New.RegularTwistsExist.liftHeightsExist` (`Galois/Interface`), with `New.galoisInput` (`Galois/Proof`).

**Why the twist varies with `ι`.** The height in (G) reads each member `Z_j(1)/Z_j(θ_ι^j)` only at its own `ι`.
When the twists vary, the members are different numbers, and the product formula does not tie them together. With a
single global twist the family is one algebraic number, which cannot be small at every finite place without being
correspondingly large at infinity. The product formula then turns the negative height that (G) asks for into an
archimedean gap: the twisted determinant would have to be smaller by about `d_T · k · h_dir` in the log, per lift. At
the trivial twist this is the budget `h_main ≲ f a L⁴` (`New.Data.mainAmount_le_budget`, which has a constant 3),
which the strip profiles meet and the RH profile does not; that is why the strips can use S1 and RH needs (G). In the
Lean, the dependence on `ℓ` sits in the Galois input (`GaloisInput.twisting`: for each `ℓ` there is a twist), not
in the sharpness lemma, which holds with one constant for every twist
(`exists_isTestForm_le_norm_inner_trivialLift`).

For the main pairs this is proved: on the RH profile, no single global twist makes the family regular. A global twist
that passes the candidate's coprimality condition is unramified, so each twisted main-pair value is an untwisted
value of another pair; every Galois conjugate of the ratio is then within `e^{±8f}` (two Euler products at `z ≥ 2`),
far too small for the gap the product formula demands. Ramified twists are excluded by the coprimality condition, not
by size. On the strip profiles the gap condition fails and the argument does not apply, as it should: there the
trivial twist works. For the full determinants (the
comparison-operator factors and three factors at `z′ = 1`) it is still our argument, not proved, and we give no
count of how many twists suffice. *(Our exploration. The main-pair statement is proved in Lean as
`New.Data.no_global_twist_rh` (`src/Explanations/NoGlobalTwist.lean`, library `Explanations`, not part of the proof):
no hypotheses beyond the RH profile, standard axioms only, refereed by AI agents.)*

**Strip variant (S1).** At the trivial twist, with no completion: an independent family of index `≤ δ` and covolume
`≤ c` has `0 ≤ c + 2δ`.

> Lean: `New.Data.covolume_add_index_nonneg_one` (`src/Strip/New/Strip/Linear.lean`).

What Theorem C shares with the Siegel proof, in Lean, is the ending. The Siegel proof (with one twist per inert
prime) and Theorem C (with `m`-fold twists) both finish with the twisted comparison
`New.TwistedLattice.covolume_add_index_nonneg` of `Comparison`. The strips' S1 is the untwisted case, proved directly
from the same finite-place bound (`New.TwistedLattice.heightLe_pow_mul_det_gram`) and the product formula. Both
proofs also use one lemma from `Comparison`, Euler's criterion in a ring where `p = 0`
(`New.intCast_pow_div_two_eq_of_natCast_eq_zero`), which is how Frobenius acts on square roots. The rest of the
correspondence (the prime weights, the source of the divisibility) is an analogy, laid out row by row in
`src/SiegelZeros/README.md`. Nelson's GRH workbook (§7.4, as of December 2026) makes the same point on paper.
Alpöge's remark also says that once they saw "multiplicity 2 on O(2, n)" from an automorphic determinant, they knew
the method would work. We read this as the m = 2 case of the same trade-off (our reconstruction, not
machine-checked; we could not rebuild the O(2, n) construction).

## The main inequality

A, B and C give `m · rem ≤ f a L⁵`. The upper bound (A, B) and the lower bound (C) are both relative to `h_main`,
which cancels. The proof is a few lines, following `New.star_inequality`. Write `err` for errors of size
`O(f a L⁴)` (note `log(1 + 2b²) ≈ 2L`).

1. **A family.** Take `T ⊂ G` from B. By A (a) the short integral forms span `S`, so their images under `g𝔭`,
   `g ∈ T`, contain independent target forms `y₁, …, y_n` with `(1 − 4/b²) d_T ≤ n ≤ d_T`.
2. **Its covolume, from above.** Each `y_i` is short (A (a)), so by Hadamard's inequality its log-covolume is at most
   `n (h_main − m·rem + err)`.
3. **Its index, from above.** A (b), with B's bound on `|T| · dim S`, gives index at most `d_T · err`.
4. **C, from below.** The same family has log-covolume plus twice its index at least `d_T (h_main − err)`.
5. **The main term cancels.** Since `n ≤ d_T` and `h_main ≥ 0` (`New.Data.mainAmount_nonneg`), steps 2–4 leave
   `n · m · rem ≤ d_T · err`, with no `h_main` in it. So `h_main` enters only through A (a) and C, and is never
   computed.
6. **Divide.** `n ≥ d_T / 2`, so `m · rem ≤ 2 err ≤ f a L⁵`.

Given A and B, every step except 4 is bookkeeping; step 4 is Theorem C. Its engine is the product formula
(`New.TwistedLattice.covolume_add_index_nonneg`): a nonzero algebraic number cannot be small at every place at once.
Here the number is a (twisted) Gram determinant of the family; its archimedean sizes are the covolumes and its finite
sizes are controlled by the index. The strips' S1 is the untwisted case, `0 ≤ covolume + 2 · index`; Theorem C
sharpens it, through the twists and the Galois input, to `d_T (h_main − err)`.

> Lean: `New.star_inequality` (`src/Twist/New/Reduction/MainInequality.lean`; hypothesis `LiftHeightsExist`).
> Strip version, from A, B1, S1 and `h_main ≤ 3 f a L⁴ − b`: `New.Strip.star_inequality`
> (`src/Strip/New/Strip/Linear.lean`).

From there, `R_{q₀}(x) ≤ C x^{−1/2+ε}` (RH profile) or `≤ C x^{−1/μ+ε}` (strip profiles), and Landau's one-sided
criterion (`New.LFunction_ne_zero_of_primeRemainder_le`) gives the zero-free half-plane. Both steps are one
theorem for every profile, `New.ExponentProfile.HasMainInequality.dirichletL_ne_zero`
(`src/Strip/New/Reduction/OneSidedBound.lean`).

**Windows or every large x.** Here the criterion differs from Alpöge's original. His criterion
(`Deduction.zeroFree_of_rpow_window`, in his published archive) needs the prime bound only on windows `[Y, Y^{1+δ}]`,
and at each scale his proof avoids a bounded but scale-dependent exceptional set (`UpperTheory.V.Win.window`, whose
bound rests on Ferrero–Washington). Sernau's criterion, used here, builds a quadratic twist by an auxiliary prime `d`
into the weight and needs every large `x`; no exceptional set, and no Ferrero–Washington. *(Our check of both
sources.)*

## Where the arithmetic enters

Information about zeros inside the critical strip enters only through two identities about the weight
`Λ(n)(1 − χ_K(n))`:
- its Dirichlet series is a character mean of Dirichlet `L′/L` (`New.LSeriesHasSum_lambdaKResidueClass`,
  `src/Strip/New/Reduction/Zeros/PrimeError.lean`), which rests on the Euler product;
- its prime sums are the divisibility asked of CM jets at inert primes and at `d`
  (`New.Data.primeSum_eq_sum_localPrimeSum`, `src/Strip/New/UpperBound/Size/Estimates.lean`), which rests on `Λ`
  being supported on prime powers and `χ_K` being multiplicative.

So the argument can only exclude zeros of products of Dirichlet L-functions. The Davenport–Heilbronn function has a
functional equation of the right shape and zeros off the line, but it is not such a product: the coefficients of its
`−f′/f` are not supported on prime powers (the first exception is at `n = 6`). The argument says nothing about it.

A real zero `β₀ > 1 − 1/μ` of an untwisted `L(s, ψ)` would add `x^{β₀−1}/(φ(q₀) β₀ (1 − β₀))` to the prime remainder
(`New.isPolar_primeRemainder`) and so eventually break the one-sided bound of the main inequality. Zeros of twisted
L-functions push the remainder down, which an upper bound cannot see; the proof handles them through the choice of the
auxiliary prime `d` and by varying the modulus. The upper-bound half (A, B, C) uses no information about zeros inside
the strip. It does use L-functions at and to the right of `s = 1`: Euler products in `Re s > 1`, `L(1, χ_K) ≠ 0`, and
the constant term of ζ at 1. *(Our reading, with probes run on this tree: the closure probe
`scripts/probes/ArithmeticEntry.lean`, mutations replacing `Λ` or `χ_K` in the weight by opaque stand-ins
(`scripts/probes/mutations/`), and a numerical check of the Davenport–Heilbronn coefficients
(`scripts/probes/numerics/dh_logderiv.py`); outputs beside each.)*

## The outside inputs, by origin

The READMEs are organised by layer, and an input that feeds more than one layer is easy to miss there. Here are
the inputs from outside the argument, each with the statement the proof actually uses and where it uses it.
- **The Chowla–Selberg scale** (`src/Strip/Lib/CM`). The strip uses only an upper bound on every conjugate's size and
  `p`-integrality at every `p`: `New.Parameters.cmScale_strip_input` (`src/Explanations/CMScale.lean`). The Galois
  side uses the equality itself: `New.Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul`
  (`src/Galois/Interface/New/OneLift/HeckeValues/AlgebraicPartSize.lean`). It is one size, used on both sides; see
  Principle U above.
- **Class field theory** (`src/Strip/Lib/ClassField`). Used by the strip for the CM splitting characters:
  `New.nonempty_splittingChar` (`Global/CMSplittingCharacters.lean`, after Weil), reached through the global and
  local Artin maps and the local invariant map (`src/Strip/README.md`, Notes).
- **L-functions at and to the right of `s = 1`**. Euler products in `Re s > 1`, `L(1, χ_K) ≠ 0` and the constant term
  of ζ at 1, entering through `New.LSeriesHasSum_lambdaKResidueClass` and `New.Data.primeSum_eq_sum_localPrimeSum`;
  see "Where the arithmetic enters".
- **The Galois input** (`src/Galois/Interface/New/Interface/Galois/Statement.lean`). Used only above the strip, as
  the five fields of `New.GaloisInput`: `attached`, `attached_mainPair`, `twisting`, `ribet` and `oddClasses`. They
  are consumed by `New.exists_isRegularFamily_of_galoisInput` (`Galois/Interface`) and proved as `New.galoisInput`
  (`Galois/Proof`).

## Where the exponent ½ is set

The prime error is at most `polylog · (1/m + m/x)`: `1/m` is the reward for `m` lifts, and `m/x` is the price of
the costs that grow like `m²`, about `m` per lift. In the proof as written there are three such costs:
- the crystalline loss above ℓ (`Galois/Proof`): every lift has exactly `m` low Hodge–Tate weights, and the Lean
  charges each of them at every ℓ. That the count is `m` is a theorem of the proof (in Lean it follows from the
  definitions: `countP_low_weights_descentPair`,
  `Galois/Proof/New/Congruences/GaloisRepresentations/RowsFromEigensystems.lean`). The charge needs that count only
  at a middle range of primes (about `2b/h³ < ℓ ≤ 10b/h`); elsewhere the factor `m` is a rounding up (see
  `src/Galois/Proof/README.md`, step 9), and the cost stays of order `m` per lift. Whether a lift must carry all
  `m` low weights is open;
- the comparison operator at the archimedean places: an upper bound counting `3m` carrier coordinates per lift,
  not shown to be necessary;
- the level prime `N`. One global `N` is chosen with `m L ≤ log N ≤ 30 m L`
  (`New.Data.log_N_mem_Icc`), and the chain loses at most `2mfb` powers of it
  (`New.Data.gaugeLe_compositeLift_at_N`), so its cost is about `60 m² f b L`, quadratic in `m`, as Rui pointed
  out (`src/Strip/New/UpperBound/Size/Estimates.lean`, `sum_allowedLoss_mul_log_le`). A redesign with a level
  prime used only at the last transition would make this cost linear; it is not built here, and it would not
  move the exponent. Paying `N` at every lift is an artefact of the proof as written.

The three are different kinds of `m`: the first is a count, the second an upper bound, and the third an artefact.
Not every visible factor of `m` is a cost, either: the sharpness multiplier is charged as `2 f m b` per lift, but a
bound with no `m` in it, `2 f b L²`, is also available (`New.Data.norm_map_mul_intVacuum_le_sharp`,
`src/Explanations/SharpnessMultiplier.lean`, outside the proof). The Galois input does not set the exponent. The comparison
operator is Galois-free and already costs about `m` per lift, and the Galois input only keeps the ℓ-adic denominators
and ramified L-value ratios at the same order. Without the twists and the Galois input, the chain alone reaches
`3/4` (see `OVERVIEW.md`).

So the best `m` is about `√x`, and the error is about `x^{−1/2}`. *(Our reading. The budget inequalities are
Lean-checked, and the per-lift charges above are collected, from the proof's own definitions, in the ledger
`src/Explanations/LiftCost.lean` (library `Explanations`, outside the proof); which of these costs are intrinsic
to the method is only partly understood.)*
