# Two Lean proofs of RH, role by role

*A comparison of this proof (Levent Alpöge's proof of GRH, with Claude) with OpenAI's proof of the extended
Riemann hypothesis for Dedekind zeta functions ([paper](https://github.com/openai/math), family 384; Lean in
`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/`, written `O/` below, on top of `lean/OAI/NumberTheory/Transcendence/`).
The ideas on each side are their authors'. The comparison is ours: a reading of both Lean trees, row by row, checked
by an independent reader against the source. It is not Lean-checked as a comparison, and neither set of authors has
reviewed it. Our paths are under `src/`; theirs are at `openai/math` commit `0a7d702ba`. Each row names declarations on
both sides; when this page and the Lean differ, the Lean is authoritative.*

## In one paragraph

Both proofs are Stepanov's method moved to ℤ, by their authors' own account: OpenAI's paper says "Our model is
Stepanov's method", and Alpöge calls his argument "a descendant of Stepanov's" (`ABC.md`, "Where the method comes
from"). The remark Alpöge published with the proof ([`remark.pdf`](https://alpo.ge/remark.pdf)) traces the link
further: he read the Siegel argument in OpenAI's earlier work as "Stepanov without multiplicity", and his timeline
starts there, with the multiplicity later supplied by the chain of theta lifts. The Lean bears this out. Both count primes in a Frobenius class with weight about `log p / p`, turn the count
into `m` times a local divisibility, get that divisibility from Frobenius at the counted prime, add multiplicity over `m`
stages, cancel a main term against a size budget, and close with a product formula that lets a local adjustment vary
from place to place. The two proofs differ in how the closing comparison controls its finite-place terms. This proof
closes with a Gram determinant of lifted forms, whose denominators at every prime must be capped, and the Galois input
caps them. OpenAI's closes with a product formula for tensors over a finite set of places chosen by the caller, and its
finite-place terms need no arithmetic input. OpenAI's paper calls the two arguments "very different … even when
specialized to ℚ"; that is accurate about the two components that carry the most weight, which sit on opposite sides of
the closing inequality.

## The shapes

- **OpenAI**, by contradiction (`critical_line_of_comparison`, `O/Comparison/CriticalLine.lean`).
  1. A zero off the line gives a persistent excess in a prime sum (H1).
  2. The excess, Frobenius tags at the counted primes and the product formula bound the gain of every admissible
     tensor (H3, `O/Activation/Theorem.lean`).
  3. A construction gives tensors of arbitrarily large gain (H4). It uses no counted primes, only a digit prime `q`.
- **This proof**, direct (`star_inequality`, then `dirichletL_ne_zero`).
  1. Divisibility at the counted primes buys size (Theorem A).
  2. The product formula, with a twist chosen at each prime, bounds size from below (Theorem C).
  3. There are enough forms (Theorem B).
  4. The main term cancels, and a one-sided bound on the prime sum excludes zeros.

## The roles

Verdicts: **SAME**, the same statement; **ROLE**, the same role with a different statement; **NONE**, no counterpart.

| Role | OpenAI | This proof | Verdict |
|---|---|---|---|
| Theorem proved | `riemannHypothesis` (`O/Main.lean`), from ERH for every number field | `riemannHypothesis` (`Main.lean`), from GRH for Dirichlet L-functions | **SAME**: both are Mathlib's `RiemannHypothesis`, the same definition at both Mathlib pins. In content theirs is larger |
| Zero ⇔ excess in a prime sum | `Primes.PrimeTarget`, proved by `primeTarget` (`O/Primes/`) | `New.LFunction_ne_zero_of_primeRemainder_le` (`Strip/New/Reduction/Zeros/Criterion.lean`) | **ROLE**: Frobenius-class sums, weight ≈ `log p / p`, the same sign of excess |
| Prime sum = `m` × local divisibility | `select_places` (`O/Activation/High/Places.lean`) | `primeSum_eq_sum_localPrimeSum` (`Strip/New/UpperBound/Size/Estimates.lean`) | **ROLE**, the closest pair in role |
| Order-one vanishing at a counted prime | the Frobenius congruence `p ∣ x^p − z` (`Tag.dvd`, `O/Pressure/Tag/Defs.lean`) | Frobenius at an inert `p` acting on `√−d` inside CM theta jets (`eq_map_betaK_pow_iff`, `Strip/Lib/General/NumberTheory/ImaginaryQuadraticField.lean`) | **ROLE**: Frobenius at the counted prime, no Galois representations, on both sides |
| Multiplicity `m` | tags add under products (`Tag.mul_add`; `SpectralAlgebra.product`) | a chain of `m` theta lifts whose exponents add (`IsWeakChainDatum.gaugeLe_chain`) | **ROLE**: additive over `m` stages |
| High power inside the size budget | Frobenius at the digit prime `q` (`pow_fix`, `O/Resonance/Tangent/Boost.lean`) | the chain's norm factorises over the lifts (`Twist/New/Determinant/Chain/NormOfChain.lean`) | **ROLE**, different mechanisms |
| Size | `Admissible.height` (`O/Comparison/Gain.lean`) | Theorem A, `span_short_integralRamified_eq_top` (`Strip/New/Reduction/ShortAndEnough.lean`) | **ROLE**: ours folds the divisibility into the size bound; theirs keeps them apart |
| Main-term cancellation | `seed_surplus` (`O/Activation/High/Seed.lean`): the main term is explicit | `h_main_cancelled` in `star_inequality` (`Twist/New/Reduction/MainInequality.lean`): the main amount cancels between Theorems A and C | **ROLE** |
| Closing comparison | `ColdPrice.ProductFormulaAt`, supplied by `ColdPrice.exists_pf` (`O/Price/`): returns a sample at each place; the caller picks the finite set of places | `New.TwistedLattice.covolume_add_index_nonneg` (`Comparison/New/Reduction/Lattices/TwistForEachPrime.lean`): the caller picks a twist at each place; the theorem charges for it | **ROLE**: a nonzero integral object, a local gauge at each finite place, local sum ≤ archimedean. The quantifiers are opposite |
| Control of the finite-place terms | none needed: uncredited places never enter, and integrality makes credited terms ≤ 0 | `GaloisInput` (`Galois/Interface/New/Interface/Galois/Statement.lean`): at each prime, a twist with capped denominators and ramified ratios | **NONE**: no line of either mechanism corresponds to the other |
| What must survive ("f ≠ 0") | unbounded gain, `gainLowerBound` (`O/Comparison/UnboundedGain.lean`) | non-vanishing of the chain determinant plus Theorem B's dimension count | **ROLE**, weakly |
| Auxiliary primes | the digit prime `q`; an interpolation prime | the field prime `d`, the level prime, the twist places | **NONE**: the primes do unrelated jobs |
| Galois representations | none | `GaloisInput`, proved in `Galois/Proof` | **NONE** |

OpenAI's proof has three further mechanisms with no counterpart here: a change of characteristic, from a bound in
characteristic 0 to one on a functional mod `q` (`Extraction.Law.extract`); auxiliary residues with an allowance
(`LowSensors.Law`); and a second band of primes certified by earlier reads (the boost band of `select_places`). This
proof has one with no counterpart there: removing zeros that are not the target by varying `d`
(`exists_entireL_legendreTwist_ne_zero`, `Strip/Lib/Analytic/QuadraticTwist.lean`).

## What is checked about OpenAI's closing step

Four things, on a build of `openai/math` at `0a7d702ba` (the last from reading its source):

- `ColdPrice.exists_pf` builds, and `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
- Its proof term reaches no Galois, Chebotarev, class-field, Hecke or L-function module. It does use number-field
  heights from Mathlib (the product formula, places, discriminants, adic valuations). So "no arithmetic input" here means
  no Galois-theoretic or L-function input, not no number theory.
- Its proof passes through genuinely three-point widths. The price is a Gaussian mean width; for three points that is the
  half-perimeter, which is less than linking them in pairs (for an equilateral triangle of side 1: 1.5 against 2). That
  the product formula *needs* three points, rather than using them in this proof of it, is not shown.
- The price behind the product formula rests on a diagonal argument. `exists_pf` gets its price from
  `heightObstruction` (`O/Price/TensorHeight.lean`), which needs `NoCrossing`, proved in
  `lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/` by self-simulation: a universal host that simulates any small
  compressor, then diagonalizes against it. That library, with `Transcendence/Shared/Batcher.lean`, is 24.8k lines: about 35% of the
  `exists_pf` closure and 12% of the closure of `O/Main.lean` (1,080 modules, 199.5k lines). Nothing in this proof plays
  that role.

A determinant, the closing object here, has two legs. So the tensor product formula cannot be borrowed as it stands.

## What the Galois input does here

The comparison isolates one thing to say precisely about this proof: what the Galois input is for.

- **Not the main term.** Both pieces of the main amount, the size of the untwisted lift (`jetSize`) and its forced
  divisibility (`primeSum`), are proved without Galois representations, and the main amount is already visible in the
  untwisted rank-one norms: `Explanations/MainAmountEta.lean`.
- **The caps.** At each prime the Galois input supplies a twist whose denominators and ramified L-value ratios are
  small, so that the twisted comparison, in which the main term cancels, is cheap. One twist cannot serve every place:
  `New.Data.no_global_twist_rh` (`Explanations/NoGlobalTwist.lean`).
- **For one lift, less is needed.** For a single lift the denominator clause (`ClearsProjection`) is not needed: the
  comparison Gram is integral outright, by the seesaw `c′_ϑ glue_ϑ* ∘ Θ_ϑ = periodLift`
  (`Explanations/PeriodLiftGram.lean`). The proof uses the chain of lifts, and no chain version is known, so this removes
  nothing from the proof.

Where OpenAI avoid caps by choosing which places enter, this proof pays for every place, and the Galois input is the
payment.

## Sizes

`Galois/Proof` is 107.3k code lines and `Strip` 180.1k (`OVERVIEW.md`). On OpenAI's side the import closure of
`exists_pf` is 241 modules and 70.8k lines, and the construction behind H4 is 33.5k of the 78.1k ERH lines. Neither
distinctive component is the largest part of its tree.
