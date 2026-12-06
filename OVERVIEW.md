# Overview of the layered edition

*The front page is [README.md](README.md); this is the full account.*

This repository holds the Lean 4 proof of the Riemann hypothesis and of GRH for Dirichlet L-functions, reorganised
so that it reads in order, from the foundations to the main theorem. The proof is Levent Alpöge's, with Claude.
The code is Sernau's readable edition, as maintained by the community in
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis), which
remains the authoritative proof. This is an independent edition, not a submission: nothing here has been offered
upstream. Most of the work was done by Claude agents directed by the repository owner. Nothing here has been
reviewed by a human mathematician.

What we added on top of the community proof:
- the **layered refactor**: one Lean library per layer; no library imports a later one, and each library
  builds with the later ones absent;
- **Galois-free zero-free strips** `Re s > 3/4` (also 4/5, 5/6 and 6/7) for ζ and every Dirichlet L-function;
- the corollary **Λ ≤ 1/8** for the de Bruijn–Newman constant, through Peter W. Murphy's Lean conversion;
- an explicit **Galois interface**: the proof's input from Galois representations is five named facts;
- a bottom layer **`Comparison`**: the twisted comparison of divisibility against size that ends Theorem C and
  the Siegel-zero proof (the strips use its untwisted form), stated once and imported by `Strip` and `Twist`;
- a Lean proof of **OpenAI's exclusion of Landau–Siegel zeros** (side library `SiegelZeros`), whose last step is an
  instance of that comparison.

**Base.** Community `main` at c8c3fcf76 (3 Dec 2026), with Tau Ceti pinned at 1fb0789b, Mathlib at 31ce06e and Lean
v4.37.0-rc1 (`lakefile.toml`, `lake-manifest.json`).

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

What the Siegel proof and the proof of RH share in Lean is the ending. The Siegel proof (with one twist per inert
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

**Where the multiplicity lives in the Lean.** The chain's multiplicity is divisibility that adds up lift by lift.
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
  predicted divisibility to within one, and two lifts attain exactly the sum. This is *our computation*: it is not
  Lean-checked, and its script is not in this repository.

Chebyshev's bounds sit at the bottom of this ladder, in Mathlib. The prime number theorem is also in Mathlib
(`Chebyshev.tendsto_psi_div_atTop`), but by an analytic route (Wiener–Ikehara), not by divisibility against size.

## The proof in one page

This is the order in which the proof runs, the way most public accounts tell it. The rest of this file then
looks at the same proof two other ways: by what each layer depends on, and by its three main claims, Theorems A,
B and C (`ABC.md`).

The model is Chebyshev's: every prime between n and 2n divides the binomial coefficient C(2n, n), yet
C(2n, n) < 4ⁿ, so those primes cannot be too many. Divisibility forced by primes, against a bound on size, gives
an inequality about primes. The method is in the spirit of Stepanov's proof of the Riemann hypothesis for curves
over finite fields.

1. **Reduce to a one-sided bound.** By a criterion going back to Landau, it is enough to bound a weighted sum of
   primes, `R(x)`, from *above* by `x^{−1/2+ε}`. (`Strip/New/Reduction/Zeros/Criterion.lean`,
   `Strip/New/Reduction/OneSidedBound.lean`.) The sum counts the primes inert in an auxiliary imaginary quadratic
   field K (weight `2·log p`, odd powers only) and its one ramified prime, and none of the split ones. As a
   Dirichlet series this weight `Λ(n)(1 − χ_K(n))`, on the progression the proof uses, is a combination of
   Dirichlet `L′/L`, and an upper bound on it controls the zeros of the untwisted `L(s, ψ)`. The twisted
   `L(s, ψχ_K)` push the sum the other way; K is chosen, for each region, so that they have no zeros there.
   Varying the modulus then covers every Dirichlet L-function (*our reading*).
2. **Choose the data.** For each large `x`: a modulus, an imaginary quadratic field, a CM field, several scales,
   a chain length `m` and ranks. (`Strip/New/Reduction/Data/AdmissibleData.lean`,
   `Strip/New/ExponentProfile.lean`.)
3. **Build a chain of m theta lifts.** Automorphic forms on a small definite unitary group are lifted, one step
   at a time, to larger ones, with theta functions as integral kernels. This chain is the central object: it is
   not one step of the proof but the thing every later step measures. (The Weil representation and theta lifts:
   `Strip/Lib/Weil/`; the seesaw identity that makes the chain computable:
   `Strip/New/UpperBound/Seesaw/`.)
4. **Measure it from above.** Derivatives of CM theta functions are forced to be divisible by inert primes, and
   each lift adds that divisibility again, so the lifted forms are short and have small index (Theorem A). Few
   translates of them fill nearly the whole target space (Theorem B). Together they bound a volume from above.
5. **Measure it from below.** The Gram determinant of the lifted forms is a nonzero algebraic number, so by the
   product formula it cannot be small at every place (Theorem C; Bost's slope inequality has the same
   shape, and some accounts describe the step that way). Done with a twist chosen for each prime, the lower bound
   contains the same main term as the upper bound. In our reading, this is because the divisibility of step 4 is
   used twice: as a lower bound (the gain) and, at the main pairs, as a proved upper bound on the ℓ-adic
   valuation (its sharpness). Together with the exact size of the untwisted lift, that makes the main term cancel
   lift by lift, and this cancellation uses no Galois representations (its Lean dependency closure contains
   none). The Galois input supplies, for each prime, a twist whose denominators and ramified L-value ratios are
   small, so that the twisted comparison is cheap.
6. **Compare.** A huge main term appears in both bounds and cancels. What is left bounds the prime sum:
   the gain from divisibility grows like `m`, the costs grow like `m²`, so the best chain has `m ≈ √x` and gives
   `R(x) ≤ x^{−1/2+ε}`. Step 1 turns this into RH and GRH. (`Twist/New/Reduction/MainInequality.lean`.) Why each
   lift costs only about `m` is partly understood: each lift carries structure sized for the whole chain, such as
   its `m` low Hodge–Tate weights, each charged a crystalline loss at every prime (*our reading*; see `ABC.md`).

**Where the strips differ.** The strips use Theorem C only at the trivial twist, with no twisted comparison. That
leaves out three things RH needs together: the twisted comparison prime by prime and the bounds that go with it, Theorem
B in full (with its main-term sieve), and the Galois input, which supplies for each prime a twist that keeps the comparison cheap. The first two are
themselves Galois-free (`Twist`, and the reasoning in `Galois/Interface`); only the third uses Galois
representations (`Galois/Proof`). Without them the main term no longer cancels. It has to be paid for, which caps the chain at
about `x^{1/5}` instead of `√x`, and the same six steps give no zeros with `Re s > 4/5` instead of RH. A sharper
count in Theorem B's near-isometry (the cover layer, `Strip/New/Strip/Cover`) lowers the rank needed from `k ≈ m⁴`
to `k ≈ m³` and gives `Re s > 3/4`. Our analysis, not machine-checked, is that 3/4 is as far as this route goes:
every remaining cost has the form dimension `≈ m²` times height `≈ m log b`, so `k ≈ m³` is the floor, while ½
needs the main term cancelled outright, which is what the twists of the Galois input supply.

## The layers

```
                       Statements  (frozen; imports only Mathlib)            14 lines

                       Comparison  (the twisted comparison; Mathlib + Tau Ceti) 0.7k
                           │  └──────────── SiegelZeros  (side library: no Siegel zeros) 2.2k
  Corollaries ──────────── Strip  (Re s > 3/4, 4/5, 5/6, 6/7; Galois-free)  192.6k
  (Λ ≤ 1/8)   3.6k         │
              Twist  (LiftHeightsExist ⇒ GRH: Theorems B and C in full)      29.6k
                           │
              Galois/Interface  (GaloisInput ⇒ RegularTwistsExist ⇒ LiftHeightsExist) 24.3k
                           │
              Galois/Proof  (proves GaloisInput)                            108.2k
                           │
                          RH  (Main.lean: riemannHypothesis, GRH)            0.1k
                           ┆
                ConditionalH  (side library: RH from an explicit hypothesis)    0.4k

  code lines; Statements is imported by Twist and RH only
```

Read the diagram from top to bottom: each library imports the ones above it (`Twist` imports `Strip`, and so on). `Corollaries` imports only `Strip`, and `SiegelZeros` only `Comparison`. The
libraries are `Statements`, `Comparison`, `Strip`, `Corollaries`, `Twist`, `GaloisInterface`, `GaloisProof`, `RH` and
the side libraries `Corollaries`, `ConditionalH` and `SiegelZeros` (`lakefile.toml`). `Corollaries`, `ConditionalH` and `SiegelZeros`
are not default targets (`lake build Corollaries ConditionalH SiegelZeros`).

**Names: `New` and `Lib`, and the folders.** Declaration names are upstream's and are not renamed: `New.*` is the
argument (the Alpöge–Claude proof), `Lib`-folder declarations are classical theory that Mathlib lacks (often in a
weaker or more uniform form than the textbook), and `DBN.*` is the ported de Bruijn–Newman development. The
**folders carry the layer**: upstream's module `New.X` (file `src/New/X.lean`) is now the module `<Layer>.New.X`
(file `src/<Layer>/New/X.lean`), and the same for `Lib.X`. A module whose declarations belong to several layers was
split in the refactor; its parts all keep the upstream name, one per library (for example `Strip.New.Reduction.ShortAndEnough`
and `Twist.New.Reduction.ShortAndEnough`), and the later part's header points to the part that holds the overview.
Keeping the names means upstream changes and community documents (Nashida's guidebook, forum posts) still line up
with this tree.

Checks, run throughout the refactor: each library builds alone; no library imports a later one, and there are no import
cycles; there is no `sorry` outside `Challenge.lean`; `Statements.lean` is byte-identical to upstream; the 17 root
theorems use only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` passes on the root modules;
upstream's `scripts/lint-style.sh` passes. Before `Comparison` was split off and before the 3/4 strip was added, a full
per-module `leanchecker` pass replayed 1,109 of 1,110 modules (the exception is in `src/Twist/README.md`). After the split, we built `Comparison`
alone, re-ran the import check for the other libraries, ran `leanchecker` on the root modules, on every `Comparison`
module and on every `SiegelZeros` module, and checked that `SiegelZeros.uniform_exclusion` uses only the three
axioms. For the 3/4 strip, `leanchecker` passes on `Strip.New.Strip.ThreeQuarters` and
`Strip.New.Strip.Cover.FinalMain`, and a separate file stating `∀ s, 3/4 < s.re → riemannZeta s ≠ 0` from Mathlib alone
is closed by the theorem.

## What is claimed: `Statements`

`src/Statements.lean` is the community's frozen statement file. It imports only Mathlib and defines four
propositions; the Riemann hypothesis itself is Mathlib's `RiemannHypothesis`.

| definition | meaning |
|---|---|
| `RiemannZetaZerosOnLine` | every zero `s` of `riemannZeta` other than the trivial zeros `−2(n+1)` (and `s = 1`) has `Re s = 1/2` |
| `DirichletLNonvanishingRightOfHalf` | for every `N`, every `χ : DirichletCharacter ℂ N` and every `s` with `1/2 < Re s`, `L(χ, s) ≠ 0`, except `χ = 1`, `s = 1` |
| `DirichletLZerosOnLine` | every zero of `L(χ, s)` with `0 < Re s < 1` has `Re s = 1/2` |
| `PrimitiveDirichletLZerosOnLine` | the same, for primitive `χ` |

The five theorems that prove them are in `src/Main.lean` (library `RH`): `riemannHypothesis`,
`riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re` and
`LFunction_eq_zero_re_of_isPrimitive`. `Challenge.lean` restates them with `sorry`, importing only `Statements`, and
`comparator.json` tells [Comparator](https://github.com/leanprover/comparator) to compare `Challenge` with `Main`
(same names and types; permitted axioms `propext`, `Quot.sound`, `Classical.choice`; nanoda kernel enabled). To
trust the result you read `Statements.lean`, the five statements in `Main.lean` and the axiom list; nothing else has
to be trusted (upstream's design, `GUIDE.md` §1). Only `Twist` (once, for `DirichletLNonvanishingRightOfHalf`) and
`RH` import `Statements`; the strip theorems are stated directly against Mathlib's `riemannZeta` and
`DirichletCharacter.LFunction`. The refactor changed nothing here: `Statements.lean` is byte-identical to upstream
bb8704171 and c8c3fcf76.

## The story, one layer at a time

**Comparison (the bottom).** One theorem, `New.TwistedLattice.covolume_add_index_nonneg`. If a family of algebraic
vectors is small at every complex place and highly divisible at every prime, the product formula bounds how small
and how divisible it can be together. At each prime the divisibility may be measured after a twist chosen for that
prime. Theorem C in `Twist` and the squeeze in `SiegelZeros` end with this theorem; S1 in `Strip` is its untwisted
case, proved from the same finite-place bound. The side library `SiegelZeros` is the shortest complete use of it,
about 2,200 lines, and a good first read.

**Strip (the base).** The proof bounds a weighted sum `R(x)` over primes from above; Landau's lemma turns such a
one-sided bound into a zero-free half-plane. To bound `R(x)` it builds, for each `x`, a large lattice of automorphic
forms on unitary groups and measures one volume in two ways. Theorem A: CM theta functions and their derivatives
make the lifts of the forms divisible by every inert prime, once per lift along a chain of `m` theta lifts, so a
family of forms has small size and small index. Theorem C: a nonzero algebraic number is not small at every place,
so the same volume is not small. In this layer Theorem C is used only at the trivial twist (S1), where it is the
product formula for one nonzero Gram determinant, and Theorem B is replaced by a near-isometry (B1): one translate
of the Poincaré map has nearly full rank. The price is that a main term no longer cancels, so the chain must stay
short (`m ≈ x^{1/5}`, or `x^{1/4}` with the cover layer), giving `Re s > 4/5`, or `3/4` with the cover layer,
instead of `1/2`. No Galois representation, Selmer group or Shimura variety is used; class field theory is (all 31 modules of `Strip/Lib/ClassField`, including the low-degree Galois cohomology in `Cohomology/`, are in
the declaration closure of the 4/5, 5/6 and 6/7 theorems, mainly through the existence of the CM splitting characters). The strips also use three classical analytic
facts (PNT in progressions with log-power savings, a zero-free disc near 1, `L(1, χ) ≠ 0`); see `src/Strip/README.md`.

**Corollaries.** A strip `Re s > θ` gives, by the functional equation and de Bruijn's estimate, that every zero of
the de Bruijn–Newman function `H_t` is real for `t ≥ 2(θ − 1/2)²`. With θ = 3/4: Λ ≤ 1/8.

**Twist (the middle).** To reach `1/2` the main term must cancel exactly between the two sides. That needs
Theorem C at a twist chosen separately for each prime ℓ, the chain determinant written as a product of single-lift
determinants, auxiliary forms that complete a family to a basis, and Theorem B in full (few translates fill all but
`4/b²` of the target, with a main-term sieve and local bounds at the real places). All of it is Galois-free except
one input, which this layer takes as a hypothesis: `LiftHeightsExist`, the existence for every `ι : ℂ ≃ ℚ̄_ℓ` of a
twist making the one-step ratios `Z_j(1)/Z_j(ϑ^j)` of small height. The layer ends with
`grh_of_liftHeightsExist : LiftHeightsExist → GRH`; the step from the main inequality to the half-plane is the
same one the strips use (`Strip.New.Reduction.OneSidedBound`).

**Galois/Interface.** States the Galois input `GaloisInput`: five facts (attached Galois representations in rank `r` and
in rank one, the anticyclotomic twisting theorem, Ribet's method, a bound for odd class groups). From them, still
without any Galois theorem, it builds regular families of twists and proves `LiftHeightsExist`, through comparison
operators and Hecke L-values computed as squared norms of rank-one theta lifts.

**Galois/Proof.** Proves the five facts. This is the deep stack: Galois representations of unitary eigenforms,
Shimura varieties, étale and Hodge cohomology, p-adic comparison and p-adic Hodge theory, Kisin modules, Selmer
groups, Ribet's method, an Euler system of Gauss sums. It is a third of the code and is used for one statement.

**RH.** `riemannHypothesis := riemannHypothesis_of_galoisInput galoisInput`; the functional equation moves the
half-plane statement to the critical line. The side library `ConditionalH` (`src/ConditionalH/`) proves RH from an
explicit hypothesis (H) and shows that (H) holds; (H) repackages the Galois gateway rather than weakening it. It is
not part of the main chain (`src/RH/README.md`).

## Start here

1. `src/Statements.lean` and `src/Main.lean`: what is claimed (5 minutes).
   - Optional warm-up: `src/SiegelZeros/README.md` and its `Squeeze.lean`, `TwistedComparison.lean`: the whole
     method at multiplicity one, ending in `src/Comparison/New/Reduction/Lattices/TwistForEachPrime.lean`.
2. `src/Strip/New/Strip/FiveSixths.lean`, then `src/Strip/New/Strip/Linear.lean`: the whole Galois-free endgame
   on one page (S1, B1, the main inequality), and `src/Strip/New/Reduction/OneSidedBound.lean` (from the main
   inequality to the zero-free half-plane). For 3/4: `src/Strip/New/Strip/ThreeQuarters.lean`, then
   `src/Strip/New/Strip/Cover/FinalMain.lean`.
3. `src/Strip/New/Reduction/Data/AdmissibleData.lean` (the letters), `src/Strip/New/Reduction/PrimeSums.lean` (the
   quantity), `src/Strip/New/Reduction/ShortAndEnough.lean` (Theorem A).
4. `src/Twist/New/Determinant/Twist/LongForms.lean` (the interface `LiftHeights` and Theorem C), then
   `src/Twist/New/Reduction/MainInequality.lean` (its head lists what cancels and the error table).
5. `src/Galois/Interface/New/Interface/Galois/Statement.lean` (the Galois input in five fields) and
   `src/Galois/Proof/New/Interface/Galois/Discharge.lean` (where each field comes from).
6. Each library's `README.md` for its reading order, inputs, sizes, notes and open items; `ABC.md` for Theorems A, B and C
   with their Lean names; upstream's `GUIDE.md` §§2–3 for the glossary. Upstream's `GUIDE.md`, `INDEX.md`,
   `CONTENTS.md` and `ATTRIBUTION.md` use pre-layered paths: `src/New/X` is now `src/<Layer>/New/X` (one file per layer that holds
   part of it).

## Notation

We use the names of Nelson's workbook (*GRH via exercises*, Overview §9 and Ch. 36) where it has one, and
Rubinstein's outline (v1.5) otherwise. The cut between `Twist` and `Galois` is the split of Theorem C into an
evaluation part and a Galois part; its cleanest public statement is Daniel Rui's "TwistyC" on the G.R.H. Polymath
Zulip.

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
| Theorems A, B, C; main inequality | named (Thm 63.3.2, 39.4.2, 82.1.1; Thm 38.1.1) | (A), (B), (C); (M) | see `ABC.md` |

The workbook column was read from its Overview §9 and Chapters 8, 36 and 38 (version of 3 Dec 2026). The RH
profile here is `m ≈ x^{1/2}`, `r ≈ e⁵⁰ x³` (`ExponentProfile.rh`), not the workbook's `x⁵ ≤ r ≤ 3x⁵`.

## Machine-checked results

All with the three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), statements against Mathlib's
`riemannZeta` and `DirichletCharacter.LFunction`.

- **RH and GRH**: the community's proof (Alpöge with Claude; readable edition by Sernau), rebuilt in this layered
  edition; the five theorems of `Main.lean`, unchanged in statement (Comparator against `Challenge.lean`).
  On the way, Theorem B's rank exponent is lowered from upstream's 9 to 6 (`k ≈ e⁵⁰ m⁶`), and one parametrised codebase
  (`New.ExponentProfile`) serves RH and the strips.
- **Galois-free zero-free half-planes** for ζ and every Dirichlet L-function (library `Strip`), obtained by running
  the Alpöge–Claude argument at a smaller exponent, at the trivial twist and without its Galois input: the Lean code is the community's,
  re-parametrised and specialised, plus, for 3/4, a new cover layer. All four are root theorems of this edition:
  - `Re s > 3/4`: `New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34`,
    `New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34`;
  - `Re s > 4/5`: `New.Strip.zeroFree_four_fifths`, `New.Strip.dirichletL_ne_zero_four_fifths`;
  - `Re s > 5/6`: `New.Strip.zeroFree_five_sixths`, `New.Strip.dirichletL_ne_zero_five_sixths`;
  - `Re s > 6/7`: `New.Strip.zeroFree_six_sevenths`, `New.Strip.dirichletL_ne_zero_six_sevenths`.

  The 4/5 and 5/6 theorems were also replayed by a second kernel (nanoda) before they were merged into this edition.
- **de Bruijn–Newman constant Λ ≤ 1/8**: every zero of `H_t` is real for `t ≥ 1/8`,
  `New.DBN.H_zeros_real_of_one_eighth_le` (library `Corollaries`); the earlier 9/50 and 2/9 are kept. RH itself gives
  Λ = 0, so this matters only as a bound obtained without Galois representations. The conversion from a strip to a bound is a
  port of Peter W. Murphy's [DrMurphyIsIn/qrh-debruijn-newman](https://github.com/DrMurphyIsIn/qrh-debruijn-newman)
  (Apache-2.0), whose modules come from his Arda repository; each ported file carries a provenance header and the
  `NOTICE` file records it. Before the merge, the closure of the 9/50 theorem (178,581 declarations) was replayed from
  scratch by Lean's kernel; the 1/8 theorem is covered by `#print axioms` and `leanchecker` on the root modules.
- **The Galois interface**: `New.GaloisInput` (five fields) and `New.riemannHypothesis_of_galoisInput`; the deep
  library is used only to prove `New.galoisInput`.

The 17 root theorems whose axioms are checked: `riemannHypothesis`, `New.grh`, the eight strip theorems, the three DBN theorems,
`New.riemannHypothesis_of_galoisInput`, `New.galoisInput`, `New.grh_of_liftHeightsExist` and
`New.riemannHypothesis_of_H` (side library `ConditionalH`).

**Prior work.** These are not the first Galois-free strips: OpenAI's *The Quasi-Riemann Hypothesis* (September
2026, public, Lean-formalised) proves `Re s > 7/8` for ζ, all Dirichlet L-functions and finite-order Hecke
L-functions over ℚ(√−3), by a different method; Hu extends 7/8 to every Hecke L-function of every number field,
also in Lean, and Liu claims about 0.875 for every finite-order Hecke L-function. Our 3/4 is stronger in exponent for
ζ and Dirichlet L and narrower in scope. Related work: `COMMUNITY.md` §3.

## Sizes

Code lines exclude blank lines, comments and docstrings. Measured on this tree (after the merge of upstream
c8c3fcf76).

| library | modules | code lines | of which `Lib/` | of which `New/` |
|---|---:|---:|---:|---:|
| `Statements` | 1 | 14 | — | — |
| `Comparison` | 10 | 686 | 328 | 358 |
| `Strip` | 723 | 192,554 | 82,764 | 109,790 |
| `Corollaries` | 21 | 3,579 | — | (`DBN/`) |
| `Twist` | 160 | 29,648 | 9,625 | 20,023 |
| `GaloisInterface` | 141 | 24,352 | 7,699 | 16,653 |
| `GaloisProof` | 298 | 108,173 | 85,625 | 22,548 |
| `RH` | 4 | 59 | — | 50 (+ `Main.lean` 9) |
| `ConditionalH` (side library) | 4 | 388 | — | — |
| `SiegelZeros` (side library) | 10 | 2,196 | — | — |
| **total** | **1,372** | **361,649** | | |

The import closure of the 4/5 strip (`Strip.New.Strip.FourFifths`) is 151,857 code lines in 482 modules, and that of
the 3/4 strip (`Strip.New.Strip.Cover.FinalMain`) is 193,020 in 728; the cover layer itself is 22,944 code lines in
187 modules. Both closures include `Comparison`. The `Lib`/`New` sorting is upstream's working classification. Counted by declaration rather than by file,
`GaloisProof` is 98.0k (`src/Galois/Proof/README.md`).

## Layout of this repository

- `src/`: the layered proof, one folder per library (`Comparison`, `Strip`, `Twist`, `Galois/Interface`,
  `Galois/Proof`, `RH`, `Corollaries`, `ConditionalH`, `SiegelZeros`) plus `Statements.lean` and `Main.lean`. Each library folder has a `README.md`.
- `Challenge.lean`, `comparator.json`: statement checking, unchanged from the community.
- `README-community.md`, `GUIDE.md`, `INDEX.md`, `CONTENTS.md`, `REFERENCES.md`: upstream's documentation
  (pre-layered paths; declaration names are unchanged). `ATTRIBUTION.md` is upstream's, with paths updated to the
  layered files.
- `ABC.md` (Theorems A, B, C with their Lean names) and `COMMUNITY.md` (credits).
- `notes/`: a small selection of our own notes, each labelled with how it was checked (`notes/README.md`). Our
  other working notes (attempts, referee rounds, scripts, data) are kept privately.
- History: community history up to c8c3fcf76, then our changes (squashed into one commit, plus later commits).

## Exploratory, not machine-checked

Described in our working notes, which are not published here: a Galois-free route to one of the strip's rank lemmas that would need Arthur's classification of
automorphic forms, and a paper-level Λ ≤ 0.1078 obtained by feeding our 4/5 strip into the method of
Hakimoglu-Brown (arXiv 2610.12803). The last section of `notes/explainer/` summarises what is open.

## Not claimed

- No Galois-free proof of RH. Our analysis (paper only, refereed only by AI agents) reduces the remaining
  Galois-free gaps to bounds on congruence numbers of theta lifts, which as far as we know need Galois methods.
- No new mathematics inside `Galois/Proof`, and no claim that the strips are the first Galois-free half-planes.
- No claim to the proof: it is Alpöge's, with Claude; the readable edition is Sernau's; the community maintains it.
- We do not redistribute third-party papers, PDFs or transcriptions. The published `notes/` contain only our own
  writing, which cites its sources by name and link.

## Credits

The proof is Levent Alpöge's, with Claude. The readable edition is Sernau's
([lsernau/grh-lean](https://github.com/lsernau/grh-lean)). The community repository is maintained by its
contributors (`CONTRIBUTORS.md`, `ATTRIBUTION.md`). Tau Ceti supplies heights, analytic lemmas and, increasingly,
the classical background. The de Bruijn–Newman development is Peter W. Murphy's (with Nicholas Bulka's Li-criterion
shim). Daniel Rui's "TwistyC" framing gave the cut between `Twist` and `Galois`. Our changes are everything under
`src/` that differs from the community tree at c8c3fcf76, plus `notes/`. The full ledger, including community
framings and related work, is `COMMUNITY.md`.
