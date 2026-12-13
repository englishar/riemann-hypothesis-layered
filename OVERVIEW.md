# Overview of the layered edition

*The front page is [README.md](README.md); this is the full account. The method, the notation and Theorems A, B and C
are in [ABC.md](ABC.md).*

This repository holds the Lean 4 proof of the Riemann hypothesis and of GRH for Dirichlet L-functions, reorganised
so that it reads in order, from the foundations to the main theorem. The proof is Levent Alpöge's, with Claude; the
code is Sernau's readable edition, as maintained by the community, which remains the authoritative proof (credits:
`COMMUNITY.md`).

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

## The proof in one page

This is the order in which the proof runs, the way most public accounts tell it. The rest of this file then
looks at the same proof two other ways: by what each layer depends on, and by its three main claims, Theorems A,
B and C (in `ABC.md`).

The model is Chebyshev's: every prime between n and 2n divides the binomial coefficient C(2n, n), yet
C(2n, n) < 4ⁿ, so those primes cannot be too many. Divisibility forced by primes, against a bound on size, gives
an inequality about primes. For the relation to Stepanov's method, see `ABC.md`, "Where the method comes from".

1. **Reduce to a one-sided bound.** By a criterion going back to Landau, it is enough to bound a weighted sum of
   primes, `R(x)`, from *above* by `x^{−1/2+ε}`. (`Strip/New/Reduction/Zeros/Criterion.lean`,
   `Strip/New/Reduction/OneSidedBound.lean`.) The sum counts the primes inert in an auxiliary imaginary quadratic
   field K (weight `2·log p`, odd powers only) and its one ramified prime, and none of the split ones. As a
   Dirichlet series this weight `Λ(n)(1 − χ_K(n))`, on the progression the proof uses, is a combination of
   Dirichlet `L′/L`, and an upper bound on it controls the zeros of the untwisted `L(s, ψ)`. The twisted
   `L(s, ψχ_K)` push the sum the other way; K is chosen, for each region, so that they have no zeros there.
   Varying the modulus then covers every Dirichlet L-function (*our reading*; Banks, arXiv 2612.09198, §3, gives
   the same account).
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
representations (`Galois/Proof`). The main term itself is Galois-free: both of its pieces, the size of the untwisted lift and its
forced divisibility, are proved without Galois representations. What the Galois input buys is, at each prime, a twist
whose denominators are capped, so that the twisted comparison in which the main term cancels is cheap. Without it the
main term has to be paid for, which caps the chain at
about `x^{1/5}` instead of `√x`, and the same six steps give no zeros with `Re s > 4/5` instead of RH. In general,
paying for the main term forces `m·k ≲ x`. If Theorem B needs rank `k ≈ m^e`, then `m ≈ x^{1/(e+1)}` and the zero-free
region is `Re s > e/(e+1)`. Every strip improvement here has been a sharper Theorem B with a smaller `e`
(`src/Strip/README.md`). A sharper
count in Theorem B's near-isometry (the cover layer, `Strip/New/Strip/Cover`) lowers the rank needed from `k ≈ m⁴`
to `k ≈ m³` and gives `Re s > 3/4`. That is the limit of this ledger as written, not a proved limit of the method.
Every remaining cost in the 3/4 ledger has size about `b^{n³}` (here `n ≈ m`): about `n²` coordinates, or a count of lattices
with exponent about `n`, times heights about `b^n`, which come from the stationary point of the steep parameter.
Going below 3/4 would need these costs down to about `b^{n²}`. For some of them we can see how: the exponent in the
count of lattices of given corank is padding in the proof rather than a count, and a chart adapted to the stationary
point may remove much of the cost of covering the class set (plausibly for two of the four costs, untested for the others). What is left in each case is arithmetic: how many rational
near terms there are, and how close their frames come to the edge of the open cell. We have not settled whether that
is `b^{n²}` or `b^{n³}`, so no remaining cost is confirmed as the limit. In this proof ½ is reached by cancelling the main term outright,
which is what the twists of the Galois input supply; whether the route above could reach ½ at `e = 1` is open. *(Our analysis and AI referees' reports; not machine-checked.)*

## The layers

```
                       Statements  (frozen; imports only Mathlib)            14 lines

                       Comparison  (the twisted comparison; Mathlib + Tau Ceti) 0.7k
                           │  └──────────── SiegelZeros  (side library: no Siegel zeros) 2.2k
  Corollaries ──────────── Strip  (Re s > 3/4, 4/5, 5/6, 6/7; Galois-free)  180.1k
  (Λ ≤ 1/8)   3.6k         │
              Twist  (LiftHeightsExist ⇒ GRH: Theorems B and C in full)      29.3k
                           │
              Galois/Interface  (GaloisInput ⇒ RegularTwistsExist ⇒ LiftHeightsExist) 24.3k
                           │
              Galois/Proof  (proves GaloisInput)                            107.3k
                           (+ Galois/Derivation: its six classical theorems, stated  0.2k)
                           │
                          RH  (Main.lean: riemannHypothesis, GRH)            0.1k
                           ┆
                ConditionalH  (side library: RH from an explicit hypothesis)    0.4k

  code lines; Statements is imported by Twist and RH only
```

Each library imports the ones above it (`Twist` imports `Strip`, and so on); `Corollaries` imports only `Strip`, and
`SiegelZeros` only `Comparison`. The libraries of `lakefile.toml` are `Statements`, `Comparison`, `Strip`, `Twist`,
`GaloisInterface`, `GaloisDerivation`, `GaloisProof`, `RH`, and the side libraries `Corollaries`, `ConditionalH` and `SiegelZeros`.
`Explanations` holds theorems that explain the proof and is not part of it: nothing imports it
(`src/Explanations/README.md`).

**The Galois boundary.** `Twist` proves GRH from one hypothesis, `LiftHeightsExist`: the Galois part of Theorem C
(`ABC.md`). `Galois/Interface` states the Galois input `GaloisInput`, five facts, and derives `LiftHeightsExist`
from it; its own reasoning uses no Galois representations. `Galois/Proof` proves the five facts, and is the only
part of the proof that uses Galois representations. Inside it, `Galois/Derivation` states six classical theorems
(Greenberg–Wiles, crystalline duality, the Bloch–Kato rank, the Kisin frame theorem, odd class groups, Higman's
criterion) as closed propositions; the proof-specific code uses them only through those statements
(`New.GaloisInput.ofClassical`), and the library proves them (`src/Galois/Proof/README.md`).

**Names: `New` and `Lib`, and the folders.** Declaration names are upstream's and are not renamed: `New.*` is the
argument (the Alpöge–Claude proof), `Lib`-folder declarations are classical theory that Mathlib lacks (often in a
weaker or more uniform form than the textbook), and `DBN.*` is the ported de Bruijn–Newman development. The
**folders carry the layer**: upstream's module `New.X` (file `src/New/X.lean`) is now the module `<Layer>.New.X`
(file `src/<Layer>/New/X.lean`), and the same for `Lib.X`. A module whose declarations belong to several layers was
split in the refactor; its parts all keep the upstream name, one per library (for example `Strip.New.Reduction.ShortAndEnough`
and `Twist.New.Reduction.ShortAndEnough`), and the later part's header points to the part that holds the overview.
Keeping the names means upstream changes and community documents (Nashida's guidebook, forum posts) still line up
with this tree.

## The layers, one at a time

Each paragraph points to the README that has the reading order, inputs and open items.

**Comparison (the bottom).** One theorem, `New.TwistedLattice.covolume_add_index_nonneg`: if a family of algebraic
vectors is small at every complex place and highly divisible at every prime, the product formula bounds how small
and how divisible it can be together, the divisibility at each prime being measured after a twist chosen for that
prime. Theorem C and the squeeze in `SiegelZeros` end with it; S1 in `Strip` is its untwisted case, proved directly from the same finite-place bound (`heightLe_pow_mul_det_gram`). `src/Comparison/README.md`;
for a first read, the side library `SiegelZeros` (about 2,200 lines; `src/SiegelZeros/README.md`).

**Strip (the base).** The proof bounds a weighted prime sum `R(x)` from above, and Landau's lemma turns such a
one-sided bound into a zero-free half-plane. It measures one volume of automorphic forms on unitary groups in two
ways: from above by Theorem A, from below by Theorem C. Here Theorem C is used only at the trivial twist (S1) and
Theorem B is replaced by a near-isometry (B1), so the chain must stay short (`m ≈ x^{1/5}`, or `x^{1/4}` with the
cover layer): `Re s > 4/5`, or `3/4` with the cover layer, instead of `1/2` (see "Where the strips differ"). No
Galois representation, Selmer group or Shimura variety is used; class field theory is (in the declaration closure of the 4/5, 5/6 and 6/7 theorems, as checked on a dump taken before the 3/4 strip, when all three were proved directly). `src/Strip/README.md`.

**Corollaries.** A strip `Re s > θ` gives, by the functional equation and de Bruijn's estimate, that every zero of
the de Bruijn–Newman function `H_t` is real for `t ≥ 2(θ − 1/2)²`. With θ = 3/4: Λ ≤ 1/8. `src/Corollaries/README.md`.

**Twist (the middle).** To reach `1/2` the main term must cancel exactly between the two sides. That needs Theorem C
at a twist chosen separately for each prime ℓ, and Theorem B in full. All of it is Galois-free except one input,
taken as a hypothesis: `LiftHeightsExist`. The layer ends with `grh_of_liftHeightsExist : LiftHeightsExist → GRH`.
`src/Twist/README.md`.

**Galois/Interface.** States `GaloisInput` (attached Galois representations in rank `r` and in rank one, the
anticyclotomic twisting theorem, Ribet's method, a bound for odd class groups) and, without any Galois theorem, proves
`LiftHeightsExist` from it. `src/Galois/Interface/README.md`.

**Galois/Proof.** Proves the five facts: Galois representations of unitary eigenforms, Shimura varieties, étale and
Hodge cohomology, p-adic Hodge theory, Selmer groups, Ribet's method, an Euler system of Gauss sums. A third of the
code, used for one statement. `src/Galois/Proof/README.md`.

**RH.** `riemannHypothesis := riemannHypothesis_of_galoisInput galoisInput`; the functional equation moves the
half-plane statement to the critical line. The side library `ConditionalH` proves RH from an explicit hypothesis (H)
and shows that (H) holds; (H) repackages the Galois gateway rather than weakening it, and is not part of the main
chain. `src/RH/README.md`.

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
to be trusted (upstream's design, `docs/upstream/GUIDE.md` §1). Only `Twist` (once, for
`DirichletLNonvanishingRightOfHalf`) and `RH` import `Statements`; the strip theorems are stated directly against
Mathlib's `riemannZeta` and `DirichletCharacter.LFunction`.

## Machine-checked results

All with the three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), statements against Mathlib's
`riemannZeta` and `DirichletCharacter.LFunction`. The layer READMEs refer here for check status.

`Classical.choice` is used for more than classical logic. For each prime `ℓ` the proof fixes a field isomorphism
`ℂ ≃ ℚ̄_ℓ` (the pairs `TauCeti.PrimePadicIso`; `New.complexToCp` turns one into a place `ℂ → ℂ_ℓ`), and no such
isomorphism can be written down: they exist by a cardinality argument that needs choice (Banks, arXiv 2612.09198,
§4.1). The theorems are stated for every such pair, so no particular one matters; one is chosen outright in
`Galois/Interface/Lib/PadicHodge/PeriodRings/Ainf.lean` (`epsPow`, through
`TauCeti.Padic.nonempty_ringEquiv_complex`), and the strip layer chooses embeddings `ℚ̄ → ℚ̄_p` the same way
(`Strip/Lib/ClassField/Places/DecompositionCompletion.lean`). The proof is therefore a proof in Lean's logic, which
includes choice, not in ZF.

- **RH and GRH**: the community's proof (Alpöge with Claude; readable edition by Sernau), rebuilt in this layered
  edition; the five theorems of `Main.lean`, unchanged in statement (Comparator against `Challenge.lean`).
  On the way, Theorem B's rank exponent is lowered from upstream's 9 to 6 (`k ≈ e⁵⁰ m⁶`), and one parametrised codebase
  (`New.ExponentProfile`) serves RH and the strips.
- **Galois-free zero-free half-planes** for ζ and every Dirichlet L-function (library `Strip`), obtained by running
  the Alpöge–Claude argument at a smaller exponent, at the trivial twist and without its Galois input: the Lean code is the community's,
  re-parametrised and specialised, plus, for 3/4, a new cover layer. All eight theorems (ζ and Dirichlet L at each of
  3/4, 4/5, 5/6 and 6/7) are root theorems of this edition; their names are in `src/Strip/README.md`. The 3/4 and 4/5
  theorems are proved directly; the 5/6 and 6/7 theorems are one-line corollaries of 3/4.

  The 4/5 theorem, and the earlier direct proof of 5/6 (since replaced by the corollary), were also replayed by a second
  kernel (nanoda) before they were merged into this edition,
  and accepted by an AI referee.
- **de Bruijn–Newman constant Λ ≤ 1/8**: every zero of `H_t` is real for `t ≥ 1/8`,
  `New.DBN.H_zeros_real_of_one_eighth_le` (library `Corollaries`); the earlier 9/50 and 2/9 are kept. RH itself gives
  Λ = 0, so this matters only as a bound obtained without Galois representations. The conversion from a strip to a bound is a
  port of Peter W. Murphy's [DrMurphyIsIn/qrh-debruijn-newman](https://github.com/DrMurphyIsIn/qrh-debruijn-newman)
  (Apache-2.0; provenance in `NOTICE`). Before the merge, the closure of the 9/50 theorem (178,581 declarations) was replayed from
  scratch by Lean's kernel, from an export; nanoda was not run on that export. The 1/8 theorem is one of the 17 roots checked by
  `#print axioms` (`scripts/PrintRootAxioms.lean`), and `leanchecker` passes on `Corollaries.DBN.FromStrip`. An AI review checked that `DBN.H` is the Polymath15 `H_t` and that `H₀ = ξ/8` is
  proved, not assumed.
- **The Galois interface**: `New.GaloisInput` (five fields) and `New.riemannHypothesis_of_galoisInput`; the deep
  library is used only to prove `New.galoisInput`.
- **No Siegel zeros** (`SiegelZeros.uniform_exclusion`): `#print axioms` gives the three axioms, there is no `sorry`,
  and `leanchecker` passes on every `SiegelZeros` module. No human mathematician has reviewed it, and it has not been
  compared line by line with the paper by an independent reviewer.

The 17 root theorems whose axioms are checked: `riemannHypothesis`, `New.grh`, the eight strip theorems, the three DBN theorems,
`New.riemannHypothesis_of_galoisInput`, `New.galoisInput`, `New.grh_of_liftHeightsExist` and
`New.riemannHypothesis_of_H` (side library `ConditionalH`).

**Checks run throughout the refactor.**
- Each library builds alone; no library imports a later one, and there are no import cycles; there is no `sorry`
  outside `Challenge.lean`; `Statements.lean` is byte-identical to upstream (bb8704171 and c8c3fcf76); upstream's
  `scripts/lint-style.sh` passes.
- `leanchecker` passes on the root modules: `Main`, `RH.New.Main`, `RH.New.Interface.Galois.Composite`,
  `ConditionalH.Main`, `SiegelZeros.Main`, `Corollaries.DBN.FromStrip`, and the strip roots `Strip.New.Strip.SixSevenths`, `FiveSixths`, `FourFifths`, `ThreeQuarters`
  and `Cover.FinalMain`. `leanchecker --fresh`, which re-checks every declaration the module depends on from scratch,
  passed on `Cover.FinalMain` at an intermediate commit, before the last import and proof-sharing changes; it has not
  been rerun on this tree. For 3/4, a separate file stating `∀ s, 3/4 < s.re → riemannZeta s ≠ 0` from Mathlib alone is
  closed by the theorem.
- Before `Comparison` was split off and before the 3/4 strip was added, a full per-module `leanchecker` pass replayed
  1,109 of 1,110 modules (the exception is in `src/Twist/README.md`). After the split, we built `Comparison` alone,
  re-ran the import check for the other libraries, ran `leanchecker` on the root modules, on every `Comparison` module
  and on every `SiegelZeros` module, and checked that `SiegelZeros.uniform_exclusion` uses only the three axioms.

## Sizes

Code lines exclude blank lines, comments and docstrings. Measured on this tree.

| library | modules | code lines | of which `Lib/` | of which `New/` |
|---|---:|---:|---:|---:|
| `Statements` | 1 | 14 | — | — |
| `Comparison` | 10 | 686 | 328 | 358 |
| `Strip` | 679 | 180,143 | 82,546 | 97,597 |
| `Corollaries` | 21 | 3,579 | — | (`DBN/`) |
| `Twist` | 160 | 29,327 | 9,296 | 20,031 |
| `GaloisInterface` | 142 | 24,318 | 7,699 | 16,619 |
| `GaloisDerivation` | 7 | 176 | — | — |
| `GaloisProof` | 301 | 107,314 | 86,606 | 20,708 |
| `RH` | 4 | 59 | — | 50 (+ `Main.lean` 9) |
| `ConditionalH` (side library) | 4 | 388 | — | — |
| `SiegelZeros` (side library) | 10 | 2,195 | — | — |
| **total** | **1,339** | **348,199** | | |

The import closure of the 4/5 strip (`Strip.New.Strip.FourFifths`) is 150,527 code lines in 481 modules, and that of
the 3/4 strip (`Strip.New.Strip.Cover.FinalMain`) is 180,600 in 684; the cover layer itself is 22,731 code lines in
183 modules. Both closures include `Comparison`. The `Lib`/`New` sorting is upstream's working classification. Counted by declaration rather than by file,
`GaloisProof` is 98.0k (`src/Galois/Proof/README.md`).

## Not claimed

- No Galois-free proof of RH. Our analysis (paper only, refereed only by AI agents) reduces the remaining
  Galois-free gaps to bounds on congruence numbers of theta lifts, which as far as we know need Galois methods.
- No new mathematics inside `Galois/Proof`, and no claim that the strips are the first Galois-free half-planes
  (related work: `COMMUNITY.md` §3).
- No claim to the proof: it is Alpöge's, with Claude; the readable edition is Sernau's; the community maintains it.
- We do not redistribute third-party papers, PDFs or transcriptions. The published `notes/` contain only our own
  writing, which cites its sources by name and link.

**Exploratory, not machine-checked.** Described in our working notes, which are not published here: a Galois-free
route to one of the strip's rank lemmas that would need Arthur's classification of automorphic forms, and a
paper-level Λ ≤ 0.1078 obtained by feeding our 4/5 strip into the method of Hakimoglu-Brown (arXiv 2610.12803). The
last section of `notes/explainer/` summarises what is open.
