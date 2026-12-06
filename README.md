# The Riemann hypothesis in Lean, layer by layer

This is a reorganised edition of the Lean 4 proof of the Riemann hypothesis and of GRH for Dirichlet
L-functions. The proof is Levent Alpöge's, with Claude. The code is Sernau's readable edition, as
maintained by the community in
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis),
which remains the authoritative version.

**The idea, briefly.** Chebyshev bounded primes using the binomial coefficient C(2n, n): many primes are forced to
divide it, yet it cannot be too large. The proof does the same with a far richer object, a chain of m theta lifts
of automorphic forms. It measures the chain from above, using the divisibility, and from below, using the product
formula. The gain grows like m and the costs like m², so the best chain has m ≈ √x, which gives exactly the error
term RH needs. [OVERVIEW.md](OVERVIEW.md#the-proof-in-one-page) tells this in six steps.

The proofs of the strips, of RH and of the Siegel-zero bound below all end by comparing divisibility against size.
The twisted form of that comparison is stated once, in the bottom layer `Comparison`. Its shortest complete use is
the side library `SiegelZeros`: a 2,200-line Lean proof of OpenAI's theorem excluding Landau–Siegel zeros, in
Alpöge's reading the same kind of argument with multiplicity one. It is a good place to start
([its README](src/SiegelZeros/README.md)).

The community proof is one large development, over 300,000 lines of code. This edition splits that same proof
into layers, so that it can be read in order, from the foundations to the main theorem. Each layer is its own Lean
library, with a short, named interface to the next.

We also proved weaker results from the base layer, `Strip`, alone: ζ and every Dirichlet L-function have no zeros
with `Re s > 3/4`, proved without Galois representations. This needed a different ending to the argument, new
choices of its parameters, and for 3/4 a new counting argument (the cover layer in `Strip`).

"Galois-free" in this repository means exactly that: no Galois representations, Selmer groups or Ribet's method, and
none of the geometry behind them. It does not mean free of class field theory, which `Strip` uses for two classical
facts about quadratic extensions ([details](src/Strip/README.md)).

This is an independent edition, not part of the community project. Most of the work was done by Claude agents
directed by the repository owner, and none of it has been reviewed by a human mathematician.

## Main results

The first is the community's proof; the rows marked *new* are ours, built on its machinery. All are checked by
Lean's kernel, using only Lean's three standard axioms.

| result | what it says |
|---|---|
| **RH and GRH** | the community's proof, rebuilt in layers: the five theorems of `Main.lean`, with their statements unchanged |
| **Galois-free strips** (new) | ζ and every Dirichlet L-function have no zeros with `Re s > 3/4` (also 4/5, 5/6 and 6/7), using the `Strip` layer alone |
| **de Bruijn–Newman** (new) | Λ ≤ 1/8, from the 3/4 strip, using Peter W. Murphy's Lean conversion from a zero-free half-plane ([code](https://github.com/DrMurphyIsIn/qrh-debruijn-newman), [paper](https://doi.org/10.5281/zenodo.24697843)) |
| **Galois interface** (new) | the proof's input from Galois representations, isolated as five named facts; RH follows from them, and the deep part of the proof only has to prove them |
| **No Siegel zeros** (new Lean proof) | OpenAI's theorem (2026) that a quadratic Dirichlet L-function has no real zero closer to 1 than `c / log q`, proved in Lean in `SiegelZeros`; its last step is the same comparison theorem the proof of RH uses |

These are not the first Galois-free half-planes. OpenAI's *The Quasi-Riemann Hypothesis* (2026) proves
`Re s > 7/8`, by a different method and for a wider class of L-functions.

## The layers

Read from top to bottom; each layer builds only on the ones above it.

```
  Statements  the frozen statements (imports only Mathlib)                   14 lines

  Comparison  size against divisibility: the final comparison              0.7k
   │                                     └── SiegelZeros: no Siegel zeros   2.2k
   │
  Strip       the Galois-free base: Re s > 3/4 (and 4/5, 5/6, 6/7)          193k
   │                                     └── Corollaries: Λ ≤ 1/8             4k
   │
  Twist       Theorem B in full, and Theorem C at a chosen twist ⇒ GRH       30k
   │          (assuming suitable twists exist)
   │
  Galois      Interface: five Galois facts ⇒ suitable twists exist          24k
   │          Proof: proves the five facts                                 108k
   │
  RH          riemannHypothesis and GRH                         (Main.lean)
```

Each library imports only the libraries above it, never the ones below. So each layer builds without the ones
below it: `Strip`, for example, needs none of the Galois libraries. `Comparison` imports only Mathlib and Tau Ceti,
and `SiegelZeros` imports no library of this repository except `Comparison`; nothing imports `SiegelZeros`.

The Galois layer has two halves. `Galois/Interface` states the five Galois facts and derives the twists from them;
its own reasoning uses no Galois representations. `Galois/Proof` proves the five facts, and it is the only part
of the proof that uses Galois representations.

`Statements` holds the official statements of RH and GRH that the final theorems are checked against. The strip
results don't go through it: they are stated directly in terms of Mathlib's ζ and Dirichlet L-functions.

## Building

```
lake exe cache get                     # prebuilt Mathlib and Tau Ceti (see CACHE.md)
lake build                             # the proof; this edition's own modules build from source
lake build Corollaries ConditionalH SiegelZeros
                                       # side libraries: Λ ≤ 1/8, RH from an explicit hypothesis,
                                       # and no Siegel zeros
```

To check the statements, [Comparator](https://github.com/leanprover/comparator) compares `Challenge.lean` with
`Main.lean` (`comparator.json`). What you have to trust is `src/Statements.lean`, the five statements in
`src/Main.lean` and the axiom list.

## Where to read next

- [OVERVIEW.md](OVERVIEW.md): the full account, covering the proof step by step, each layer's story, the names, the checks, sizes,
  notation, and what is and is not claimed.
- [ABC.md](ABC.md): Theorems A, B and C, with their Lean names.
- [src/SiegelZeros/README.md](src/SiegelZeros/README.md): the short worked example, with a table mapping each of its
  steps onto the proof of RH.
- `src/<Layer>/README.md`: a reading order for each library.
- [notes/explainer](notes/explainer/index.html): an illustrated explainer of the idea of the proof. Open it in a browser.
- [COMMUNITY.md](COMMUNITY.md): credits and related work.
- [README-community.md](README-community.md), [GUIDE.md](GUIDE.md): the community's own documentation
  (pre-layered paths).

## Credits and licence

The proof is Levent Alpöge's, with Claude. The readable edition is Sernau's
([lsernau/grh-lean](https://github.com/lsernau/grh-lean)), and the community maintains it. Tau Ceti supplies much
of the classical background. The de Bruijn–Newman development is Peter W. Murphy's
([DrMurphyIsIn/qrh-debruijn-newman](https://github.com/DrMurphyIsIn/qrh-debruijn-newman); paper and archive:
[doi 10.5281/zenodo.24697843](https://doi.org/10.5281/zenodo.24697843)). The Siegel-zero theorem and its proof
are OpenAI's (*Uniform exclusion of Landau–Siegel zeros*, 2026); the Lean proof in `SiegelZeros` is ours, and
reading it as an instance of the twisted comparison follows Nelson's GRH workbook (§7.4). Apache-2.0; see `LICENSE` and
`NOTICE`. The history is the community's up to c8c3fcf76, followed by our changes.
