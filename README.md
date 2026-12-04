# The Riemann hypothesis in Lean, layer by layer

This is a reorganised edition of the Lean 4 proof of the Riemann hypothesis and of GRH for Dirichlet
L-functions. The proof is Levent Alpöge's, with Claude. The code is Sernau's readable edition, as
maintained by the community in
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis),
which remains the authoritative version.

The community proof is one large development, over 300,000 lines of code. This edition splits that same proof
into layers, so that it can be read in order, from the foundations to the main theorem. Each layer is its own Lean
library, with a short, named interface to the next.

We also proved weaker results from the base layer, `Strip`, alone: ζ and every Dirichlet L-function have no zeros
with `Re s > 4/5`, proved without Galois theory. This needed a different ending to the argument and new choices of
its parameters.

This is an independent edition, not part of the community project. Most of the work was done by Claude agents
directed by the repository owner, and none of it has been reviewed by a human mathematician.

## Main results

The first is the community's proof; the three marked *new* are ours, built on its machinery. All are checked by
Lean's kernel, using only Lean's three standard axioms.

| result | what it says |
|---|---|
| **RH and GRH** | the community's proof, rebuilt in layers: the five theorems of `Main.lean`, with their statements unchanged |
| **Galois-free strips** (new) | ζ and every Dirichlet L-function have no zeros with `Re s > 4/5` (also 5/6 and 6/7), using the `Strip` layer alone |
| **de Bruijn–Newman** (new) | Λ ≤ 9/50, from the 4/5 strip, using Peter W. Murphy's Lean conversion from a zero-free half-plane ([code](https://github.com/DrMurphyIsIn/qrh-debruijn-newman), [paper](https://doi.org/10.5281/zenodo.24697843)) |
| **Galois interface** (new) | the proof's input from Galois representations, isolated as five named facts; RH follows from them, and the deep part of the proof only has to prove them |

These are not the first Galois-free half-planes. OpenAI's *The Quasi-Riemann Hypothesis* (2026) proves
`Re s > 7/8`, by a different method and for a wider class of L-functions.

## The layers

Read from top to bottom; each layer builds only on the ones above it.

```
  Statements  the frozen statements (imports only Mathlib)                   14 lines
   │
   │
  Strip       the Galois-free base: Re s > 4/5, 5/6, 6/7                    150k
   │                                     └── Corollaries: Λ ≤ 9/50            4k
   │
  Twist       Theorem B in full, and Theorem C at a chosen twist ⇒ GRH       30k
   │          (assuming suitable twists exist)
   │
  Galois      Glue: five Galois facts ⇒ suitable twists exist               24k
   │          Discharge: proves the five facts                             108k
   │
  RH          riemannHypothesis and GRH                         (Main.lean)
```

Each library imports only the libraries above it, never the ones below. So any layer builds on its own: `Strip`,
for example, needs none of the Galois libraries.

`Glue` and `Discharge` are this edition's names for the two halves of the Galois layer: `Glue` connects the
five Galois facts to `Twist`, and `Discharge` proves them (in the proof-assistant sense of discharging an
assumption).

`Statements` holds the official statements of RH and GRH that the final theorems are checked against. The strip
results don't go through it: they are stated directly in terms of Mathlib's ζ and Dirichlet L-functions.

## Building

```
lake exe cache get                     # prebuilt Mathlib and Tau Ceti (see CACHE.md)
lake build                             # the proof; this edition's own modules build from source
lake build Corollaries ConditionalH    # the side libraries
```

To check the statements, [Comparator](https://github.com/leanprover/comparator) compares `Challenge.lean` with
`Main.lean` (`comparator.json`). What you have to trust is `src/Statements.lean`, the five statements in
`src/Main.lean` and the axiom list.

## Where to read next

- [OVERVIEW.md](OVERVIEW.md): the full account, covering each layer's story, the names, the gates, sizes,
  notation, and what is and is not claimed.
- [ABC.md](ABC.md): Theorems A, B and C, with their Lean names.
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
[doi 10.5281/zenodo.24697843](https://doi.org/10.5281/zenodo.24697843)). Apache-2.0; see `LICENSE` and
`NOTICE`. The history is the community's up to c8c3fcf76, followed by our changes.
