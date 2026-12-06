# `Corollaries`: de Bruijn–Newman from the strip

*Library `Corollaries` (`src/Corollaries/`). Not a default build target: build it with `lake build Corollaries`.*

## What this library proves

| theorem | statement | file |
|---|---|---|
| `New.DBN.H_zeros_real_of_one_eighth_le` | `∀ t, 1/8 ≤ t → ∀ z, DBN.H t z = 0 → z.im = 0` | same |
| `New.DBN.H_zeros_real_of_le_nine_fiftieths` | `∀ t, 9/50 ≤ t → ∀ z, DBN.H t z = 0 → z.im = 0` | `Corollaries/DBN/FromStrip.lean` |
| `New.DBN.H_zeros_real_of_le_two_ninths` | the same for `t ≥ 2/9` | same |

The `1/8` theorem (θ = 3/4, from the 3/4 strip) supersedes the other two, which are kept for the record.

`DBN.H t z = ∫₀^∞ e^{tu²} Φ(u) cos(zu) du` is the de Bruijn–Newman heat-flow family in the Polymath15
normalisation (`Corollaries/DBN/DBNDefs.lean`). So the first theorem says that the de Bruijn–Newman constant
satisfies Λ ≤ 1/8 = 0.125 (the `9/50 = 0.18` and `2/9` theorems are weaker). It is stated without `sInf`: the set of good times is never formed.

**Machine checks.** Both theorems print the three standard axioms (the `1/8` one checked by `#print axioms`), and `leanchecker` passes on
`Corollaries.DBN.FromStrip`. On the original branch `dbn-45`, Lean's kernel replayed the whole closure (about
178,600 declarations) from an export; nanoda was not run on that export. An AI review checked that `DBN.H` is the
Polymath15 `H_t` and that `H₀ = ξ/8` is proved, not assumed.

## Inputs

Only `Strip`: `New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34` (for the `1/8` theorem),
`New.Strip.zeroFree_four_fifths` and `New.Strip.zeroFree_five_sixths`. Nothing from `Twist`,
`Galois` or `RH`, and no Tau Ceti import. This library sits directly on the base, beside `Twist`.

## Key ideas in reading order

1. **The conversion.** `Corollaries/DBN/DBNZeroFreeHalfplane.lean`, `dbn_real_zeros_of_zeta_halfplane θ`: if ζ has
   no zeros in `Re s > θ`, every zero of `H_t` is real for `t ≥ 2(θ − 1/2)²`. By the functional equation the zeros
   of `H₀` lie within `Δ = 2(θ − 1/2)` of the real axis, and de Bruijn's estimate makes such zeros real by time
   `Δ²/2`.
2. **The representation `H₀(z) = ξ(1/2 + iz/2)/8`.** `dbn_H0_eq_xi` in `DBNXi.lean`, assembled from
   `DBNXiCos.lean`, `DBNGKernel.lean`, `DBNXiIBP.lean` and `DBNXiRiemann.lean`.
3. **De Bruijn's theorem in parametric form.** `DBNM1Parametric.lean`, with the Hadamard-product files
   (`DBNHadamard*.lean`), `DBNHeatApprox.lean`, `DBNHurwitz.lean` and `DBNStep.lean`.
4. **The link.** `Corollaries/DBN/FromStrip.lean`: take θ = 3/4 (threshold 1/8), θ = 4/5 (9/50) and θ = 5/6 (2/9).

## Lib vs New

There is no `Lib/`/`New/` split here. `DBN/` holds the port, and `DBN/Lc/` holds a shim of the Li-criterion
definitions. All the mathematics is classical: de Bruijn (1950), Newman (1976), the Polymath15 set-up.

**Provenance.** The Lean development is not ours. Twenty of the 21 files are a port of
[DrMurphyIsIn/qrh-debruijn-newman](https://github.com/DrMurphyIsIn/qrh-debruijn-newman) at b96cb435
(Apache-2.0; author Peter W. Murphy). Its 19 `DBN*.lean` modules were developed in the Arda repository
([DrMurphyIsIn/Arda](https://github.com/DrMurphyIsIn/Arda) at 9d224adf, `telperion/examples`, Apache-2.0). We port
18 of them; `DBNRealZerosIffFinal.lean` is not needed. `Lc/` is from Nicholas Bulka's
[li-criterion-rh-equivalence-lean](https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean) at 35df682f
(Apache-2.0), as trimmed by qrh-debruijn-newman. The upstream development proves the conversion for any θ and
applies it to OpenAI's 7/8 strip (Λ ≤ 9/32).

Our changes: the port to our Lean and Mathlib pins (import paths, build options, six small proof repairs for
Mathlib drift, two of them upstream's own patches), removal of declarations nothing here uses, and the three-theorem
link `FromStrip.lean`. No kept statement changed. The per-file list of changes is in the provenance header (the
first comment) of each file; the repository `NOTICE` records the port.

**Context.** The best peer-reviewed bound we know of is Λ ≤ 0.2 (Platt–Trudgian, 2021), and 1/8 and 9/50 are below it.
Unreviewed 2026 preprints claim lower values: for example Planat (arXiv 2610.18214) claims Λ ≤ 0.1486 under a
hypothesis. We have not verified these. The full proof of RH gives Λ = 0. The interest of this corollary is only
that it follows from the Galois-free base.

## Size

21 modules, 5,489 physical lines, **3,574 code lines** (`DBN/`
3,446, `DBN/Lc/` 128).

## Notes

- **Upstream headers kept verbatim.** Below each provenance header, the original header is kept as it was, so some
  of them list declarations that the port removed, or cite `AxiomGuardDBN.lean` and `DBNRealZerosIffFinal.lean`,
  which are not ported. The provenance header says so. `DBNDefs.lean`'s header now says where `H₀ = ξ/8` is proved
  (`DBNXi.lean`), a change recorded in its provenance header.
- **Copyright line.** The upstream `DBN*.lean` files carry no copyright line, so none is added; the `NOTICE` names
  the author from the source repository's citation file.
- **Namespaces.** The ported files use `DBN.*`; the link uses `New.DBN.*`.
- **Not in Lean.** Feeding the 4/5 strip into Hakimoglu-Brown's method (arXiv 2610.12803, not peer-reviewed) gives
  Λ ≤ 0.1078 on paper. That is not formalised here, and it has been checked only by an AI review, as a
  conditional statement.
