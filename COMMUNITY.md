# Credits, related work and status of findings

*Who did what, and where it shows up in this edition. "We" and "our" mean the repository owner, working mostly
through Claude agents. Nothing here has been reviewed by a human mathematician. Zulip references are to the public
view of the G.R.H. Polymath Zulip (https://rh-polymath.zulipchat.com/); threads are cited by channel and topic name.
Listing a work here records that we read or used it; it is not an assessment of the work.*

**In one line:** the proof is Levent Alpöge's, with Claude; the readable edition is Sernau's; the community
maintains it. This edition reorganises that proof into layers and adds the Galois-free strips, the de Bruijn–Newman
corollary, the Galois interface, and a Lean proof of OpenAI's exclusion of Siegel zeros whose last step is the same comparison theorem.
Our changes are everything under `src/` that differs from the community tree at c8c3fcf76, plus `notes/`.

## 1. The proof and the code base

| who | where | what we used | where it shows up |
|---|---|---|---|
| Levent Alpöge, with Claude | the original Lean archive | the proof: every theorem in `Strip`, `Twist` and `Galois/*` except those listed in §4 | all layers |
| Sernau | [lsernau/grh-lean](https://github.com/lsernau/grh-lean): the readable edition `grh/` and the compact edition `grh-compact/` | the readable edition is the code we reorganised (through the community tree, whose `main` has been based on it since 25 Nov 2026); `GUIDE.md`, `INDEX.md`, `REFERENCES.md`, `CONTENTS.md` (in `docs/upstream/`) are its documentation. | all layers |
| Community maintainers and contributors | [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) (`docs/upstream/CONTRIBUTORS.md`, `ATTRIBUTION.md`) | the maintained tree (our base: c8c3fcf76, 3 Dec 2026, merged into the layered edition); `Statements.lean`, the statements of `Main.lean`, `Challenge.lean`, `comparator.json`, the build cache | `Statements`, `RH`, all layers |
| Lean FRO and Comparator authors | [leanprover/comparator](https://github.com/leanprover/comparator) | statement checking of `Main` against `Challenge` | `Statements` |
| Tau Ceti project | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) (pin 1fb0789b) | heights (`HeightLe`, `PrimePadicIso`), the zero-free region behind the strips' PNT, the zero-free disc near 1 (adapted from our own lemma), Laplace-transform steps of the one-sided criterion, `ColengthDvd`, fibre measures, `FrobeniusCycle`, `legendreTwist`, `IsGeneratorModKer`, many analytic and algebraic lemmas and, increasingly, the classical background. Tau Ceti's ShortGRH roadmaps are the planned source for parts of `Galois/Proof` | all layers |
| liubaiying101 (Liu) and co-authors | [extended-riemann-hypothesis-totally-real-CM](https://github.com/liubaiying101/extended-riemann-hypothesis-totally-real-CM), PR #8 (Tau Ceti bump and dedup) | its Tau Ceti dedup, replayed here (about −3.3k code lines in `Strip`) | `Strip` |

## 2. Community posts that shaped the structure or the docs

| who | where | what we used | where it shows up |
|---|---|---|---|
| Daniel Rui | Zulip, *overall structure* › "Shorter (AI written) outline, following Rubinstein/Workbook" (1–2 Dec 2026) | (a) the "arithmetic matrix system": Theorems A, B, C as independent claims about one tuple. (b) "TwistyC": Theorem C as a Galois part G plus an evaluation part Aut, with `Z(1)/Z(ϑ)` a product of one-step ratios; we use (b) as the boundary between `Twist` and `Galois`. The Lean statement at that boundary is `New.LiftHeightsExist`, and the product formula is upstream's `exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`. (c) His accounting of the level-prime cost (quadratic in `m` in the proof as written), which our docs follow | `ABC.md`, `Twist`, `Galois/Interface` |
| Will Sawin | Zulip announcements, "Next steps: Human-written statements" (1 Dec), and the earlier suggestion to split the proof into parts with simple interface theorems | the aim of per-layer interface statements, and the style of `ABC.md` | README, `ABC.md`, `Strip` |
| Michael Rubinstein | [outline of the proof](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) (v1.5) | the statements of (A), (B), (C) (§§9, 12–14), which `ABC.md` paraphrases | `ABC.md` |
| Paul Nelson | [grh-workbook](https://ultronozm.github.io/grh-workbook/); Zulip "Weaker result with simpler proof?" | the workbook's notation (Overview §9, Ch. 36), used wherever it has a symbol; the remark that a version without the final division gives `x^{Cε}(m² + x/m)`, i.e. 2/3; §7.4, which reads the Siegel-zero bound as an instance of the twisted comparison, the idea behind `SiegelZeros`' last step | `ABC.md` (notation table), `Strip`, `SiegelZeros` |
| Kyle Pratt | Zulip "Weaker result with simpler proof?" (25 Nov) | the question that the Galois-free strips address | `Strip` |
| Flamandzki | [Zenodo 10.5281/zenodo.24572321](https://doi.org/10.5281/zenodo.24572321); github Flaman55/RHStructure; Zulip "Where the exponent 1/2 is set" | the Stepanov-style picture and `m² ≲ x` as the place where ½ is set; our strip account (`m·k ≲ x`, so `Re s > e/(e+1)`) uses the same frame | `Strip`, README |
| Lior Silberman; Terence Tao | Zulip *general* (2 Dec) | the exposition "Landau's theorem converts the one-sided bound to RH; the heavy lifting is the log-product bound", which `Strip` follows | `Strip` |
| Hiroyuki Nashida | Zulip *overall structure* › "A guidebook to the overall structure of the Sernau proof"; Zenodo r9, 2 Dec 2026, [doi 10.5281/zenodo.24751896](https://doi.org/10.5281/zenodo.24751896) (CC BY 4.0) | its 19-stage map of the readable edition (lsernau/grh-lean 72fead10), cross-checked against our layers: stages 1–3 and 6–10 are in `Strip`; 4, 5, 11–13 and 19 in `Twist`; 14–18 in `Galois/Interface` | `Strip` (related work) |
| Frustaci; Huang | Zulip "Domain lattice slopes — Huang's Hypothesis 4.4.7" (1 Dec); Huang, hexagon 2611.00833 §4.4 | the question whether the proof needs a quantitative arithmetic Hilbert–Samuel bound, which we checked for this edition's declaration cones | `Strip` |
| Caceres | Zulip, thread on the one-sided Landau step | discussion of the one-sided Landau step | — |
| Shore | Zulip; the `cone-decls` / `constants.csv.gz` dependency dataset | a public dependency dataset; our layer sizes come from our own dumps | — |
| Adriazola (jimjamzola) | [RH-Alpoge-Reconstruction](https://github.com/jimjamzola/RH-Alpoge-Reconstruction) | companion reading | — |

## 3. Related work

Claims in the works below are those of their authors; we have not verified them.

| who | where | relation to this edition |
|---|---|---|
| OpenAI | *The Quasi-Riemann Hypothesis* (Sep 2026; github openai/math) | prior work: the first Galois-free zero-free half-plane, `Re s > 7/8`, Lean-formalised, for ζ, Dirichlet L and finite-order Hecke L over ℚ(√−3) |
| OpenAI | *Uniform exclusion of Landau–Siegel zeros* (1 Oct 2026); its own Lean proof is in github openai/math | the theorem and proof formalised in `SiegelZeros` (our Lean proof is independent, about 2,200 lines, mainly because it reuses Tau Ceti); "Stepanov without multiplicity" in Alpöge's remark |
| B. Green | *On Landau–Siegel zeros* (hexagon 2610.00311) | a version of the Siegel-zero argument with multiplicities; not used |
| Hu | hexagon 2610.00216; Lean: [Rogerhu12/hecke-seven-eighths](https://github.com/Rogerhu12/hecke-seven-eighths) | `Re s > 7/8` for every Hecke L-function of every number field, Lean-formalised (by its author's account; not built by us) |
| Liu; Xu–Sang | arXiv 2610.12234, 2610.26835 (Liu); arXiv 2610.15291 (Xu–Sang) | refinements of the 7/8 exponent |
| Alpöge | "Remark", [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf) | the author's own short account of how the proof was conceived: the argument descends from Stepanov's, and the chain of theta lifts stands in for (mimics) multiplicity; a rough timeline provided by Claude, which he paraphrases and warns may be inaccurate, especially where Claude rather than he is the expert |
| Alpöge (quoted by Helfgott); Sawin | Zulip "A post by L.A." (2 Dec) | an earlier quasi-RH route of Alpöge's, reconstructed by Sawin via the Brubaker–Bump–Friedberg–Hoffstein formula on metaplectic covers of `GL_r` |
| A. Grant | "Arithmetic and geometric scales in the Alpöge–Claude argument" ([grantaj/math](https://github.com/grantaj/math), `papers/two-scale`) | a two-scale reparametrisation of the compact edition, `Re s > 1 − q/2` for `½ ≤ q ≤ 1`, using the Galois input; the same separation of chain length from cut-off as our `ExponentProfile`, on the other route |
| Planat | arXiv 2610.18214 | a conditional bound on the de Bruijn–Newman constant |
| Hakimoglu-Brown | arXiv 2610.12803 | a method for de Bruijn–Newman bounds from zero-free half-planes |
| Holtz | arXiv 2612.03144 | an exposition |
| Banks | *The Alpöge-Claude proof of the Riemann hypothesis*, arXiv 2612.09198 | an exposition, signed by Banks as sole author. By its acknowledgments Claude drafted and revised most of the text and supplied the last argument of §9, and its §10.4 says nothing in it is certified by Lean. Its skeleton, statements, constants and Lean names agree with this tree where we checked them. It describes upstream's parameters (ranks `r ≈ x⁵`, scale gaps `x^{10⁶}`), not ours (`r ≈ e⁵⁰ x³`, `k ≈ e⁵⁰ m⁶`; `Strip/New/ExponentProfile.lean`), and has no `Twist`/`Galois` cut. Its §2.2 leaves open whether the twist must vary; `Explanations/NoGlobalTwist.lean` settles that for the proof's own notion of a regular family. Its §4.1 is the clearest account we know of where the proof uses choice (see `OVERVIEW.md`, Machine-checked results). Read in full (HTML version); not refereed |
| Granville | *Consequences of "No Siegel zeros"*, arXiv 2611.40179 | related work for `SiegelZeros`: by its author's account a more precise and arguably easier version of OpenAI's proof that there are no Siegel zeros, with explicit consequences (a bound for `L′/L(1, χ_d)` and an elementary explicit Linnik theorem); read at abstract level |
| Askianakis | *Recombining earlier mathematics in an AI-assisted proof: The Alpöge–Claude Lean proof of the Riemann hypothesis*, arXiv 2612.00887 | related work for `notes/ARCHITECTURE.md` §§5b–6 (what is new and what is classical), on a different edition: a census of 58 selected inference steps in Alpöge's original Lean archive (20 Nov 2026), each compared with dated earlier literature. By its author's count, 48 have an earlier argument doing the whole step and 7 of the other 10 follow by combining earlier techniques; the 3 left open include the iterated theta lifts, and a reconstruction of the whole proof from prior work stays conditional on one shared weighted prime-power estimate. It works step by step, where our table is per classical theory; the selection is retrospective and, as the paper says, does not cover the whole proof. Paper read; its companion atlas not examined |
| Takamatsu et al. | *Pruned or Rewritten? Tracing Declarations Across Three Versions of a 17-Million-Line Lean Proof of the Riemann Hypothesis*, arXiv 2611.38669 | related work on where this edition's base came from: a declaration-level comparison of the original archive, a volunteer consolidation of it, and the community tree once it switched to Sernau's readable edition (commit 3b68810, 26 Nov 2026), which is the line our base descends from (§1). By the authors' count only 47 of about 26,000 declarations of the readable edition (0.18%) have an exact counterpart in the consolidated original, 9 of them the statement file's theorems and definitions. Deleting everything unreachable from the main theorems would have removed under 3% of the consolidated original's declaration lines, so they conclude the reduction came from rewriting, not pruning. Discussion and results sections read (HTML version); their companion paper on unused declarations, arXiv 2611.37167, not read |
| Dehaye and Fröhlich | *Normalizations and recursions in the Lean proof of GRH*, arXiv 2612.04205; Lean: [DataDotFoundation/Hook-RH](https://github.com/DataDotFoundation/Hook-RH) | related work, called preliminary by its authors: a study of the condensed proof's normalisations and of its hook-number and Gram-determinant bounds. It re-derives the twisted comparison (`New.TwistedLattice.covolume_add_index_nonneg`) place by place, gives an exact form of the chain ratio `Z(ϑ)/Z(1)`, and proposes smaller explicit exponents for some scale constants. Not built or checked by us; nothing of it is used here |
| Ruida Di | *Human Readable Proof of GRH* (drdmath.github.io/grh/) | an AI-assisted human-readable reconstruction; a cross-check for these READMEs |
| AxiomMath | [AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real) (hexagon 2611.01389) | ERH for Dedekind zeta functions of totally real fields (and CM fields), conditional on three published theorems taken as axioms (Yuan–Zhang, Dasgupta–Kakde, Dasgupta–Kakde–Silliman–Wang) |
| Liu and Richey | [liubaiying101/extended-riemann-hypothesis-totally-real-CM](https://github.com/liubaiying101/extended-riemann-hypothesis-totally-real-CM) | ERH for Dedekind zeta functions of totally real and CM fields on the same upstream, with two published theorems (Dasgupta–Kakde, Dasgupta–Kakde–Silliman–Wang) taken as axioms; Liu's PR #8 is credited in §1 |
| Frank Calegari | [Bounds on K-groups and reducible modularity lifting](https://galoisrepresentations.org/2026/11/25/bounds-on-k-groups-and-reducible-modularity-lifting/) (Persiflage, 25 Nov) | the automorphy-lifting theorem and K-group bounds that Alpöge's original archive used and the short proof dropped; none of it is among the five facts of `Galois/Interface` |
| Chris Birkbeck | [notes on candidate results in the original archive](https://cbirkbeck.github.io/rh-formal-proof-notes/) (Lean Zulip "Preserving formalisations no longer needed for GRH") | statements in the original archive that may be new results; one (an anticyclotomic twisting theorem with short Selmer groups) corresponds to our `twisting` field |
| David Loeffler | Lean Zulip "Why clean up the proof" and "Cleaning up Levent's proof" (23 Nov) | the observation that the original states full local Langlands but never proves or needs it; the same question, what the proof really depends on, behind our Galois interface |
| Anton Mellit | [theory-layer-rh](https://github.com/anton-mellit/theory-layer-rh) | a short, Mathlib-free trusted statement of RH on top of an untrusted proof layer; a different take on the role of our `Statements` |

**Further reading in Nelson's workbook** (*GRH via exercises*, linked above; chapter titles as of its update of
5 December 2026). These chapters treat, on paper, parts that this edition has as separate libraries or theorems:
- Ch. 5, "Size against divisibility", and Ch. 7, "A twist for each prime": the comparison of `Comparison`
  (Ch. 7's twisted comparison is `New.TwistedLattice.covolume_add_index_nonneg`);
- Ch. 6, "Stepanov without multiplicity": the Siegel-zero argument of `SiegelZeros`;
- Ch. 8, "The chain and the square root": why `m ≈ √x` (see `ABC.md`, Where the exponent ½ is set);
- Ch. 9, "Few translates span": the abstract step of Theorem B;
- Ch. 87, "Theorem C": Theorem C from its inputs, the same cut as `Twist` / `Galois` here.

## 4. Other sources in the code

| who | where | what we used | where it shows up |
|---|---|---|---|
| Peter W. Murphy | [DrMurphyIsIn/qrh-debruijn-newman](https://github.com/DrMurphyIsIn/qrh-debruijn-newman) (b96cb435, Apache-2.0), whose `DBN*.lean` modules were developed in [DrMurphyIsIn/Arda](https://github.com/DrMurphyIsIn/Arda) (9d224adf, `telperion/examples`, Apache-2.0) | the whole de Bruijn–Newman development (`dbn_real_zeros_of_zeta_halfplane`, `dbn_H0_eq_xi`), ported to our pins with small proof repairs and unused declarations removed; no kept statement changed | `Corollaries` (all of `DBN/` except `FromStrip.lean`); provenance header in each file, and `NOTICE` |
| Nicholas Bulka | [li-criterion-rh-equivalence-lean](https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean) (35df682f, Apache-2.0) | the ξ definitions shim, as trimmed by qrh-debruijn-newman | `Corollaries/DBN/Lc/` |
| Polymath15; Rodgers–Tao | arXiv 1904.12438; Forum Math. Pi 8 (2020) | the normalisation of `H_t` | `Corollaries` |
| OpenAI | as in §3 | also the shape of the DBN hypothesis (a zero-free half-plane for ζ) | `Corollaries` |

## 5. Our findings

Status: **Lean** = statement and proof machine-checked (standard axioms; kernel replay as stated). **graph** =
computed from a compiled declaration dump, not a Lean theorem. **AI-refereed** = checked by a separate adversarial
agent, not by a person. Some details are in `notes/`; most of our working notes are not published.

| finding | status |
|---|---|
| One exponent profile for RH and the strips (`New.ExponentProfile`); Theorem B's rank exponent for RH lowered from upstream's 9 to 6 (`k ≈ e⁵⁰ m⁶`, the main-term scale `k ≳ m⁶` itself) | Lean |
| `Re s > 6/7` for ζ and all Dirichlet L, Galois-free (first proved directly at the profile `strip`; now a corollary of 3/4) | Lean (leanchecker); independent agent verification of the direct proof |
| `Re s > 5/6`, first proved directly by S1 (Theorem C at the trivial twist) and B1 (one translate, from the near-isometry); now a corollary of 3/4 | Lean (leanchecker; nanoda on the direct proof); AI-refereed |
| `Re s > 4/5` (honest `Count` bounds, two-scale `OrbitSize`, error unit `n⁴`, profile ⟨5, 4, 13⟩) | Lean (leanchecker + nanoda); AI-refereed |
| Λ ≤ 9/50 (and ≤ 2/9) from the 4/5 and 5/6 strips, through Murphy's conversion (superseded by 1/8) | Lean (kernel replay of the closure; nanoda not run). The conversion is his; the strips are ours |
| The Galois input as one structure of five fields; RH from it | Lean; "no Galois-representation theorem in the closure of `riemannHypothesis_of_galoisInput`" is graph, AI-refereed |
| `LiftHeightsExist` as the gateway; RH from an explicit hypothesis (H), shown consistent | Lean; "(H) repackages the gateway" is AI-refereed |
| No Siegel zeros (OpenAI's theorem) in about 2,200 lines, its squeeze an instance of the twisted comparison of `Comparison` | Lean (leanchecker on every `SiegelZeros` module); not compared line by line with the paper by an independent referee |
| The layered edition: 7 libraries plus the side libraries `Corollaries`, `ConditionalH` and `SiegelZeros`; no library imports a later one, and each library builds alone | Lean (build checks); the layer map is graph |
| The fields of `GaloisInput` nest: `ribet` covers 90.9k of `Galois/Proof`'s 98.0k declaration lines, `twisting` the rest, `oddClasses` adds 0 there (`Galois/Interface` still needs its size bound) | graph |
| The strips assume PNT with log-power savings at `x₁`, a zero-free disc near 1, and `L(1, χ) ≠ 0`; PNT cannot be bootstrapped | read in Lean; AI-refereed |
| The level-prime cost is quadratic in `m` in the proof as written (agreeing with Rui); a level prime used only at the last transition would make it linear | quadratic: read in Lean; linear: calculation only, not built |
| No dependence on Huang's Hypothesis 4.4.7 in this edition | graph + source reading |
| Every one of the seven ideas is load-bearing (ablation, 29 Nov 2026, on the readable edition's profile `r ≈ x⁵`; not re-run on this edition's `rh` profile) | budget arithmetic checked in Lean outside this repository; the decomposition into ideas is ours, AI-reviewed |
| Λ ≤ 0.1078 from our 4/5 and Hakimoglu-Brown's method | paper only; AI-refereed as a conditional statement |
| `Re s > 3/4` (cover layer: open-cell ledger at `k ≈ m³`, profile `strip34`; the half-gap exponent is 10 at `strip34` and 8 elsewhere, so RH's constants are unchanged) | Lean (leanchecker on the root modules; fresh-file statement check); AI-reviewed audit |
| Λ ≤ 1/8 from the 3/4 strip, through Murphy's conversion | Lean |
| 3/4 is the limit of the 3/4 ledger as written (every remaining cost is about `b^{n³}`); no remaining cost is confirmed as a limit of the method: the lattice-count exponent is padding, and the rest comes down to the distribution of rational near terms, which is open | our analysis and AI referees' reports; not machine-checked |

What is not claimed: see `OVERVIEW.md`, Not claimed.
