# `Strip`: Galois-free zero-free strips (the base)

*Library `Strip` (`src/Strip/`). Declaration names keep the upstream namespaces (`New.*`); the folder gives the
layer.*

## What this library proves

No zero of ζ, and no zero of any Dirichlet L-function, in a fixed half-plane, without the proof's Galois input.

| theorem | statement | file |
|---|---|---|
| `New.Strip.zeroFree_four_fifths` | `4/5 < s.re → riemannZeta s ≠ 0` | `Strip/New/Strip/FourFifths.lean` |
| `New.Strip.dirichletL_ne_zero_four_fifths` | for all `N`, `χ`, `s`: `4/5 < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0` | same |
| `New.Strip.zeroFree_five_sixths`, `New.Strip.dirichletL_ne_zero_five_sixths` | the same with `5/6` | `Strip/New/Strip/FiveSixths.lean` |
| `New.Strip.zeroFree_six_sevenths`, `New.Strip.dirichletL_ne_zero_six_sevenths` | the same with `6/7` | `Strip/New/Strip/SixSevenths.lean` |
| `New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34`, `New.Strip34.Cover.dirichletL_ne_zero_three_quarters_strip34` | the same with `3/4` | `Strip/New/Strip/Cover/FinalMain.lean` |

All eight are stated against Mathlib's `riemannZeta` and `DirichletCharacter.LFunction`. The 4/5 and 3/4 theorems are
proved directly; the 5/6 and 6/7 theorems are one-line corollaries of 3/4 (since `3/4 < 5/6 < 6/7`), and their profiles
`strip56` and `strip` are kept as the routes by which those strips were first reached. The 4/5 theorems are instances
of one parametric theorem, `New.Strip.dirichletL_ne_zero_of_one_sub_inv_lt` (`Strip/New/Strip/Linear.lean`): for a strip
profile with chain length `m ≈ x^{1/μ}`, no `L(s, χ)` vanishes in `Re s > 1 − 1/μ`. That theorem is the strip case
of `New.ExponentProfile.HasMainInequality.dirichletL_ne_zero` (`Strip/New/Reduction/OneSidedBound.lean`): for any
standard profile, the main inequality at every datum gives the half-plane `Re s > 1 − 1/μ`. The proof of RH uses
the same theorem with `μ = 2` (in `Twist`). The profiles `strip`, `strip56`
and `strip45` have `μ = 7, 6, 5` (`Strip/New/ExponentProfile.lean`). The 3/4 strip is the fourth instance, at the
profile `strip34` (`μ = 4`, `New.Strip34.hasMainInequality_of_ledger` in `Strip/New/Strip/ThreeQuarters.lean`). Its
main inequality needs an open-cell ledger at the scale `k ≈ e⁵⁰ m³`, which the cover layer `Strip/New/Strip/Cover`
supplies; the other profiles get it from `10¹⁸ m⁴ ≤ k` (`New.ExponentProfile.IsFullScale`).

**"Galois-free", precisely.** The strip theorems use neither `New.GaloisInput` nor any module of `Twist`,
`Galois/Interface` or `Galois/Proof`: `Strip` builds with no later library present. `Strip/Lib` has no folder on Galois representations, Shimura
varieties, étale cohomology or p-adic Hodge theory. It does contain class field theory and low-degree Galois
cohomology of number fields (`Strip/Lib/ClassField`), and all of it is used: every one of its 31 modules,
including the four `Cohomology` files, has declarations in the declaration closure of the 4/5, 5/6 and 6/7 theorems (checked on a dump taken before the 3/4 strip, when all three were proved directly). So
"Galois-free" means free of ℓ-adic Galois representations,
Selmer groups, Ribet's method and the geometry behind them. It does not mean free of class field theory.

**Machine checks.** See `OVERVIEW.md`, Machine-checked results.

## Inputs

Mathlib, Tau Ceti (heights `HeightLe`, `PrimePadicIso`, analytic and algebraic lemmas), the bottom layer
`Comparison` (twisted lattices, heights over pairs, Gram determinants, the speed settings) and `Strip` itself.
`Statements` is not imported.

### What the strips assume

The strips use three classical analytic facts. All three are proved in Lean (in Mathlib or Tau Ceti); none is an
axiom.

1. **The prime number theorem in progressions, with log-power savings, at the second cut-off `x₁`.**
   `New.eventually_abs_primeRemainder_exp_le_inv_pow` (`Strip/New/Reduction/Zeros/PrimeNumberTheorem.lean`) gives
   `|R_q(y)| ≤ (log y)^{−B}` for every `B`. It rests on Tau Ceti's zero-free region
   (`TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion`). It enters in
   `New.eventually_abs_primeRemainder_exp_le` (`Strip/New/Reduction/OneSidedBound.lean`).
2. **A zero-free disc `|s − 1| ≤ 1/X` near `1`, uniform in the modulus.** It is used to find the primes
   `p₀`, `p₁` and the level prime `N` in logarithmic windows when the data are built:
   `New.exists_prime_modEq_one_log_mem` (`Strip/Lib/Analytic/Primes.lean`) uses Tau Ceti's
   `DirichletCharacter.eventually_norm_logDeriv_entireLFunction_le_near_one`. This is Tau Ceti's lemma, adapted from
   one in this proof.
3. **`L(1, χ) ≠ 0`.** Mathlib proves this (`DirichletCharacter.LFunction_apply_one_ne_zero`) from non-vanishing
   on the whole line `Re s = 1`. The strips call the line theorem (`LFunction_ne_zero_of_one_le_re`,
   `entireLFunction_ne_zero_of_one_le_re`), but only at `s = 1`, at real `s ≥ 1`, or where `Re s > 1`.

**Why PNT cannot be bootstrapped away.** The quantity the method bounds is
`R_{q₀}(x) = rem/(a·#Φ_b) + R_{q₀}(x₁) − (#Φ_a/#Φ_b)·R₁(x₁)`. The last term has a fixed negative sign. So an upper
bound on `R_{q₀}(x)` needs a *lower* bound on `R₁(x₁)`, and the method gives only upper bounds. Running the
method again at `x₁` does not help either, because `x₁ ≫ x`. The same holds for the prime windows: they need
moduli `q₂² = x^{Θ(1)}`, so `log b ≥ x^δ` is forced. (This analysis was checked by an AI referee.)

**Consequence.** The strips are the lowest rung of the ladder. The method gives no separate "PNT by
Stepanov's method": it uses a PNT with log-power savings to produce its own zero-free strip.

**A PNT-free variant, not built.** Giving every place the weight `b` would remove the second cut-off and, with
it, fact 1, for ζ only. It would still use facts 2 and 3, and it would add more code (an estimated 1.5–3k lines)
than it removes (0.3–0.6k), so it is not built.

## The idea in one paragraph

The proof of GRH bounds a weighted prime sum `R(x)` from above by measuring one lattice volume in two ways. The
upper bound comes from Theorem A: short forms with small index. The lower bound, Theorem C, needs a twist chosen
separately for each prime ℓ, and only the Galois input supplies such twists. At the trivial twist the lower bound
is just the product formula for one nonzero Gram determinant. That costs nothing, but then the main term
`h_main = m·k·h_dir` no longer cancels between the two sides and has to fit in the error budget, which forces
`m·k ≲ x`. Theorem B needs the rank `k` to be a power `m^e` of the chain length, so `m ≈ x^{1/(1+e)}` and the
zero-free region is `Re s > e/(e+1)`. The strips have `e = 6, 5, 4, 3`. Going from 6/7 to 5/6 removed Theorem B's
main-term sieve (route B1: one translate suffices, by a near-isometry). Going to 4/5 was bookkeeping in two error
rows. Going to 3/4 (`e = 3`) needed a sharper count in the near-isometry: the cover layer `Strip/New/Strip/Cover`
replaces the `10¹⁸ m⁴ ≤ k` bound by an open-cell ledger (a cell-by-cell bookkeeping of the near-isometry's
error) that costs `≈ m³`. The 3/4 work adds 245 modules (about 41.8k code lines), 183 of them (22,891) in
`Cover/`. Every remaining cost of the 3/4 ledger has size about `b^{n³}` (here `n ≈ m`), so `e = 3` is the limit of
this ledger as written, not a proved limit of the method. Our refereed analysis found two of those costs to be
bookkeeping (the exponent in the count of lattices of given corank is padding, and one gate is vacuous); whether the
rest are intrinsic comes down to how the near terms are distributed, which is open (see `OVERVIEW.md`). The 6/7 and 5/6 theorems are now corollaries of 3/4; their profiles remain
in the table. *(This is our account. The numerics are Lean-checked through `New.Data.mainAmount_le_budget` and the
profiles; the narrative is not.)*

## Key ideas in reading order

1. **The endgame.** `Strip/New/Strip/FourFifths.lean`, then `Strip/New/Strip/Linear.lean`.
   `New.Strip.star_inequality` (`m · rem ≤ f a L⁵` for strip profiles, where `L = log b`) is the main inequality.
   `Strip/New/Reduction/OneSidedBound.lean` turns it into `R(x) ≤ C x^{−1/μ + ε}`
   (`New.eventually_primeRemainder_le_mul_rpow`) and then into the zero-free half-plane; the proof of RH reuses
   this file with `μ = 2`.
2. **From a one-sided bound to no zeros (classical).** `Strip/New/Reduction/Zeros/Criterion.lean`
   (`New.LFunction_ne_zero_of_primeRemainder_le`), with `PrimeError.lean` and `PrimeNumberTheorem.lean`. Only an
   *upper* bound on `R_q(x)` is needed (Landau, 1905). The Laplace-transform steps are now Tau Ceti's
   (`TauCeti.exists_ae_le_exp_of_eventually_le_rpow`, `TauCeti.hasLaplace_toMeromorphicNFOn_of_ae_le_exp`).
3. **The data and their scales.** `Strip/New/ExponentProfile.lean` (`New.ExponentProfile`: `rh`, `strip`,
   `strip56`, `strip45`), `Strip/New/Reduction/Data/AdmissibleData.lean` (`New.Data`, the table of letters) and
   `Strip/New/Reduction/Data/Existence.lean` (`New.eventually_exists_data_of_profile`). Size comparisons are
   automated by the class `New.Data.HasLogBound` (`Reduction/Data/Magnitudes.lean`).
4. **The quantity being bounded.** `Strip/New/Reduction/PrimeSums.lean`: `New.Data.mainAmount` (`h_main`),
   `New.Data.totalRemainder` (`rem`), and `New.Data.totalRemainder_eq`, which writes `rem` in terms of the
   remainders `R_q`.
5. **Heights and twisted lattices.** `Comparison/New/Reduction/Lattices/TwistedLattice.lean` (in the bottom layer
   `Comparison`: index and covolume of a family of forms), `Heights.lean` there, and
   `Strip/New/Reduction/IntegralTargetForms.lean`
   (`New.Data.targetLattice`, `New.Data.injective_lift_targetLattice`).
6. **Theorem A: short forms with small index.** `Strip/New/Reduction/ShortAndEnough.lean`
   (`New.Data.span_short_integralRamified_eq_top`, `New.Data.indexLe_of_mem_image_normalizedPoincare`). Behind it:
   - the seesaw identity (`New.Data.seesaw_identity`, `UpperBound/Seesaw/SeesawIdentity.lean`) makes the chain of
     lifts computable;
   - forced divisibility of CM theta jets at inert primes (`Derivatives/`) and elementary divisors of a Hecke
     operator at exceptional primes (`UpperBound/ElementaryDivisors/`,
     `New.Data.exists_colengthDvd_gaugeLe_compositeLift`) give the divisibility;
   - `UpperBound/Size/` gives the archimedean size.

   The source-lattice bound is elementary. Source forms live on a *definite* unitary group, so a source form is a
   function on a finite set. Each class gets a short basis from Minkowski's theorem and weak transference
   (`New.Space.exists_short_basis_stdSpace`, `Strip/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`), and
   `New.span_isShort_eq_top` (`UpperBound/Size/ShortColumns.lean`) turns this into integral source forms of
   log-size `O(f a L)`, inside the error unit. No arithmetic Hilbert–Samuel estimate is used (see "Loose ends").
7. **B1: one translate has nearly full rank.** `Strip/New/Spanning/SecondMoment/SpanningTheorem.lean`
   (`New.Data.isNearIsometry_e₀_comp_scaledPoincare`), then `Linear.lean`
   (`New.Data.le_finrank_range_normalizedPoincare_one`: rank `≥ (1 − 10 b⁻⁴) dim S`). The near-isometry is
   proved in `Spanning/`: unfolding of Poincaré series, Bessel functions at the real places, frames and shells,
   and the remaining terms. The remaining terms are paid with the error unit `uexp₄ = 10¹³ n⁴`
   (`New.Filling.pow_le_tailScale`, `Spanning/Unfolding/Terms.lean`).
8. **S1: Theorem C at the trivial twist.** `Linear.lean`, `New.Data.covolume_add_index_nonneg_one`: for an
   independent family, `0 ≤ covolume + 2·index`. The Gram determinant is a nonzero algebraic number, and the
   product formula forbids it from being small at every place. Injectivity of the lift
   (`Determinant/Chain/ChainNorms.lean`, using the exchange identity of `Determinant/Exchange/`) makes it nonzero.
9. **Why only a strip.** `Linear.lean`, `New.Data.mainAmount_le_budget`: for strip profiles `h_main ≤ 3 f a L⁴ − b`.
   For the RH profile `m k ≈ e⁵⁰ x^{7/2}`, and this fails.

## Lib vs New

`Lib/` is classical theory that Mathlib lacks, often proved in a weaker or more uniform form than the textbook.
`New/` is the argument. The sorting is upstream's working classification (`docs/upstream/GUIDE.md` §4). References are those
the file heads cite (collected in `docs/upstream/INDEX.md`).

| `Strip/Lib/` area | topic | reference | code lines |
|---|---|---|---:|
| `Weil` | Weil representation, Fock model, theta lifts for definite unitary pairs, seesaw pairs | Mumford, *Tata Lectures on Theta I*; Kudla (1984) | 19,065 |
| `DiscreteSeries` | discrete series of unitary groups, Harish-Chandra characters, Bessel functions, Bruhat cells | Harish-Chandra (1966); Knapp | 14,863 |
| `Adelic` | adeles, algebraic modular forms on definite unitary groups, Hecke operators, short bases | Gross (1999); Tate's thesis | 10,834 |
| `SiegelWeil` | Siegel–Weil in the convergent range, mass formula, Rallis inner product | Weil (1965) | 8,589 |
| `General` | algebra, analysis, combinatorics, tame descent (Hilbert 90), lattices, measure | Bourbaki; Serre, *Corps locaux* | 7,937 |
| `ClassField` | global and local class field theory, Hecke characters and L-functions, low-degree Galois cohomology | Milne, *Class Field Theory*; Cassels–Fröhlich | 8,059 |
| `CM` | complex multiplication, Chowla–Selberg, Kronecker limit formula, formal groups | Shimura (1971); Silverman | 4,787 |
| `GLn` | Schur and Weyl modules, branching, duals | Fulton–Harris; Jantzen | 3,835 |
| `LocalGL` | Green's characters of `GL_n(F_q)`, Iwahori level, Shintani | Green (1955) | 2,581 |
| `Analytic` | Dirichlet theta, entire L-functions, Pólya–Vinogradov, primes in windows, quadratic twists | Montgomery–Vaughan; Davenport | 2,205 |
| `Base.lean` | global simp settings (no axioms; `Speed.lean` moved to `Comparison`) | — | 9 |
| **total `Lib/`** | 278 files | | **82,764** |

| `Strip/New/` area | what it does | code lines |
|---|---|---:|
| `Spanning` | the near-isometry and second moment (unfolding 8.5k, remaining terms 10.5k, frames 6.0k, Bessel 5.2k, main term 0.6k, second moment 0.2k) | 30,973 |
| `UpperBound` | Theorem A: objects, seesaw, divisibility, elementary divisors, size | 19,880 |
| `Determinant` | exchange identity (5.2k), chain norms and injectivity (1.3k) | 6,666 |
| `Derivatives` | forced divisibility of CM theta jets | 5,194 |
| `Reduction` | data, prime sums, zeros criterion, the one-sided bound, statements of Theorems A and B (lattices moved to `Comparison`) | 3,070 |
| `Appendix` | discrete series with a large gap (Laplace's method) | 2,645 |
| `Strip` | the endgame (`Linear.lean`), the strip theorems, and the supporting modules of the 3/4 strip outside `Cover/` | 17,141 |
| `Strip/Cover` | the cover layer of the 3/4 strip | 22,891 |
| `OneLift`, `ExponentProfile.lean`, `Exponents.lean` | parts of split files; the profile | 220 |
| **total `New/`** | 441 files | **108,680** |

**Whose is what.** Theorem A, the near-isometry, the exchange identity and the analytic reduction are the upstream
proof (Alpöge with Claude; Sernau's readable edition, as maintained by the community). Ours, all Lean-checked: the
exponent profile (one codebase for RH and the strips), S1, B1, the error-unit split, the two-scale `OrbitSize` and
the honest `Count` bounds that give 4/5, the cover layer that gives 3/4, and the reorganisation into this library. Credits: `COMMUNITY.md`.

## Size

718 modules, 296,536 physical lines, **191,388 code lines** (`Lib` 82,708, `New`
108,680; blank, comment and docstring lines excluded). The cover layer `New/Strip/Cover` is 22,891 code lines in
183 modules. Import closures of the 4/5 and 3/4 strips: `OVERVIEW.md`, Sizes.

## Related work

Preprint and forum claims below are **not verified by us**.

- **Prior work.** OpenAI, *The Quasi-Riemann Hypothesis* (September 2026; Lean-formalised): `Re s > 7/8` for ζ,
  Dirichlet L-functions and finite-order Hecke L-functions over ℚ(√−3), by a different method. It came first.
  Our 3/4 is stronger in exponent for ζ and Dirichlet L, and narrower in scope.
- **Improvements of 7/8.** Liu (arXiv 2610.12234, 2610.26835) and Xu–Sang (arXiv 2610.15291) push OpenAI's method
  to about 0.8749 (Liu: every finite-order Hecke L-function over every number field). Our strips remain stronger for
  ζ and Dirichlet L.
- **Alpöge's earlier route.** A reply attributed to Alpöge (quoted by Helfgott on the G.R.H. Polymath Zulip,
  2 Dec 2026) describes an earlier quasi-RH route reaching about 9/10. Sawin's reconstruction on the same thread
  reads it as the Brubaker–Bump–Friedberg–Hoffstein formula for Whittaker coefficients of theta functions on
  metaplectic covers of `GL_r`, times a Poincaré series, with a sixfold cover of `GL₅` giving 9/10. Participants
  there say it is not used in the final proof.
- **Grant, "Arithmetic and geometric scales in the Alpöge–Claude argument"** (grantaj/math, `papers/two-scale`).
  It keeps the arithmetic cut-off `x` and sizes the chain at `y = x^q`, `½ ≤ q ≤ 1`, giving `Re s > 1 − q/2` on
  Sernau's compact edition. It still uses the Galois input. It fits the same parametrisation as our
  `ExponentProfile` (chain length decoupled from the cut-off), on the Galois route; our Lean carries out only the
  `rh` profile on that route, and the strips on the trivial-twist route.
- **Expositions.** Ruida Di, *Human Readable Proof of GRH* (drdmath.github.io/grh/); Holtz (arXiv 2612.03144), an
  exposition that states its own gap; Nashida's guidebook (Zenodo, doi 10.5281/zenodo.24751896), whose 19-stage
  map is keyed to lsernau/grh-lean 72fead10. In that map stages 1–3 and 6–10 (the analytic reduction and Theorem A)
  are in this library.
- **Forum discussion.** Kyle Pratt, "Weaker result with simpler proof?", and Paul Nelson's remark there; and
  Flamandzki's analysis of where the exponent ½ is set (`m² ≲ x`), the frame our `m·k ≲ x` account sits in.

## Notes

- **Class field theory in the closure.** Checked on a declaration dump of this tree before the 3/4 strip was added (value and type
  edges): the closure of the six 4/5, 5/6 and 6/7 theorems (26,000 project constants) meets all 31 `Strip/Lib/ClassField` modules, 1,402
  of their 1,662 declarations. All four `Cohomology` files are in it (`ContinuousCocycles` 178 of 202 declarations,
  `KummerCyclicClasses` 46/53, `ShapiroCorestriction` 32/33, `TateIndexFormula` 27/41). They enter through the CM
  splitting characters: `New.Strip.star_inequality` → `New.Parameters.instWeilDataE` → `New.nonempty_splittingChar`
  → `New.Cohomology.prod_Φ_pos_of_principalIdele_mul_norm_eq_one` → global and local Artin maps and the local
  invariant map. Removing them would mean a different route to the splitting characters, not a prune.
- **Hilbert–Samuel.** Neither the strips nor RH depend on Huang's Hypothesis 4.4.7 or any arithmetic
  Hilbert–Samuel statement: the slope route is the elementary one of step 6 (name, docstring and import scan plus
  declaration paths). This says nothing about Alpöge's original archive.
- **Profile generality.** Strip keeps the `rh` profile alive in shared proofs (about 84 lines). This is intended: the RH proof reuses the same theorems.
- **Kernel pass.** The full per-module `leanchecker` pass is described in `OVERVIEW.md`, Machine-checked results; the
  one module it did not replay is in `Twist` (see the `Twist` README).

## Open items

- **Further Tau Ceti swaps.** The upstream catch-up to c8c3fcf76 (Tau Ceti 1fb0789b) is merged. Planned swaps for
  the local units index and Tate's index formula (`Strip/Lib/ClassField/LocalDuality/KummerFiniteness.lean`,
  `Strip/Lib/ClassField/Cohomology/TateIndexFormula.lean`) need adapters and are not done. Tau Ceti's absolute
  Galois group and group cohomology adapters would open a larger swap of global class field theory, most of which
  is in this library.
- **Unreached declarations.** Before the deletion below, the 3/4 theorems
  (`New.Strip34.Cover.riemannZeta_ne_zero_three_quarters_strip34`, `dirichletL_ne_zero_three_quarters_strip34`)
  reached about 97.3% of the declaration lines of `Strip` and `Comparison`; about 5.8k declaration lines were not
  reached. All but about 1.7k of those are reached by the other roots of `scripts/PrintRootAxioms.lean` (mostly the
  4/5 theorems, which are proved directly, and the layers above `Strip`). The 1.7k reached by no root were almost all
  in six modules, now deleted: `New/Strip/BallVolume.lean` (except `opNorm_le_sqrt_sum`, which the cover uses and
  which moved to `New/Strip/OpNormFrobenius.lean`), four in `Cover/` (`TubeEnvelope`, `TubeMQ`, `TubeMQSlice`,
  `CoverDF`) and `Lib/General/Algebra/ResidueSums`, together with one lemma of `Haar/GramCoordinates` that the
  deletion left unused. That removed 1,166 code lines; all gates passed afterwards. There is no large unused part
  left: further savings would need replaced machinery, not pruning. *(Graph: a closure walk over a declaration dump
  of the tree before the deletion, with the kernel's used-constant sets; not refereed. The dump was not rerun
  after it.)*
