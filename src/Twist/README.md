# `Twist`: twists, the main term and local bounds (the middle layer)

*Library `Twist` (`src/Twist/`). Declaration names keep the upstream namespaces (`New.*`); the folder gives the
layer.*

## What this library proves

GRH, **given one hypothesis about twists**, with no Galois-theoretic content:

| theorem | statement | file |
|---|---|---|
| `New.grh_of_liftHeightsExist` | `LiftHeightsExist → DirichletLNonvanishingRightOfHalf` | `Twist/New/Reduction/OneSidedBound.lean` |
| `New.star_inequality` | `LiftHeightsExist →` for data whose profile is not `strip56` or `strip45`, `m · rem ≤ f a L⁵` | `Twist/New/Reduction/MainInequality.lean` |
| `New.Data.integral_forms_long` (Theorem C) | `LiftHeightsExist →` an independent family of `n ≥ (1 − 4/b²) d_T` target forms with index `≤ δ` and covolume `≤ c` has `c + 2δ ≥ d_T (h_main − 3 f a L⁴)` | `Twist/New/Determinant/Twist/LongForms.lean` |
| `New.Data.enough_forms` (Theorem B) | few translates of the Poincaré map span at least `(1 − 4/b²) d_T` dimensions, with `#T · dim S ≤ 5 d_T log(1 + 2b²)` | `Twist/New/Reduction/ShortAndEnough.lean` |

Here `L = log b`, `rem` is the total remainder, `h_main` the main amount and `d_T` the target dimension (notation
table in `ABC.md`). The hypothesis is (`LongForms.lean`):

```lean
def Data.LiftHeights (D : Data P) : Prop :=
  ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j ∈ Finset.Icc 1 D.m,
    HeightLe (fun ι ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
      (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
def LiftHeightsExist : Prop := ∀ (P : Parameters) (D : Data P) [D.profile.IsFullScale], D.LiftHeights
```

In words: for each prime ℓ and each `ι : ℂ ≃ ℚ̄_ℓ` there is an `m`-fold twist `ϑ = θ_ι` such that, for each single
lift `j`, the ratio `Z_j(1)/Z_j(ϑ^j)` of the untwisted to the twisted Gram determinant has small height. The
statement uses only earlier-layer vocabulary (twists, Gram determinants, heights) and mentions no Galois
representation. `Galois/Interface` proves it from the Galois input.

`Twist` builds with no `Galois` library present, so by construction `New.grh_of_liftHeightsExist` uses no theorem about Galois representations.

## Inputs

- `Statements`: `DirichletLNonvanishingRightOfHalf` (one import).
- `Strip`: everything that Theorem A, the near-isometry, the exchange identity, the data and the analytic reduction
  need (732 import lines point into `Strip`).
- `Comparison`: the twisted comparison (`New.TwistedLattice.covolume_add_index_nonneg`), heights over pairs, Gram
  determinants and the speed settings.
- Tau Ceti.

## Key ideas in reading order

1. **The interface.** `Twist/New/Determinant/Twist/LongForms.lean`: `New.Data.LiftHeights`,
   `New.LiftHeightsExist`. Its module docstring lists the four inputs of Theorem C.
2. **A twist for each prime.** `Comparison/New/Reduction/Lattices/TwistForEachPrime.lean` (in the bottom layer
   `Comparison`), `New.TwistedLattice.covolume_add_index_nonneg`: the product formula for a Gram determinant
   whose sizes are read untwisted and whose valuations at ℓ are read at a twist chosen for ℓ. No single twist has
   to work at every prime.
3. **The long chain as a product of single lifts.** `Twist/New/Determinant/Chain/NormOfChain.lean`,
   `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`: `Z(ϑ)` is a constant times a product of
   single-lift determinants `Z_j(ϑ^j)`. This is why heights of the one-step ratios `Z_j(1)/Z_j(ϑ^j)` suffice
   (`New.Data.heightLe_chainDeterminant_one_div`, `LongForms.lean`).
4. **Equal multiplicities.** `Twist/New/Spanning/Multiplicities/EqualMultiplicities.lean`
   (`New.Data.targetDim_eq_finrank_goodForms_spaceW`), from a cuspidal trace comparison,
   `Twist/Lib/Adelic/TraceFormula/CuspidalComparison.lean` (`New.trace_eq_of_isCuspidalAt`). The good forms on
   `Y₀` and on each `W_j` have the same dimension, with no Galois input.
5. **Completing a family to a basis.** `Twist/New/Determinant/AuxiliaryForms/` (`SpanningForms.lean`,
   `DiagonalTurns.lean`: `New.Data.exists_transfersPeriods_first_last`, paths through two grids of lifts). Theorem C
   pays only for the missing dimensions (`New.Data.integral_forms_long_with_completion_cost`).
6. **Theorem B in full.** `Twist/New/Reduction/ShortAndEnough.lean` (`New.Data.enough_forms`),
   `Spanning/SecondMoment/SpanningTheorem.lean` (`New.Data.isSpread_goodPoincare`) and
   `Spanning/SecondMoment/FewTranslates.lean` (`New.isSpread_of_second_moment`): few translates fill all but
   `4/b²` of the target. It needs the main-term scale `New.Filling.HasMainScale` (`k ≳ m⁶`), so it is stated under
   `[Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)]` and `[D.profile.IsFullScale]`.
7. **The main term.** `Twist/New/Spanning/MainTerm/` (`GlobalSieve.lean`: one-sided Poisson summation and the
   sieve over all places; `EnergyEstimate.lean`; `KloostermanSum.lean`). It is fed by the real-place local bounds:
   the class `New.BesselSystem.LocalBounds` (`Spanning/Bessel/Basic.lean`), its instance
   `New.Data.localBounds_filling_besselSystem` (`Spanning/Bessel/FillingData.lean`), and the linear depth
   relations `New.Floors.realPlaceLinearDepth` (`Spanning/Frames/BlockStep.lean`) and
   `New.Floors.finitePlaceLinearDepth` (`Spanning/Frames/FiniteLinearDepth.lean`), which pay for the error unit
   `uexp₆ = 10¹³ n⁶`.
8. **The main inequality and the one-sided bound.** `Twist/New/Reduction/MainInequality.lean` (its head lists the
   inputs, what cancels, and the error table), then `Twist/New/Reduction/OneSidedBound.lean`. The main amount
   cancels between Theorems A/B and C. The main inequality at every datum of the profile `rh`
   (`New.ExponentProfile.hasMainInequality_rh`) goes into the same one-sided bound and criterion as the strips
   (`Strip/New/Reduction/OneSidedBound.lean`, with `μ = 2`), giving `R(x) ≤ C x^{−1/2 + ε}` and
   `New.grh_of_liftHeightsExist`.

## Lib vs New

| `Twist/Lib/` area | topic | reference | code lines |
|---|---|---|---:|
| `Adelic` (of which `TraceFormula` 4,839) | a simple trace formula and its cuspidal comparison; adeles, automorphic forms | Deligne–Kazhdan simple trace formula (as cited in `docs/upstream/INDEX.md`) | 5,781 |
| `DiscreteSeries` | Bessel functions, Bruhat cells, Haar measure, theta (parts of split files) | Knapp; Harish-Chandra | 1,440 |
| `General` | lemmas used only by this layer | — | 700 |
| `Weil` | Weil representation pieces (dual pairs, mixed model, seesaw) | Kudla (1984) | 729 |
| `GLn` | Schur modules, duals | Fulton–Harris | 506 |
| `SiegelWeil` | one-vector densities | Weil (1965) | 309 |
| `Shimura`, `ClassField`, `LocalGL` | parts of split files; Galois-free despite the folder name | — | 160 |
| **total `Lib/`** | 74 files | | **9,625** |

| `Twist/New/` area | what it does | code lines |
|---|---|---:|
| `Spanning` | Theorem B in full: frames and real-place local bounds 7.2k, main term 3.3k, unfolding 0.7k, multiplicities 0.4k | 11,889 |
| `Determinant` | auxiliary forms 5.2k, chain product 0.6k, adjoint theta lift 0.4k, Theorem C 0.2k | 6,473 |
| `UpperBound` | descent pairs (`AuxiliaryPair.lean`) and parts of split files | 1,092 |
| `Reduction` | main inequality, the RH case of the one-sided bound, statement of Theorem B | 228 |
| `Appendix`, `OneLift`, `ExponentProfile`, `Exponents` | parts of split files | 341 |
| **total `New/`** | 86 files | **20,023** |

**Whose is what.** The trace formula and the Poisson and sieve inputs are classical. The arguments (Theorems B
and C, the chain product, auxiliary forms, the main inequality) are the upstream proof (Alpöge with Claude;
Sernau's readable edition). Ours:
- the statement `LiftHeights`/`LiftHeightsExist` and its threading through Theorem C, the main inequality and the
  one-sided bound;
- the class `BesselSystem.LocalBounds`, which moved the local bounds out of `Strip`;
- the cut itself.

The cut follows Daniel Rui's "TwistyC" framing on the G.R.H. Polymath Zulip (1–2 Dec 2026): Theorem C as a Galois
part plus an evaluation part, with `Z(1)/Z(ϑ)` a product of one-step ratios. Rui is credited for the framing and
for the reason to cut there. The Lean statement at the boundary, `New.LiftHeightsExist`, is ours, and the product
formula is upstream's. See `COMMUNITY.md`.

## Size

160 modules, 45,171 physical lines, **29,648 code lines** (`Lib` 9,625, `New`
20,023).

## Notes

- **Parts of split files.** 96 modules are parts of upstream modules that were split between layers; each keeps
  the upstream name, and its header points to the part with the overview.
- **Profiles.** `enough_forms` and `star_inequality` take `[Fact (D.profile ≠ .strip56 ∧ D.profile ≠ .strip45)]`,
  because Theorem B's main term needs `k ≳ m⁶`. The `n⁴` spanning path also takes the class
  `[D.profile.IsFullScale]` (every profile but `strip34`, where `4 log m ≤ log r` and `10¹⁸ m⁴ ≤ k` fail);
  `LiftHeightsExist` quantifies over it. The RH proof uses the profile `rh` (`k ≈ e⁵⁰ m⁶`).
- **Kernel.** The full per-module `leanchecker` pass (`OVERVIEW.md`, Machine-checked results) replayed 1,109 of the 1,110 modules then in the
  edition (run before `Comparison` was split off and before the 3/4 strip was added). The exception is
  `Twist/New/Spanning/MainTerm/FiniteSieveSystem.lean`: replaying one declaration
  (`New.Filling.IsFillingData.norm_floorForm_div_massRatio_le`) hits the kernel's recursion guard, with or without a
  larger process stack. Lean's kernel accepted it when the library was built (with a larger thread stack), so this
  is a limit of the independent replay, not a rejection; it is not yet independently replayed.

## Open items

- **`import all`.** Six `import all` lines reach private declarations of earlier libraries. They break easily
  when imports are rewritten; making the declarations public, or moving them, would remove them.
