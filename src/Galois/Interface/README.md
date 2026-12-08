# `Galois/Interface`: from the Galois input to single-lift heights

*Library `GaloisInterface` (`src/Galois/Interface/`). Declaration names keep the upstream namespaces.*

**In short.** `Twist` proves GRH assuming that suitable twists exist. This library shows they do, assuming five
facts from the theory of Galois representations, which it states but does not prove. It is the interface between
the analytic part of the proof and the Galois part: the reasoning here uses no Galois representations; only the
five facts it relies on do. `Galois/Proof` proves them.

## What this library proves

The hypothesis of `Twist`, from five Galois-theoretic facts that are **stated** here but not proved here:

| declaration | statement | file |
|---|---|---|
| `New.GaloisInput` | a structure of five `Prop` fields: `attached`, `attached_mainPair`, `twisting`, `ribet`, `oddClasses` | `Galois/Interface/New/Interface/Galois/Statement.lean` |
| `New.exists_isRegularFamily_of_galoisInput` | `GaloisInput →` every `D : Data P` has a regular family of `m`-fold twists `θ : PrimePadicIso → D.MFoldTwist` | `Galois/Interface/New/Interface/Galois/FromInterface.lean` |
| `New.Data.heightLe_liftDeterminant_ratio` | for a regular family, `Z_j(1)/Z_j(θ_ι^j)` has small height | `Galois/Interface/New/OneLift/LiftVolumeHeight.lean` |
| `New.RegularTwistsExist.liftHeightsExist` | `RegularTwistsExist → LiftHeightsExist` | `Galois/Interface/New/Determinant/Twist/LongForms.lean` |

So the chain is `GaloisInput ⇒ RegularTwistsExist ⇒ LiftHeightsExist`, and `Twist` turns the last into GRH.

**The five fields.** The docstring of `Statement.lean` gives each one "in the exact form in which the proof uses"
the theory:
- `attached` (G1): Hecke eigensystems of good forms on `W_m` have ℓ-adic Galois representations that are main
  summands for the descent pairs (attached representations for definite unitary groups, local–global
  compatibility);
- `attached_mainPair` (G2): the same for the rank-one lifts of main pairs;
- `twisting`: the anticyclotomic twisting theorem, i.e. an `m`-fold twist whose powers have short Selmer groups and
  small L-value ratios at ramified pairs;
- `ribet`: Ribet's method, i.e. short twisted Selmer groups bound the denominators of projections to lifts;
- `oddClasses`: the odd class groups of abelian CM fields with Tate-twisted coefficients are bounded by one integer
  for all ℓ.

`GaloisInterface` builds with `GaloisProof` absent, so no
theorem of the Galois-representation library proper is used here. The library does contain the *vocabulary* that
the statement needs: definitions of Galois representations and Selmer modules (`Lib/GaloisRep`) and basic facts on
crystalline period rings (`Lib/PadicHodge`), 0.9k lines in all. That the declaration closure of
`New.riemannHypothesis_of_galoisInput` contains no theorem about Galois representations is a dependency-graph check
(AI-refereed), not a Lean theorem.

## Inputs

`Strip` (573 import lines), `Twist` (115) and Tau Ceti: the data, twists, heights, `LiftHeights`, the exchange
identity, theta kernels.

## Key ideas in reading order

1. **The Galois input.** `Galois/Interface/New/Interface/Galois/Statement.lean`. Read the docstring: each field names
   the textbook theorems inside it.
2. **What "regular" means.** `Galois/Interface/New/Determinant/Twist/FitTwists.lean`: `New.Data.IsRegularFamily` (small
   ratios plus a denominator bound for every `j`), `New.Data.HasDenominatorsLe`, and
   `New.Data.denominatorBudget` (`B = U/(mk)`, with `U` the error unit).
3. **One twist per (ℓ, ι), then sum over ℓ.** `Galois/Interface/New/Interface/Galois/FromInterface.lean`:
   `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` (one prime) and `New.exists_isRegularFamily_of_galoisInput`
   (choose for every ι; the per-prime bounds sum to the budgets, by `New.Selmer.isNegligible_twistError` and its
   companions).
4. **The cost of one lift.** `Galois/Interface/New/OneLift/LiftVolumeHeight.lean`,
   `New.Data.heightLe_liftDeterminant_ratio`. `Z_j(ϑ)` times the determinant of a comparison operator equals a
   constant times a power of a ratio of Hecke L-values. The denominator bound controls the first factor and the
   small ratios control the second.
5. **Comparison operators.** `Galois/Interface/New/OneLift/ComparisonOperator/` (three exchanges, glued lattices,
   products span; 5.9k lines): an integral operator whose determinant turns a change of L-value into a height.
6. **Hecke L-values as squared norms.** `Galois/Interface/New/OneLift/HeckeValues/` (`CharacterLiftNorm.lean`,
   `TwistedRatio.lean`, `TwistedValueHeights.lean`): rank-one theta lifts compute the ratios.
7. **False lifts and sharpness.** `OneLift/FalseLifts/` (periods of forms orthogonal to the lifts) and
   `Derivatives/Sharpness/` (the divisibility bound is attained).
8. **Back to `Twist`.** `Galois/Interface/New/Determinant/Twist/LongForms.lean`: `New.RegularTwistsExist` and
   `New.RegularTwistsExist.liftHeightsExist`.

## Lib vs New

| `Galois/Interface/Lib/` area | content | code lines |
|---|---|---:|
| `Weil`, `SiegelWeil`, `DiscreteSeries`, `GLn`, `LocalGL`, `Adelic`, `CM`, `General` | parts of split classical files (theta kernels, densities, Bessel data, Schur modules) | 5,556 |
| `ClassField` | parts of class field theory files: the existence theorem, Artin maps, Albert–Brauer–Hasse–Noether, Hecke characters, places | 1,250 |
| `PadicHodge`, `GaloisRep` | vocabulary for the statement of `GaloisInput`: period rings, crystalline basics, Selmer modules, attached representations (mostly definitions) | 893 |
| **total `Lib/`** | 79 files | **7,699** |

| `Galois/Interface/New/` area | what it does | code lines |
|---|---|---:|
| `OneLift` | comparison operators 5.9k, Hecke values 2.7k, false lifts 1.9k, `LiftVolumeHeight`/`TestedForms` 0.9k | 11,330 |
| `Derivatives` | sharpness of the divisibility bound; parts of split files | 2,252 |
| `Determinant` | `FitTwists`, explicit matching, vector kernel | 1,156 |
| `UpperBound`, `Congruences`, `Interface`, `Spanning`, `Reduction`, `Vocabulary` | parts of split files; the interface (363); `Vocabulary/ConjSelfDual` (68), conjugate self-dual representations, split out of `Congruences` so that the attached representations can be stated without a `Congruences` module | 1,881 |
| **total `New/`** | 63 files | **16,619** |

**Whose is what.** The mathematics of this layer (comparison operators, Hecke values, false lifts, the cost of one
lift, regular families) is the upstream proof (Alpöge with Claude; Sernau's readable edition). Ours:
- `New.GaloisInput`, and `New.exists_isRegularFamily_of_galoisInput` as a theorem *from* the five fields
  (upstream's `New.exists_isRegularFamily` called the library directly);
- `New.RegularTwistsExist`;
- the split of the Galois layer into an interface (this library) and the proof of the five facts (`Galois/Proof`).

The 24.3k lines of this layer are Galois-free in the sense above. They come after `Twist` only because they
are stated against `GaloisInput`.

## Size

142 modules, 39,481 physical lines, **24,318 code lines** (`Lib`
7,699, `New` 16,619; measured on this tree).

## Notes

- **The field `oddClasses` is needed here.** Its proof lies entirely inside `ribet`'s in `Galois/Proof`, so it
  adds no lines there. But `Galois/Interface` uses it: `New.Selmer.oddClassBound` is defined by choice from the predicate
  `OddClassSpec`, and the size bound in that predicate, supplied by `oddClasses`, is what makes the odd-class
  constant negligible (`New.Selmer.isNegligible_padicValNat_oddClassBound`, `FromInterface.lean`). Dropping the
  field would mean moving that bound into the statement of `ribet`.
- **Parts of split files.** 96 modules are parts of upstream modules that were split between layers; each keeps
  the upstream name, and its header points to the part with the overview.
- **Galois-named folders.** The `GaloisRep` and `PadicHodge` folders here hold vocabulary and basic lemmas, not
  the deep theorems.
- **The side library `ConditionalH`** (`src/ConditionalH/`) imports `Galois/Interface` modules for vocabulary (see the `RH`
  README).
- **Wording.** "Galois-free" should always say what it excludes (Galois representations, Selmer groups, Ribet's
  method), since class field theory and Galois cohomology of number fields are used in earlier layers.

## Open items

- **`import all`.** Three `import all` lines reach private declarations of earlier libraries, which break easily
  when imports are rewritten.
