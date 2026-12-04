# `RH`: assembling RH and GRH (the top layer)

*Library `RH` (`src/RH/` and `src/Main.lean`), and the side library `ConditionalH` (`src/ConditionalH/`).
Declaration names keep the upstream namespaces.*

## What this library proves

The five theorems of `src/Main.lean`, which Comparator checks against `Challenge.lean`:

```lean
theorem riemannHypothesis : RiemannHypothesis := New.riemannHypothesis_of_galoisInput New.galoisInput
theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ LFunction_eq_zero_re N χ
```

and the steps that connect the earlier layers:

| declaration | statement | file |
|---|---|---|
| `New.grh_of_regularTwistsExist` | `RegularTwistsExist → DirichletLNonvanishingRightOfHalf` | `RH/New/Reduction/OneSidedBound.lean` |
| `New.grh_of_galoisInput` | `GaloisInput → DirichletLNonvanishingRightOfHalf` | `RH/New/Interface/Galois/Composite.lean` |
| `New.grh` | `DirichletLNonvanishingRightOfHalf`, as `grh_of_galoisInput galoisInput` | same |
| `New.zeros_on_line`, `New.zeta_zeros_on_line` | half-plane non-vanishing ⇒ zeros on the line (functional equation) | `RH/New/Main.lean` |
| `New.riemannHypothesis_of_galoisInput` | `GaloisInput → RiemannHypothesis` | same |

**Machine checks.** `riemannHypothesis`, `New.grh`, `New.riemannHypothesis_of_galoisInput` and the
other root theorems print `[propext, Classical.choice, Quot.sound]`. `leanchecker` passes on the root modules
`Main`, `RH.New.Main` and `RH.New.Interface.Galois.Composite`.

## Inputs

- `Statements`: the four propositions.
- `Twist`: `New.grh_of_liftHeightsExist`.
- `Galois/Glue`: `New.GaloisInput`, `New.exists_isRegularFamily_of_galoisInput`, `New.RegularTwistsExist`,
  `New.RegularTwistsExist.liftHeightsExist`.
- `Galois/Discharge`: `New.galoisInput`.
- Tau Ceti: critical-line bookkeeping (zero reflection).

## Key ideas in reading order

1. `src/Main.lean`: five one-line proofs.
2. `RH/New/Interface/Galois/Composite.lean`: `GaloisInput ⇒ RegularTwistsExist ⇒ GRH`, and `New.grh`.
3. `RH/New/Reduction/OneSidedBound.lean`: `RegularTwistsExist ⇒ LiftHeightsExist ⇒ GRH`.
4. `RH/New/Main.lean`: from the half-plane to the line. In `0 < Re s < 1` the functional equation sends a zero of
   `L(s, χ)` to a zero of `L(1 − s, χ̄)`, and conjugation brings it back to `χ`; the character mod 1 gives ζ.

## The side library `ConditionalH`

`src/ConditionalH/` (library `ConditionalH`, not a default target: `lake build ConditionalH`) proves RH from an
explicit hypothesis (H) and shows that (H) holds:

| declaration | statement | file |
|---|---|---|
| `New.HypothesisH` | (H): for every `ι`, one `m`-fold twist satisfying local clauses on ramified ratios, main-pair norms and Gram determinants, with budgets independent of `ι` | `Hypothesis.lean` |
| `New.grh_of_H`, `New.riemannHypothesis_of_H` | `HypothesisH → GRH`, `HypothesisH → RiemannHypothesis` | `Hypothesis.lean`, `Main.lean` |
| `New.hypothesisH`, `New.riemannHypothesis_via_H` | (H) holds, from `galoisInput`, so it is consistent | `Sanity.lean` |

Its own docstrings are frank about its status. After `choose`, (H) is a repackaging of the gateway
`LiftHeightsExist`, not a reduction of it. Its number-theoretic content would be a sharper form (H♮), which is not
stated in Lean. The path is ours, AI-refereed, not reviewed by a person.

It is a side library so that the main line reads `Statements → … → RH` with no detour. By imports it sits on top
of `RH`: `ConditionalH.Gateway` imports `Galois/Glue` modules for vocabulary, and `ConditionalH.Main` imports
`RH.New.Main` only for `New.zeta_zeros_on_line`, whose imports reach `Galois/Discharge`. A dependency-graph
check (not a Lean theorem) found that the *declaration* closure of `New.riemannHypothesis_of_H` contains no theorem
of the Galois library. `New.riemannHypothesis_of_H` is one of the 14 roots whose axioms are checked,
and `ConditionalH.Main` one of the root modules checked by `leanchecker`.

## Lib vs New

There is no `Lib/` here. The critical-line step is classical (functional equation; Davenport). `Composite.lean` and
the `riemannHypothesis_of_galoisInput` route are ours: the upstream proof had the same `riemannHypothesis` statement,
proved by calling the library directly. AI-refereed (sound).

## Size

`RH`: 4 modules, **60 code lines**: `RH/New/Main` 21,
`RH/New/Reduction/OneSidedBound` 16, `Composite`
14, `Main.lean` 9.

`ConditionalH`: 4 modules, **384 code lines**: `Gateway`
195, `Sanity` 132, `Hypothesis` 51,
`Main` 6.

## Loose ends

- `RH/New/Reduction/OneSidedBound.lean` is the `RH` part of upstream's `New.Reduction.OneSidedBound`, split between
  layers; its header points to the overview in `Twist`.
- Namespaces stay `New.*`, as upstream's, so names line up with the community tree.
