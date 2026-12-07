# Mutation probes: which proofs unfold the weight

Probes, not part of the proof. They back `ABC.md` (Where the arithmetic enters): the information about
zeros enters through two identities about the weight `λ(n) = Λ(n)(1 − χ_K(n))` on `n ≡ 1 (q)`
(`New.lambdaKResidueClass`), and the rest of `Strip` uses the weight only through their statements.

Each mutation changes the definition of the weight, and only that, in
`src/Strip/New/Reduction/Zeros/PrimeError.lean`:

- `chi.patch`: `χ_K` is replaced by an opaque `fakeChi` with values in `{−1, 0, 1}` (an axiom). The
  divisibility weights `localPrimeSum`, the CM splitting and `chowlaSelbergConst` keep the real `χ_K`.
- `lam.patch`: `Λ` is replaced by an opaque `fakeLam ≥ 0` (an axiom).

`mutation_loop.py` then builds `Strip` in a loop, replacing each failing proof by `sorry` and logging it,
until the library builds. The logs `chi.log` and `lam.log` list the proofs that broke, by round; every
other proof in `Strip` rebuilt unchanged.

A mutation shows where a property is *used*: which proofs unfold the definition. It does not show that a
fake weight could satisfy the statements of the broken lemmas, and users of the sorried statements are
not re-checked.

## Running

On a scratch copy of the repository, never on a working tree (the loop edits sources in place), after
`lake build Strip`:

```bash
git apply scripts/probes/mutations/chi.patch
python3 scripts/probes/mutations/mutation_loop.py . chi.log
```

and likewise with `lam.patch` on a fresh copy. Each run rebuilds the part of `Strip` downstream of
`PrimeError.lean` a few times.
