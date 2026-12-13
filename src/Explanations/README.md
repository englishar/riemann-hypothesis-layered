# `Explanations`: theorems that explain the proof

This library holds theorems explaining the proof, not part of it: nothing in the proof imports it. Build it with `lake build Explanations`. Their axioms are printed by `scripts/PrintRootAxioms.lean`.

- `NoGlobalTwist.lean`: no single global twist works for the main pairs (`ABC.md`, Why the twist varies with ι).
- `LiftCost.lean`: the chain-cost ledger, the per-lift charges that grow with `m` (`ABC.md`, Where the exponent ½ is set).
- `SharpnessMultiplier.lean`: the sharpness multiplier has a bound with no `m`, `2 f b (log b)²` per lift (`ABC.md`, same section).
- `CMScale.lean`: the strip reads the Chowla–Selberg formula one-sidedly, as a `p`-adic unit and an upper bound on every conjugate scale (`ABC.md`, Principle U).
- `PeriodLiftGram.lean`: for one lift, the comparison Gram `det ⟨Θ_ϑ w, U_ϑ Θ_ϑ w⟩` (the period-lift Gram up to `|c′_ϑ|^(2d)`) is integral with no `ClearsProjection`, so the Gram clause G1 is not needed for a single lift (P1); not a chain statement.
