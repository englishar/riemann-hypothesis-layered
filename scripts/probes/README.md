# Probes

Scripts that back claims in `ABC.md` about the proof. None is part of the proof, and none is a proof:
a closure probe reports which constants a theorem's proof term reaches; a mutation reports which
proofs break when a definition is changed; the computations are exact but are not checked in Lean.
Each output file was produced on this tree by the command in its script's header.

| Script | Output | Backs, in `ABC.md` |
|---|---|---|
| `ConstantClosure.lean` | `ConstantClosure.out` | Theorem A: the size estimate reaches neither Siegel–Weil nor the Rallis inner product formula; the Rallis formula and the non-vanishing of lifts enter only through Theorem C |
| `ArithmeticEntry.lean` | `ArithmeticEntry.out` | Where the arithmetic enters: the upper-bound half (main inequality, strip and RH forms; size estimate) reaches the divisibility identity `primeSum_eq_sum_localPrimeSum`, Euler products and the constants at `s = 1`, but not the zeros-side identity `LSeriesHasSum_lambdaKResidueClass`, `isPolar_primeRemainder` or the functional equations; the zeros side reaches them |
| `mutations/` | `mutations/chi.log`, `mutations/lam.log` | Where the arithmetic enters: replacing `χ_K` or `Λ` in the weight breaks only the proofs that unfold it (see `mutations/README.md`) |
| `numerics/dh_logderiv.py` | `numerics/dh_logderiv.out` | Where the arithmetic enters: the coefficients of `−f′/f` for the Davenport–Heilbronn function are not supported on prime powers, first at `n = 6` |
| `DefiniteGroups.lean` | `DefiniteGroups.out` | Why definite unitary groups: where the definiteness hypothesis enters each step (short bases, finite class sums, the seesaw, Theorems A and C), with and without the class-finiteness lemmas |
| `cm_two_lifts/jets.gp`, `cm_two_lifts/two_lifts.py` | `cm_two_lifts/jets.txt`, `cm_two_lifts/two_lifts.out` | Where the multiplicity lives: on CM theta jets at inert primes, one lift attains the predicted divisibility to within one, and composites attain the sum of the single-lift gains |

The Lean probes run from the repository root after `lake build`, with `lake env lean <script>`. The CM jet
computation needs PARI/GP (for `jets.gp`, which writes `jets.txt`) and Python 3.10 or later with the standard
library only (for `two_lifts.py`, which reads it); the commands are in the scripts' headers.
`numerics/dh_logderiv.py` needs Python 3 with NumPy.
