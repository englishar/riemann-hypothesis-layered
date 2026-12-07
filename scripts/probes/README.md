# Probes

Scripts that back claims in `ABC.md` about the proof. None is part of the proof, and none is a proof:
a closure probe reports which constants a theorem's proof term reaches; a mutation reports which
proofs break when a definition is changed; the computations are exact but are not checked in Lean.
Each output file was produced on this tree by the command in its script's header.

| Script | Output | Backs, in `ABC.md` |
|---|---|---|
| `ConstantClosure.lean` | `ConstantClosure.out` | Theorem A: the size estimate reaches neither Siegel–Weil nor the Rallis inner product formula; the Rallis formula and the non-vanishing of lifts enter only through Theorem C |
| `cm_two_lifts/jets.gp`, `cm_two_lifts/two_lifts.py` | `cm_two_lifts/jets.txt`, `cm_two_lifts/two_lifts.out` | Where the multiplicity lives: on CM theta jets at inert primes, one lift attains the predicted divisibility to within one, and composites attain the sum of the single-lift gains |

The Lean probes run from the repository root after `lake build`, with `lake env lean <script>`. The CM jet
computation needs PARI/GP (for `jets.gp`, which writes `jets.txt`) and Python 3.10 or later with the standard
library only (for `two_lifts.py`, which reads it); the commands are in the scripts' headers.
