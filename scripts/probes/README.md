# Probes

Scripts that back claims in `ABC.md` about the proof. None is part of the proof, and none is a proof:
a closure probe reports which constants a theorem's proof term reaches; a mutation reports which
proofs break when a definition is changed; the computations are exact but are not checked in Lean.
Each output file was produced on this tree by the command in its script's header.

| Script | Output | Backs, in `ABC.md` |
|---|---|---|
| `ConstantClosure.lean` | `ConstantClosure.out` | Theorem A: the size estimate reaches neither Siegel–Weil nor the Rallis inner product formula; the Rallis formula and the non-vanishing of lifts enter only through Theorem C |

The Lean probes run from the repository root after `lake build`, with `lake env lean <script>`.
