# notes/

A small selection of our own notes on the proof and on this edition. They are not part of the Lean proof and
nothing in them is needed to check it. Labels used below:

- **Lean-checked**: the statement is a Lean theorem in this repository (standard axioms only).
- **AI-refereed**: checked by a separate adversarial AI agent, not by a person.
- **Exploratory**: our reading or analysis; neither machine-checked nor refereed.

None of these notes has been reviewed by a human mathematician.

| file | what it is | status |
|---|---|---|
| `explainer/index.html` | an illustrated exposition of the proof's central idea, divisibility against size: Chebyshev's argument, a worked Stepanov example, then Part I (the trivial twist, which gives the strips down to 3/4) and Part II (Theorem C, which reaches ½), with what is proved and what is open. Open it in a browser. Each Lean claim names its declaration; interpretations are marked *our reading*. The scripts behind the Stepanov figure are in `explainer/stepanov/` | the stated theorems are Lean-checked; the explanations are ours, checked by AI referees, not by a person |
| `ARCHITECTURE.md` | §§1–8 of our architecture note (29 Nov 2026, before the layered refactor): the proof as Stepanov's method over ℤ, the shape of the error budget, seven ideas and how each borrowed theory is used, where the deep machinery enters | exploratory, with per-claim tags (**[Lean]**, **[graph]**, **[source]**, **[outline]**, **[ours]**) |

Not included: our day-to-day working notes (attempt and referee directories, scripts, raw outputs, data), which
are kept privately. Third-party papers and outlines are cited by link and are not reproduced here.
