# notes/

A small selection of our own notes on the proof and on this edition. They are not part of the Lean proof and
nothing in them is needed to check it. Labels used below:

- **Lean-checked**: the statement is a Lean theorem in this repository (standard axioms only).
- **AI-refereed**: checked by a separate adversarial AI agent, not by a person.
- **Exploratory**: our reading or analysis; neither machine-checked nor refereed.

None of these notes has been reviewed by a human mathematician.

| file | what it is | status |
|---|---|---|
| `explainer/index.html` | an illustrated, non-technical explainer: the idea of the proof (Steps 1–7) and our results in order (Steps 8–11). Open it in a browser. Each claim carries a tag on the page: **Lean**, **our accounting**, **guess** | mixed; the Lean-tagged results are the strips and Λ ≤ 9/50 listed in the top-level `OVERVIEW.md`; everything else is exploratory or AI-refereed |
| `ARCHITECTURE.md` | §§1–8 of our architecture note (29 Nov 2026, before the layered refactor): the proof as Stepanov's method over ℤ, the shape of the error budget, seven ideas and how each borrowed theory is used, where the deep machinery enters | exploratory, with per-claim tags (**[Lean]**, **[graph]**, **[source]**, **[outline]**, **[ours]**) |

Not included: our day-to-day working notes (attempt and referee directories, scripts, raw outputs, data), which
are kept privately. Step 11 of the explainer describes a standalone extraction of the 5/6 strip; that project is
not in this repository. Third-party papers and outlines are cited by link and are not reproduced here.
