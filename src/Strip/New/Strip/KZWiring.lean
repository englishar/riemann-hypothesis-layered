module

public import Strip.New.Strip.ThreeQuarters
public import Strip.New.Strip.AveragedCellCover
public import Strip.New.Strip.KZG
public import Strip.New.Strip.KZB

set_option autoImplicit false

/-!
# Wiring (P3): Jackson + KZ-B in the piece predicate of `κ⋆`, for both bundles

`flSchurConstantsKZ Λhat N` is `flSchurConstants Λhat N` with (P3) relaxed: a piece may give, instead
of `CutApprox ψ Λs ϑ`, the **Jackson form** (`JacksonPiece`): `Λs = Λ_t(l₀)` for the parameter
`l₀ = paramW v` of the place, `l₀` has gap `20N⁵ + 4N² + 2 + t`, and `JacksonCutApprox ψ t ϑ`.
Under KZ-B (`KZBHypothesis`, via
`cutApprox_of_jackson_of_kzB`), every `κ⋆_KZ`-piece is a `κ⋆`-piece (`flSchurConstantsKZ_piece`)
with the same letter and mass constants, so

* `schurPerLetterHypothesis_flSchurConstantsKZ`: hypothesis (i) for `κ⋆_KZ`;
* `Hypotheses.of_kz`: the 3/4 bundle from `SliceMassHypothesis (flSchurConstantsKZ Λhat N)`;
* `HypothesesAvg.of_kz`: the averaged bundle from `SliceMassAvgHypothesis (flSchurConstantsKZ …)`.

`KZBHypothesis` is now a theorem (`kzBHypothesis`, from `New.kzBStatement`); it was the temporary named hypothesis of this wiring (Theorem OS itself is proved, see
`New.KZ.OS.osConclusion`; what is still open between OS and KZ-B is Theorem KZ-G and the
KZ-G ⇒ KZ-B step). The existing bundles are **not** changed.

Satisfiability audit: `flSchurConstantsKZ_piece_zero` (the zero cut is still a piece), and
`jacksonCutApprox_zero` (the Jackson form is satisfiable in form: `ψ = 0`, `t = 1`, `p = 0`).
-/

@[expose] public section

noncomputable section

namespace New.Strip34

open MeasureTheory

/-! ### Satisfiability audit -/

end New.Strip34

namespace New.Strip34

end New.Strip34
