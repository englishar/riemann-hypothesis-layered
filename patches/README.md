# LOCAL PATCH (drop when upstream fixes)

`tauceti-rename-apply_le_one_of_isIntegral.patch` is a patch to the Tau Ceti dependency
(rev in `lakefile.toml`, apply inside `.lake/packages/TauCeti` with `git apply`).

Mathlib (`NumberField/Ostrowski.lean`, since 2026-11-29) and
`TauCeti.Analysis.AbsoluteValue.Nonarchimedean` both declare
`IsNonarchimedean.apply_le_one_of_isIntegral`. `Statements.lean` has `public import Mathlib`, so any
module that sees `Statements` and a Tau Ceti module reaching `Nonarchimedean` fails with
"environment already contains". The patch renames Tau Ceti's lemma to
`apply_le_one_of_isIntegral'` (and its three callers). Nothing else changes.

Tau Ceti's newer tag `main-2026-12-06` still declares the lemma under the same name, so the patch is still needed
there.
