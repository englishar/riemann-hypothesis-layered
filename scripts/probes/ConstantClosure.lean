import Strip.New.Strip.Linear
import Twist.New.Reduction.ShortAndEnough
import Twist.New.Determinant.Twist.LongForms

/-!
# Which analytic inputs each of Theorems A, B and C reaches

A probe, not part of the proof. It backs the remark under Theorem A in `ABC.md`: the size estimate
uses neither Siegel–Weil nor the Rallis inner product formula, and the Rallis inner product formula
and the non-vanishing of lifts enter only through Theorem C.

For each target below it walks the transitive closure of constants used in the target's type and
value (the closure `#print axioms` walks) and reports which markers the closure contains. Markers are
matched by the last component of their name among the project's constants (prefix `New.`), so every
constant with that last component counts.

Run from the repository root, after `lake build`:

    lake env lean scripts/probes/ConstantClosure.lean > scripts/probes/ConstantClosure.out

The output on this tree is `ConstantClosure.out`.
-/

open Lean Elab Command

/-- The constants reachable from `root` through the constants used in types and values. -/
def closureOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        if !seen.contains m then stack := stack.push m
  return seen

/-- The project's constants (prefix `New.`) whose last name component is `s`. -/
def bySuffix (env : Environment) (s : String) : Array Name :=
  env.constants.fold (init := #[]) fun acc n _ =>
    let str := n.toString
    if str.startsWith "New." && str.endsWith ("." ++ s) then acc.push n else acc

/-- The targets: the size estimate, and Theorems A, B and C as `ABC.md` cites them. -/
def targets : List (String × Name) := [
  ("size estimate", `New.Data.weylNormSq_compositeLift_le),
  ("Theorem A", `New.Data.span_short_integralRamified_eq_top),
  ("Theorem B", `New.Data.enough_forms),
  ("Theorem B, one translate", `New.Data.indexLe_normalizedPoincare),
  ("Theorem B, strip", `New.Data.le_finrank_range_normalizedPoincare_one),
  ("Theorem C", `New.Data.integral_forms_long),
  ("Theorem C, trivial twist", `New.Data.covolume_add_index_nonneg_one) ]

/-- The markers: Siegel–Weil, the Rallis inner product formula, non-vanishing of lifts, the seesaw. -/
def markers : List (String × String) := [
  ("Siegel–Weil", "siegel_weil"),
  ("Rallis inner product formula", "inner_product_formula"),
  ("Rallis, coset term", "rallis_inner_product_cosetTerm"),
  ("non-vanishing of lifts", "singleLift_injective"),
  ("seesaw identity", "seesaw_identity"),
  ("class sums and densities", "classSum_eq_mul_normDensity") ]

elab "#closure_probe" : command => do
  let env ← getEnv
  let mk := markers.map fun (label, s) => (label, s, bySuffix env s)
  for (label, s, ms) in mk do
    logInfo m!"marker {label} ({s}): {ms}"
  for (label, t) in targets do
    if (env.find? t).isNone then
      logInfo m!"{label} {t}: NOT FOUND"
      continue
    let cl := closureOf env t
    let lines := mk.map fun (ml, _, ms) =>
      s!"  {ml}: {if ms.any cl.contains then "reached" else "not reached"}"
    logInfo m!"{label} {t} (closure {cl.size} constants)\n{String.intercalate "\n" lines}"

#closure_probe
