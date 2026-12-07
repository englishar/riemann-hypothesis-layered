import Strip.New.Strip.Cover.FinalMain
import Strip.New.Strip.FourFifths
import Twist.New.Reduction.MainInequality

/-!
# Where the arithmetic enters: which L-function facts each half of the proof reaches

A probe, not part of the proof. It backs `ABC.md` (Where the arithmetic enters), together with the
mutation probes in `mutations/`.

For each target it walks the transitive closure of constants used in the target's type and value
(the closure `#print axioms` walks) and reports:
* which markers the closure contains (the two identities that glue the halves, the zeros-side lemmas,
  Euler products, the functional equations, the constants at `s = 1`);
* every constant in the closure from `DirichletCharacter`, `riemannZeta…` or `completedRiemannZeta…`
  whose name contains `one_sub` (functional equations), `ne_zero`, `eulerProduct` or `residue`;
* one shortest chain of uses from the upper-bound half to each Euler product, and to the constant
  at `s = 1`.

Targets are matched by the last components of their names among the project's constants (prefix
`New.`), so both the strip and the RH form of the main inequality are walked.

Run from the repository root, after `lake build`:

    lake env lean scripts/probes/ArithmeticEntry.lean > scripts/probes/ArithmeticEntry.out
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

/-- One shortest chain of uses from `root` to `goal` (breadth first). -/
def bfsPath (env : Environment) (root goal : Name) : Option (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue : Array Name := #[root]
  let mut i := 0
  while h : i < queue.size do
    let n := queue[i]
    i := i + 1
    if n == goal then
      let mut path := [n]
      let mut cur := n
      while cur != root do
        cur := parent.getD cur root
        path := cur :: path
      return some path
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        if !seen.contains m then
          seen := seen.insert m
          parent := parent.insert m n
          queue := queue.push m
  return none

/-- The project's constants (prefix `New.`) whose name ends with `s`. -/
def bySuffix (env : Environment) (s : String) : Array Name :=
  env.constants.fold (init := #[]) fun acc n _ =>
    let str := n.toString
    if str.startsWith "New." && str.endsWith ("." ++ s) then acc.push n else acc

def isSubstr (pat s : String) : Bool := (s.splitOn pat).length > 1

/-- Upper-bound half: the main inequality (strip and RH forms) and the size estimate.
Zeros side: the criterion and the strip theorem. -/
def targets : List String := [
  "Strip.star_inequality", "New.star_inequality", "weylNormSq_compositeLift_le",
  "LFunction_ne_zero_of_primeRemainder_le", "dirichletL_ne_zero_four_fifths" ]

/-- Markers. -/
def markers : List Name := [
  -- the two identities that glue the halves
  `New.LSeriesHasSum_lambdaKResidueClass,
  `New.Data.primeSum_eq_sum_localPrimeSum,
  -- the zeros side
  `New.isPolar_primeRemainder,
  `DirichletCharacter.LSeriesHasSum_twist_vonMangoldt,
  -- functional equations
  `DirichletCharacter.IsPrimitive.completedLFunction_one_sub,
  `riemannZeta_one_sub,
  `completedRiemannZeta_one_sub,
  -- Euler products in `Re s > 1`
  `DirichletCharacter.LSeries_eulerProduct_hasProd,
  `riemannZeta_eulerProduct_hasProd,
  `New.QuadField.eulerProd_one_eq_zeta_mul,
  -- the constants at `s = 1`: Chowla–Selberg, the Kronecker limit formula, `Re logDerivMean` at 1
  `New.CMLattice.chowla_selberg,
  `New.CMLattice.sum_kronecker_terms,
  `New.re_logDerivMean_one ]

def patterns : List String := ["one_sub", "ne_zero", "eulerProduct", "residue"]

def lFunctionFact (n : Name) : Bool :=
  let s := n.toString
  (s.startsWith "DirichletCharacter." || s.startsWith "riemannZeta" ||
    s.startsWith "completedRiemannZeta") && patterns.any (isSubstr · s)

elab "#arithmetic_probe" : command => do
  let env ← getEnv
  for t in targets do
    let roots := env.constants.fold (init := #[]) fun acc n _ =>
      let s := n.toString
      if s.startsWith "New." && (s == t || s.endsWith ("." ++ t)) then acc.push n else acc
    if roots.isEmpty then
      logInfo m!"TARGET {t}: NOT FOUND"
      continue
    for r in roots do
      let cl := closureOf env r
      let ms := markers.map fun m =>
        s!"  {m}: {if (env.find? m).isNone then "(no such constant)"
          else if cl.contains m then "reached" else "not reached"}"
      let facts := (cl.toList.filter lFunctionFact).map toString |>.toArray.qsort (· < ·)
      logInfo m!"TARGET {r} (closure {cl.size} constants)\n{String.intercalate "\n" ms}\n  \
        L-function facts in the closure ({facts.size}):\n    {String.intercalate "\n    " facts.toList}"
  -- shortest chains from the upper-bound half to the Euler products and the constant at 1
  for t in bySuffix env "star_inequality" do
    for g in [`DirichletCharacter.LSeries_eulerProduct_hasProd, `riemannZeta_eulerProduct_hasProd,
        `New.re_logDerivMean_one] do
      match bfsPath env t g with
      | some p => logInfo m!"PATH {t} -> {g} ({p.length - 1} steps):\n  {String.intercalate " ->\n  " (p.map toString)}"
      | none => logInfo m!"NOPATH {t} -> {g}"

#arithmetic_probe
