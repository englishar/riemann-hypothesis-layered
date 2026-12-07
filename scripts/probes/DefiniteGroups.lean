import Strip.New.Strip.FourFifths

/-!
# Where definiteness enters

A probe, not part of the proof. It backs `ABC.md` (Why definite unitary groups, and what it costs).

In the Lean, definiteness is one hypothesis, all signs equal, with two roots: no isotropic vectors
(so the first minimum is `≥ 1` at every class) and a compact group at infinity (so finitely many
classes with finite stabilisers). For each target, a step of the proof, the probe walks the
transitive closure of constants used in the target's type and value (the closure `#print axioms`
walks) and reports which definiteness markers it contains, with one shortest chain of uses to each.

It walks twice: once freely, and once with a *cut*, a walk that may not pass through the finiteness
of the class set (`hasFiniteType_of_isLevel`, `isCocompact_finitePart`), so that only other uses of
definiteness survive.

Targets and markers are matched by the last component of their names among the project's constants
(prefix `New.`).

Run from the repository root, after `lake build`:

    lake env lean scripts/probes/DefiniteGroups.lean > scripts/probes/DefiniteGroups.out
-/

open Lean Elab Command

/-- The constants reachable from `root`, never entering `cut`. -/
def closureOf (env : Environment) (root : Name) (cut : NameSet := {}) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n || (cut.contains n && n != root) then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet.toList do
        if !seen.contains m then stack := stack.push m
  return seen

/-- One shortest chain of uses from `root` to `goal`, never entering `cut`. -/
def bfsPath (env : Environment) (root goal : Name) (cut : NameSet := {}) : Option (List Name) := Id.run do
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
        if !seen.contains m && !cut.contains m then
          seen := seen.insert m
          parent := parent.insert m n
          queue := queue.push m
  return none

/-- The project's constants (prefix `New.`) whose last name component is `s`. -/
def bySuffix (env : Environment) (s : String) : Array Name :=
  env.constants.fold (init := #[]) fun acc n _ =>
    let str := n.toString
    if str.startsWith "New." && str.endsWith ("." ++ s) then acc.push n else acc

/-- Steps of the proof (Strip layer). -/
def targets : List String := [
  "exists_short_basis_stdSpace",               -- short basis of a class (Minkowski, transference)
  "span_isShort_eq_top",                       -- integral source forms of log-size O(f a L)
  "chainCombination_eq_sum",                   -- a chain value is a finite sum of kernel values
  "exists_colengthDvd_gaugeLe_compositeLift",  -- divisibility of the composite lift
  "seesaw_identity",                           -- indefinite chain of Poincaré series = definite chain
  "isNearIsometry_e₀_comp_scaledPoincare",     -- Theorem B (B1): one translate is a near-isometry
  "span_short_integralRamified_eq_top",        -- Theorem A
  "covolume_add_index_nonneg_one",             -- Theorem C at the trivial twist
  "star_inequality" ]                          -- the main inequality

/-- Where definiteness is stated or directly used. -/
def markers : List String := [
  "eq_zero_of_isotropic_of_definite",  -- root A: a definite space has no isotropic vectors
  "one_le_firstMinimum",               -- hence first minimum ≥ 1 at every class
  "height_eq_one_of_definite",
  "isCocompact_of_definite",           -- root B: G(ℚ)\G(𝔸) is compact
  "isCocompact_Gamma",
  "hasFiniteType_of_isLevel",          -- finitely many classes, finite stabilisers
  "innerAt_eq_stdClassSum",            -- inner product = finite weighted class sum
  "classIntegral",
  "toAlgForm" ]                        -- analytic forms on a standard space = algebraic forms

def report (env : Environment) (label : String) (cut : NameSet) : CommandElabM Unit := do
  let mk := markers.map fun s => (s, bySuffix env s)
  for t in targets do
    let roots := bySuffix env t
    if roots.isEmpty then
      logInfo m!"[{label}] TARGET {t}: NOT FOUND"
      continue
    for r in roots do
      let cl := closureOf env r cut
      let lines := mk.map fun (s, ms) =>
        match ms.toList.find? (fun m => cl.contains m && !cut.contains m) with
        | none => s!"  {s}: no"
        | some h0 =>
          let path := (bfsPath env r h0 cut).getD []
          s!"  {s}: YES ({h0}); path: {path}"
      logInfo m!"[{label}] TARGET {r} (closure {cl.size} constants)\n{String.intercalate "\n" lines}"

elab "#definite_probe" : command => do
  let env ← getEnv
  report env "free walk" {}
  let cutNames := bySuffix env "hasFiniteType_of_isLevel" ++ bySuffix env "isCocompact_finitePart"
  logInfo m!"CUT = {cutNames}"
  report env "walk avoiding class finiteness" (cutNames.foldl (fun s n => s.insert n) {})

#definite_probe
