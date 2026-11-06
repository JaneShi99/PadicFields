/-
# Import-boundary check for the reusable libraries (`current-milestone.md`)

Run from the project root, after `lake build`:

    lake env lean scripts/ImportBoundary.lean

It loads the public root modules of the two reusable libraries and lists every module of their
transitive import closure whose root is `Cases`. The expected output has an empty list, and the
script fails otherwise. (The `Cases` library itself is not imported here.)
-/
import PadicFields
import GeneralMassFormula

open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let ofRoot (r : Name) := (mods.filter fun m => m.getRoot == r).qsort (·.toString < ·.toString)
  IO.println s!"modules in the import closure of PadicFields and GeneralMassFormula: {mods.size}"
  IO.println s!"PadicFields modules: {(ofRoot `PadicFields).toList}"
  IO.println s!"GeneralMassFormula modules: {(ofRoot `GeneralMassFormula).toList}"
  let bad := ofRoot `Cases
  IO.println s!"case modules reachable from the reusable roots: {bad.toList}"
  unless bad.isEmpty do
    throwError "import boundary violated: a reusable module imports a case module"
