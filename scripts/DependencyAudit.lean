/-
# Dependency audit for "completeness from matching mass" (`current-milestone.md`)

Run from the project root, after `lake build`:

    lake env lean scripts/DependencyAudit.lean

For each audited theorem, the script walks every constant reachable from its statement and its
proof — theorem proofs, definitions, instances and auxiliary lemmas, transitively — and reports:

* whether any of the forbidden classification results is reachable;
* which constants of `PadicFields.Example11`, `Example14`, `Example15` are reachable (the
  general-purpose completeness and locality lemmas of Examples 14 and 15, used by
  `GeneralMassFormula.DegreeFormula`, are permitted; the classification results are not);
* the constants whose body is unavailable to the walk (only axioms are expected; anything else
  would make the audit incomplete).

Note: in Lean v4.34, `ConstantInfo.value?` returns `none` for theorems, so a walk based on it
only sees statements; the walk below matches on `ConstantInfo` directly to read theorem proofs.
-/
import GeneralMassFormula.Completeness

open Lean

/-- The classification results that must not be used. -/
def forbidden : List Name :=
  [``PadicFields.Example15.existsUnique_algEquiv,
   ``PadicFields.Example14.nonempty_algEquiv_U',
   ``PadicFields.Example11.sigma_eq,
   ``GeneralMassFormula.QuadraticTest.isDegreeRepresentativeSet,
   ``GeneralMassFormula.QuadraticTest.isPartitionRepresentativeSet_ramified,
   ``GeneralMassFormula.QuadraticTest.isPartitionRepresentativeSet_unramified,
   ``GeneralMassFormula.QuadraticTest.tsum_degree_two,
   ``GeneralMassFormula.QuadraticTest.tsum_ramified,
   ``GeneralMassFormula.QuadraticTest.tsum_unramified,
   ``GeneralMassFormula.QuadraticTest.sum_discWeight_eq_tsum,
   ``GeneralMassFormula.QuadraticTest.sum_discWeight_ramified_eq_tsum]

/-- The audited theorems. -/
def audited : List Name :=
  [``GeneralMassFormula.QuadraticTest.existsUnique_algEquiv_of_mass,
   ``GeneralMassFormula.QuadraticTest.existsUnique_algEquiv_of_mass_ramified,
   ``GeneralMassFormula.QuadraticTest.existsUnique_algEquiv_of_mass_unramified,
   ``GeneralMassFormula.existsUnique_of_sum_eq_tsum,
   ``GeneralMassFormula.existsUnique_of_sum_eq_degree,
   ``GeneralMassFormula.existsUnique_of_sum_eq_partition]

/-- Sanity probes: constants that a proof-reading walk must reach. -/
def probes : List Name :=
  [``GeneralMassFormula.tsum_one_div_w_mul_q_pow_d_degree,
   ``GeneralMassFormula.ramificationIdx_mul_inertiaDeg,
   ``PadicFields.Example15.isLocalRing_of_isIdempotentElem,
   ``PadicFields.Example14.isPrecomplete_of_basis]

/-- The body of a constant, when it has one. -/
def bodyOf : ConstantInfo → Option Expr
  | .thmInfo t => some t.value
  | .defnInfo d => some d.value
  | .opaqueInfo o => some o.value
  | _ => none

/-- Constants that have no body by nature. -/
def bodyless : ConstantInfo → Bool
  | .axiomInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => true
  | _ => false

/-- All constants reachable from `start` through statements and bodies, and the constants whose
body could not be read. -/
def collect (env : Environment) (start : Name) : NameSet × List Name := Id.run do
  let mut visited : NameSet := {}
  let mut missing : List Name := []
  let mut stack : List Name := [start]
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if visited.contains n then continue
      visited := visited.insert n
      match env.find? n with
      | some ci =>
        let mut consts := ci.type.getUsedConstants
        match bodyOf ci with
        | some v => consts := consts ++ v.getUsedConstants
        | none => if !bodyless ci then missing := n :: missing
        for c in consts do
          if !visited.contains c then stack := c :: stack
      | none => missing := n :: missing
  return (visited, missing)

#eval show CoreM Unit from do
  let env ← getEnv
  for n in audited do
    let (deps, missing) := collect env n
    let used := deps.toList
    let bad := forbidden.filter deps.contains
    let ex := fun (p : Name) => used.filter fun c => p.isPrefixOf c
    IO.println s!"## {n}"
    IO.println s!"reachable constants: {used.length}"
    IO.println s!"forbidden results reachable: {bad}"
    IO.println s!"sanity probes reachable: {probes.map fun p => (p, deps.contains p)}"
    IO.println s!"Example11 constants reachable: {ex `PadicFields.Example11}"
    IO.println s!"Example14 constants reachable: {ex `PadicFields.Example14}"
    IO.println s!"Example15 constants reachable: {ex `PadicFields.Example15}"
    IO.println s!"constants without a readable body (axioms excluded): {missing}"
    IO.println ""
