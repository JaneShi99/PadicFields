/-
# Dependency audit for "completeness from matching mass" (`current-milestone.md`)

Run from the project root, after `lake build`:

    lake env lean scripts/DependencyAudit.lean

For each audited theorem, the script walks every constant reachable from its statement and its
proof — theorem proofs, definitions, instances and auxiliary lemmas, transitively — and reports:

* whether any of the forbidden classification results is reachable;
* which constants of the case modules holding the earlier classification
  (`Q3Deg2.RamifiedClassification`, `Q3Deg2.UnramifiedUniqueness`, `Q3Deg2.Classification`,
  `Q3Deg2.MassTest`) are reachable: none is expected, since the audited case theorems do not even
  import these modules;
* the constants whose body is unavailable to the walk (only axioms are expected; anything else
  would make the audit incomplete).

Note: in Lean v4.34, `ConstantInfo.value?` returns `none` for theorems, so a walk based on it
only sees statements; the walk below matches on `ConstantInfo` directly to read theorem proofs.
-/
import Cases.Q3Deg2

open Lean

/-- The classification results that must not be used. -/
def forbidden : List Name :=
  [``Q3Deg2.Classification.existsUnique_algEquiv,
   ``Q3Deg2.UnramifiedUniqueness.nonempty_algEquiv_U',
   ``Q3Deg2.RamifiedClassification.sigma_eq,
   ``Q3Deg2.MassTest.isDegreeRepresentativeSet,
   ``Q3Deg2.MassTest.isPartitionRepresentativeSet_ramified,
   ``Q3Deg2.MassTest.isPartitionRepresentativeSet_unramified,
   ``Q3Deg2.MassTest.tsum_degree_two,
   ``Q3Deg2.MassTest.tsum_ramified,
   ``Q3Deg2.MassTest.tsum_unramified,
   ``Q3Deg2.MassTest.sum_discWeight_eq_tsum,
   ``Q3Deg2.MassTest.sum_discWeight_ramified_eq_tsum]

/-- The audited theorems. -/
def audited : List Name :=
  [``Q3Deg2.Completeness.existsUnique_algEquiv_of_mass,
   ``Q3Deg2.Completeness.existsUnique_algEquiv_of_mass_ramified,
   ``Q3Deg2.Completeness.existsUnique_algEquiv_of_mass_unramified,
   ``GeneralMassFormula.existsUnique_of_sum_eq_tsum,
   ``GeneralMassFormula.existsUnique_of_sum_eq_degree,
   ``GeneralMassFormula.existsUnique_of_sum_eq_partition]

/-- Sanity probes: constants that a proof-reading walk must reach. -/
def probes : List Name :=
  [``GeneralMassFormula.tsum_one_div_w_mul_q_pow_d_degree,
   ``GeneralMassFormula.ramificationIdx_mul_inertiaDeg,
   ``PadicFields.AdicComplete.isLocalRing_of_isIdempotentElem,
   ``PadicFields.AdicComplete.isPrecomplete_of_basis,
   ``Q3Deg2.Certificate.valid_certXSqAddSix,
   ``Q3Deg2.Unramified.ramificationIdx_U']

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
    IO.println s!"RamifiedClassification constants reachable: {ex `Q3Deg2.RamifiedClassification}"
    IO.println s!"UnramifiedUniqueness constants reachable: {ex `Q3Deg2.UnramifiedUniqueness}"
    IO.println s!"Classification constants reachable: {ex `Q3Deg2.Classification}"
    IO.println s!"MassTest constants reachable: {ex `Q3Deg2.MassTest}"
    let caseMods := (used.filterMap fun c =>
      (env.getModuleFor? c).filter fun m => m.getRoot == `Cases).eraseDups
    IO.println s!"case modules reachable: {caseMods}"
    IO.println s!"constants without a readable body (axioms excluded): {missing}"
    IO.println ""
