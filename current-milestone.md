# Refactor: separate reusable libraries from case-specific proofs

## Fixed roadmap contract

- This is **one indivisible milestone**. Helper files, internal tasks, and multiple sessions
  are allowed; adding, splitting, weakening, or replacing the goal requires the user's approval.
- G1–G6 and completeness from matching mass are accepted. Their mathematical statements,
  hypotheses, summation classes, and proof-dependency requirements remain unchanged.
- Partial work stays **IN PROGRESS**. Mark **READY FOR REVIEW** only when the entire goal is
  implemented and Lean checking is reported clean; GPT review precedes **COMPLETE**.
- Report blockers and remaining obligations without redefining completion. Repeat the
  indivisible-milestone rule in each handoff.
- Claude implements and checks compilation; GPT reviews without running the Lean toolchain.
  The user handles commits.

## Current goal

**Status: READY FOR IMPLEMENTATION (2026-10-20).**

Separate the existing project into reusable mathematical libraries and clearly grouped
case-specific code, preserving all existing results. The present case is `(p, n) = (3, 2)`.
This milestone concerns separation of existing code; certificate formats and the deterministic
generator come afterward. Claude chooses the file layout, namespaces, and implementation.

## The boundary

**Reusable libraries** contain local-field theory, polynomial and invariant lemmas, Panayi
certificate structures and soundness, the general mass formulas, and completeness from
matching mass. A lemma for a reusable family, such as quadratic extensions or Eisenstein
polynomials of the form `X² + a`, belongs here within its stated scope. It need not be
generalized to every degree during this refactor.

**Case-specific code** contains the chosen polynomials and fields, their concrete residue data,
invariant values, Panayi trees and validity proofs, weight calculations, and final
classification. For our example this includes `K′`, `L′`, `U′`, `certXSqAddSix`, and the
three-field application of completeness. A parameterized coefficient ring does not make the
fixed `X² + 6` certificate a general algorithm.

The dependency direction is **case modules → reusable libraries → imported dependencies**.
No reusable module, including its public root module, may import a case module directly or
transitively. Moving an entire mixed example file under a library name does not establish this
boundary. Any retained legacy import wrappers that load cases belong on the case side.

## Natural-language rationale and preserved proof

A reusable theorem depends on its stated parameters and hypotheses. Moving it and its general
dependencies into a library preserves its proof; the case modules then supply the same concrete
objects and hypotheses. This is an organizational change, with the existing mathematics as
the reference, rather than a request for new generalizations or proof golfing.

In particular, the general partition mass remains `1 / (f q^(f(e − 1)))`, and the degree-`n`
mass remains `∑_{f ∣ n} 1 / (f q^(n − f))`. The completeness argument still says that pairwise
non-isomorphic candidates whose certified weights exhaust the finite expected mass leave no
room for another class, since each omitted class would contribute positive weight.

For our three quadratic fields over `ℚ₃`, their weights `1/6 + 1/6 + 1/2` equal the independent
mass target `5/6`. Every quadratic subextension of the fixed separable closure must therefore
be isomorphic to exactly one candidate. Preserve this route, its two partition versions, and
the earlier results already present in the project.

## Useful starting points

- `GeneralMassFormula/Completeness.lean` contains both general criteria and the concrete
  quadratic application, and currently imports `QuadraticTest`.
- `GeneralMassFormula/DegreeFormula.lean` imports `example15` to obtain general completeness
  and locality helpers from `example14` and `example15`.
- `PadicFields/example4.lean` and `example6.lean` mix the reusable Panayi theory with the
  `X² + 6` certificate or its application; `example5` supplies its concrete validity proof.
- `example1`, `example2`, `example3`, and `example9` also contain reusable polynomial,
  invariant, or quadratic-automorphism lemmas alongside or underneath example imports.
- `GeneralMassFormula.lean` currently imports `QuadraticTest`; the public library entry points
  are part of the separation. These examples are starting points, not an exhaustive inventory.

## Completion criteria

- The reusable libraries can be imported independently, with no case modules in their
  transitive import graph. Reusable proofs have a single source, and the `(3, 2)` application
  is clearly grouped and consumes those libraries.
- All existing mathematical results retain their statements and hypotheses, with no `sorry`
  or additional axioms. File and declaration renaming is allowed; the handoff identifies the
  new locations of the principal results.
- The classification through `5/6` still uses the general completeness criterion. It does not
  acquire a dependency on the earlier example classifications (`Example15.existsUnique_algEquiv`,
  `Example14.nonempty_algEquiv_U'`, `Example11.sigma_eq`) or the G6 representative-set and
  mass-total wrappers that depend on them, including under renamed equivalents. General
  unramified-field theory remains reusable.
- Claude reports clean compilation and verifies the import boundary. The existing theorem
  dependency audit (`scripts/DependencyAudit.lean` and its saved report) continues to cover
  the preserved completeness results after any renaming. `#print axioms` alone does not check
  this dependency requirement.
- The review handoff gives a concise map of the reusable modules and case modules, the
  location of the final classification, and the concrete facts a future case must supply.
  This inventory will inform the later certificate interface; implementing it is a later goal.
