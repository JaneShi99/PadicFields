> **Outdated (note of 2026-12-10, added by Claude at the author's request).** This file is the
> last milestone of the earlier roadmap: the refactor, READY FOR REVIEW since 2026-10-20. That
> roadmap is paused since 2026-11-06. It says nothing of the enumeration libraries, where the
> work has been since November 2026. For the current state read `debrief.md`, then the
> docstrings of `Enumeration.lean` and `EnumerationNative.lean`.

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

**Status: READY FOR REVIEW (2026-10-20; implemented and Lean-checked, see the handoff below).**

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

## Handoff — READY FOR REVIEW (Claude, 2026-10-20)

**Indivisible-milestone rule.** This milestone is one unit: G1–G6 and completeness from matching
mass keep their statements, hypotheses, summation classes and proof-dependency requirements; they
are not added to, split, renamed as goals, weakened or replaced. Partial work stays IN PROGRESS;
GPT reviews before COMPLETE; the user handles commits. Nothing below redefines completion.

### Layout: three Lake libraries

`lakefile.toml` now has `defaultTargets = ["PadicFields", "GeneralMassFormula", "Cases"]`. The
dependency direction is `Cases → PadicFields, GeneralMassFormula → MassFormula, Mathlib`.

**Reusable library `PadicFields`** (root `PadicFields.lean`, namespaces `PadicFields.<File>`):

| Module | Contents (origin) |
| --- | --- |
| `PadicFields/Qp.lean` | `padicIntEquiv : ℤ_[p] ≃+* 𝒪[ℚ_[p]]`, `irreducible_p`, `maximalIdeal_eq`, `pow_p_dvd_int_iff`, `map_maximalIdeal`, `residueFieldEquiv : 𝓀[ℚ_[p]] ≃+* ZMod p`, `q_eq : q ℚ_[p] = p`, `natCard_residueField`, `ringChar_residueField` (example2 §PadicInt; example8/example14, generalized from `3` to `p` with the same proofs) |
| `PadicFields/Eisenstein.lean` | `isEisensteinAt_X_sq_add_C`, `irreducible_X_sq_add_C` (example1), `isEisensteinAt_X_sq_add_C_of_dvd`, and for a root `x` of `X² + a`: `isIntegral`, `minpoly_eq`, `isEisensteinAt`, `finrank_adjoin`, `isTotallyRamified_adjoin`, `ramificationIdx_adjoin`, `mem_sigma_adjoin`, `maximalIdealAbove_eq`, `inertiaDeg_adjoin`, `residueEquiv`, `adjoinRootEquiv` (example2 §Root) |
| `PadicFields/Invariants.lean` | `inertiaDeg_map`, `integersEquiv`, `map_maximalIdealAbove`, `ramificationIdx_eq`, `inertiaDeg_eq`, `isEmpty_algEquiv_of_ramificationIdx_ne`, `isEmpty_algEquiv_of_inertiaDeg_ne` (example3); `isEmpty_algEquiv_of_equiv` (example13, with `ℚ_[3]` replaced by a variable `R`) |
| `PadicFields/AdicComplete.lean` | `mem_smul_top_iff_of_basis`, `isPrecomplete_of_basis`, `eq_of_le_of_natCard_quotient_le`, `exists_sq_add_one_eq_zero_of_natCard` (example14 §General, §Hensel); `eq_zero_or_eq_one_of_isIdempotentElem`, `isLocalRing_of_isIdempotentElem`, `isUnit_of_isUnit_mk`, `isLocalRing_of_quotient` (example15 §General) |
| `PadicFields/Quadratic.lean` | `natCard_algEquiv_eq_two` (example9) |
| `PadicFields/Panayi/Certificate.lean` | `ResidueData`, `Cert`, `Cert.poly`, `Cert.Valid`, `valid_node_iff`, `Valid.map_eval_ne_zero`, `Valid.comp_eq`, `Valid.child` (example4 without the `X² + 6` tree) |
| `PadicFields/Panayi/Soundness.lean` | `Cert.Valid.eval_ne_zero` (example6) |

**Reusable library `GeneralMassFormula`** (root `GeneralMassFormula.lean`): unchanged files G1–G5,
with `DegreeFormula.lean` importing `PadicFields.AdicComplete` instead of `PadicFields.example15`,
`BaseCompatibility.lean`/`Transport.lean`/`Partition.lean` using `PadicFields.Invariants` instead
of `Example3`, and `Completeness.lean` reduced to the general criterion
(`mem_of_sum_eq_tsum`, `weight_pos`, `weight_eq_of_algEquiv`, `existsUnique_of_sum_eq_tsum`,
`exists_representativeSet`, `exists_isDegreeRepresentativeSet`, `existsUnique_of_sum_eq_degree`,
`existsUnique_of_sum_eq_partition`; proofs untouched). `QuadraticTest.lean` (G6) moved to the
case side. The root no longer imports any case module.

**Case library `Cases`** (root `Cases.lean` → `Cases/Q3Deg2.lean`; namespace `Q3Deg2`, with the
fields directly in `Q3Deg2` and each other file in `Q3Deg2.<File>`):

| Module | Contents (origin) |
| --- | --- |
| `Cases/Q3Deg2/Fields.lean` | `irreducible_three`, `irreducible_six`, `K`, `L`, `finrank_K`, `finrank_L`, `root3`, `root6`, `K'`, `L'`, `finrank_K'`, `finrank_L'` (new one-liners), `equiv_K`, `equiv_L` (example1, example2 §Three); `g`, `gInt`, `irreducible_g`, `U`, `finrank_U`, `rootU`, `minpoly_rootU`, `isIntegral_rootU`, `U'`, `finrank_U'`, `equiv_U` (example12) |
| `Cases/Q3Deg2/Ramified.lean` | `ramificationIdx_K'/L'`, `inertiaDeg_K'/L'`, `maximalIdealAbove_K'/L'`, `K'_mem_sigma`, `L'_mem_sigma`, `residueEquiv_K'/L'` (example2 §Three, each a one-line instance of `Eisenstein`) |
| `Cases/Q3Deg2/Unramified.lean` | `finrank_B`, `ξ`, `resEquiv`, `isMaximal_I`, `maximalIdealAbove_eq`, `maximalIdealAbove_eq_span`, `inertiaDeg_U'`, `ramificationIdx_U'`, `isEmpty_algEquiv_U'_K'` … `isEmpty_algEquiv_L_U` (example13), `K'_ne_U'`, `L'_ne_U'` (QuadraticTest) |
| `Cases/Q3Deg2/Certificate.lean` | `certXSqAddSix` (example4), `OK`, `unif`, `red`, `resData`, `comp_identity`, `valid_certXSqAddSix` (example5), `no_root_X_sq_add_six` (example6), `no_root_K'`, `isEmpty_algEquiv_L'_K'`, `isEmpty_algEquiv_K'_L'`, `isEmpty_algEquiv_L_K`, `isEmpty_algEquiv_K_L` (example7), `K'_ne_L'` (example10) |
| `Cases/Q3Deg2/Weights.lean` | `q_eq : q ℚ_[3] = 3`, `ringChar_residueField`, `c_eq_zero`, `d_eq_one` (example8); `w_K'`, `w_L'` (example9); `weight_K'/L'`, `discWeight_K'/L'`, `sum_weight_ramified` (was `Example10.sum_weight`), `sum_discWeight_ramified` (was `Example10.sum_discWeight`); `w_U'`, `discIdeal_U'`, `d_U'`, `discWeight_U'`, `K'/L'/U'_mem_partition`, the `ℝ≥0∞` arithmetic, `sum_divisors_two`, `sum_discWeight` (`5/6`), `coe_finset_eq`, `coe_finset_eq_ramified` (QuadraticTest) |
| `Cases/Q3Deg2/Completeness.lean` | `eq_of_nonempty_algEquiv`, `finrank_eq_two`, `sum_discWeight_eq_sum_divisors`, **`existsUnique_algEquiv_of_mass`**, `existsUnique_algEquiv_of_mass_ramified`, `existsUnique_algEquiv_of_mass_unramified` (the `QuadraticTest` namespace of the old `GeneralMassFormula/Completeness.lean`) |
| `Cases/Q3Deg2/RamifiedClassification.lean` | `tsum_one_div_w_mul_three_pow_c`, `tsum_one_div_w`, `tsum_one_div_w_mul_three_pow_d` (example8); `sum_weight_eq_tsum`, `sum_discWeight_eq_tsum` (example10); `tsum_one`, `encard_sigma`, `sigma_eq`, `isRepresentativeSet` (example11) |
| `Cases/Q3Deg2/UnramifiedUniqueness.lean` | `three_mem_I`, `natCard_quotient`, `maximalIdealAbove_eq`, `exists_sq_add_one_eq_zero`, `nonempty_algEquiv_U'` (example14) |
| `Cases/Q3Deg2/Classification.lean` | `ramificationIdx_mul_inertiaDeg` (now a one-line corollary of the general degree formula), `ramificationIdx_inertiaDeg`, `existsUnique_algEquiv` (example15) |
| `Cases/Q3Deg2/MassTest.lean` | `isDegreeRepresentativeSet`, `isPartitionRepresentativeSet_ramified/_unramified`, `tsum_ramified`, `tsum_unramified`, `tsum_degree_two`, `sum_discWeight_eq_tsum`, `sum_discWeight_ramified_eq_tsum` (QuadraticTest, G6) |

Deleted: `PadicFields/example1.lean` … `example15.lean`, `GeneralMassFormula/QuadraticTest.lean`
(all contents relocated as above), and the template `PadicFields/Basic.lean` (`import Mathlib`
and `first_example : n + 0 = n`, not a project result).

### The final classification and its route

`Q3Deg2.Completeness.existsUnique_algEquiv_of_mass` (`Cases/Q3Deg2/Completeness.lean`): every
quadratic subextension of `SeparableClosure ℚ_[3]` is `ℚ₃`-isomorphic to exactly one of `K'`,
`L'`, `U'`. It applies `GeneralMassFormula.existsUnique_of_sum_eq_degree` (the general
criterion, unchanged) to the three fields, their pairwise non-isomorphism (`Certificate`,
`Unramified`) and the weight identity `1/6 + 1/6 + 1/2 = 1/3 + 1/2` (`Weights`). The two
partition versions use `existsUnique_of_sum_eq_partition` with the masses `1/3` and `1/2`. The
general partition mass is still `1 / (f q^(f(e − 1))` and the degree-`n` mass
`∑_{f ∣ n} 1 / (f q^(n − f))` (`GeneralMassFormula/Partition.lean`, untouched).

### What a future case `(p, n)` must supply (the facts consumed by the libraries)

1. **Fields** (`Fields`): defining polynomials with irreducibility proofs, chosen roots in the
   separable closure, the subfields `E_i` and their degrees `n`; optionally quotient models and
   the identifications.
2. **Invariants** (`Ramified`, `Unramified`): for each candidate, `e` and `f`
   (`MassFormula.ramificationIdx`, `Ideal.inertiaDeg (maximalIdealAbove E) 𝒪[ℚ_[p]]`), hence
   membership in `partition ℚ_[p] e f`; for Eisenstein quadratics `X² + a` this is free from
   `PadicFields.Eisenstein`; for other fields it is proved by hand, as for `U'`.
3. **Residue data and certificates** (`Certificate`): for each pair with equal `(e, f)`, a
   `Panayi.ResidueData` on `integers E_i` (uniformizer, reduction map to the finite residue
   field, representatives) and a `Panayi.Cert` for the defining polynomial of `E_j` with a proof
   of `Cert.Valid` (decidable branch conditions); soundness and the passage to `E_i ≇ E_j` are
   the library's. Pairs with different `(e, f)` are separated by `PadicFields.Invariants`.
4. **Weights** (`Weights`): `w E_i` (for quadratics, `PadicFields.Quadratic`; in general an
   automorphism count) and `d E_i` (`GeneralMassFormula.discIdeal_eq_span_discr` /
   `d_eq_multiplicity` with an integral basis; `d = 0` for unramified fields via
   `isUnit_discr_of_isMaximal_map`), the values of `1 / (w q^d)`, distinctness of the candidates
   as intermediate fields, and the arithmetic identity "sum of weights = mass".
5. **Conclusion** (`Completeness`): one application of `existsUnique_of_sum_eq_degree` or
   `existsUnique_of_sum_eq_partition`.

This inventory is the input for the later certificate interface; it is not implemented here.

### Verification (Lean v4.34.0, mathlib v4.34.0, patched MassFormula)

- `lake build` (all three libraries): `Build completed successfully (8974 jobs)`, no errors;
  the only warnings are the pre-existing mathlib header-linter notices ("Copyright too short"),
  present on every project file before this milestone too.
- `grep sorry` over `PadicFields/`, `GeneralMassFormula/`, `Cases/`, `scripts/`: none.
- `#print axioms` on the 21 principal results of the three libraries (both classifications, the
  G6 totals, the general criteria and masses, Panayi soundness, `Eisenstein.inertiaDeg_adjoin`,
  `Invariants.inertiaDeg_eq`, `AdicComplete.isLocalRing_of_quotient`, `Qp.q_eq`): only
  `propext`, `Classical.choice`, `Quot.sound`.
- Import boundary: `lake env lean scripts/ImportBoundary.lean` (new) loads the roots
  `PadicFields` and `GeneralMassFormula` and reports `case modules reachable from the reusable
  roots: []` (10779 modules in the closure, 8 `PadicFields.*`, 13 `GeneralMassFormula.*`).
- Dependency audit: `lake env lean scripts/DependencyAudit.lean` (names updated; it now imports
  `Cases.Q3Deg2`, reports constants from each earlier-route module, and lists the case modules
  reached) — report regenerated in `scripts/dependency-audit.md`. For the three case theorems and
  the three general theorems: forbidden results reachable: none; constants of
  `RamifiedClassification`, `UnramifiedUniqueness`, `Classification`, `MassTest`: none; the
  general theorems reach no case module; bodies unavailable: none. Reachable-constant counts
  56407 / 56234 / 56125 / 34124 / 55244 / 55205 (the general three unchanged since 2026-10-07).

### Notes for the reviewer (all organizational; no statement of a preserved result changed)

- **Single source.** The `ℚ₃`-specific copies of the general structure of the ring of integers
  were removed in favour of `GeneralMassFormula.DegreeFormula` at `K = ℚ₃`: `Example13`'s and
  `Example14`'s `B`, `I`, `IsIntegralClosure`/`IsTorsionFree`/`Module.Finite`/`Module.Free`/
  `IsDedekindDomain` instances, `isFractionRing_integer`, `algebraMap_injective`,
  `algebraMap_U'_injective`, `I_ne_bot`, `I_le_maximalIdealAbove`, `I_ne_top`, `finrank_quotient`
  (`Example14`'s), the `Finite`/`Nontrivial`/`Module.Finite` instances on `B ⧸ I`,
  `isAdicComplete_I`, `isMaximal_maximalIdealAbove`, `liesOver_maximalIdealAbove`, and
  `Example15`'s `isLocalRing_quotient`, `IsLocalRing (B E)`, `maximalIdealAbove_eq`,
  `ramificationIdx_mul_inertiaDeg` (general form). The case keeps the genuinely `ℚ₃`-specific
  statements (`Unramified.finrank_quotient = 2`, `UnramifiedUniqueness.natCard_quotient = 3²`,
  `Classification.ramificationIdx_mul_inertiaDeg = 2`, …) as corollaries of the general ones.
- **Generalized `3 → p`** with identical proofs: `Qp.q_eq`, `Qp.ringChar_residueField`,
  `Qp.natCard_residueField`; the `ℚ₃` statements remain (`Weights.q_eq`,
  `Weights.ringChar_residueField`, `UnramifiedUniqueness.natCard_residueField`).
  `Invariants.isEmpty_algEquiv_of_equiv` likewise has `ℚ_[3]` replaced by a variable `R`.
- **Renamed** (clashes within one namespace): `Example10.sum_weight` → `Weights.sum_weight_ramified`,
  `Example10.sum_discWeight` → `Weights.sum_discWeight_ramified`; everything else keeps its name
  under the new namespace. Two convenience lemmas were added: `finrank_K'`, `finrank_L'`.
- `Example14`'s `instance : Finite (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]])` is subsumed by `DegreeFormula`'s
  general instance.
- `README.md`, `GeneralMassFormula/README.md` and the three root modules describe the layout.

### Remaining obligations and blockers

None known for this milestone. Not done (out of scope, later goals): the certificate format and
the deterministic generator; generalizing `PadicFields.Eisenstein` beyond `X² + a`, `Weights`'
tameness lemmas beyond `(3, 2)`, or the Hensel lemma of `AdicComplete` beyond `X² + 1` over `𝔽₉`.
