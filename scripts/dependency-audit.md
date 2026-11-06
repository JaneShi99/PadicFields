# Dependency audit — completeness from matching mass (2026-10-20, after the library/case separation)

Produced by `lake env lean scripts/DependencyAudit.lean` (Lean v4.34.0, after `lake build`).
The script imports the case root `Cases.Q3Deg2` and walks every constant reachable from the
statement and the proof of each theorem, transitively through theorem proofs, definitions,
instances and auxiliary lemmas.

Forbidden results (checked for every audited theorem): the earlier classification
`Q3Deg2.Classification.existsUnique_algEquiv`, `Q3Deg2.UnramifiedUniqueness.nonempty_algEquiv_U'`,
`Q3Deg2.RamifiedClassification.sigma_eq`, and G6's `Q3Deg2.MassTest.isDegreeRepresentativeSet`,
`isPartitionRepresentativeSet_ramified`, `isPartitionRepresentativeSet_unramified`,
`tsum_degree_two`, `tsum_ramified`, `tsum_unramified`, `sum_discWeight_eq_tsum`,
`sum_discWeight_ramified_eq_tsum` (before the separation: `Example15.existsUnique_algEquiv`,
`Example14.nonempty_algEquiv_U'`, `Example11.sigma_eq` and `GeneralMassFormula.QuadraticTest.*`).

| Theorem | reachable constants | forbidden reachable | constants of `RamifiedClassification`, `UnramifiedUniqueness`, `Classification`, `MassTest` | case modules reachable | bodies unavailable |
| --- | --- | --- | --- | --- | --- |
| `Q3Deg2.Completeness.existsUnique_algEquiv_of_mass` | 56407 | none | none | `Fields`, `Ramified`, `Unramified`, `Certificate`, `Weights`, `Completeness` | none |
| `Q3Deg2.Completeness.existsUnique_algEquiv_of_mass_ramified` | 56234 | none | none | `Fields`, `Ramified`, `Certificate`, `Weights`, `Completeness` | none |
| `Q3Deg2.Completeness.existsUnique_algEquiv_of_mass_unramified` | 56125 | none | none | `Fields`, `Unramified`, `Weights`, `Completeness` | none |
| `GeneralMassFormula.existsUnique_of_sum_eq_tsum` | 34124 | none | none | none | none |
| `GeneralMassFormula.existsUnique_of_sum_eq_degree` | 55244 | none | none | none | none |
| `GeneralMassFormula.existsUnique_of_sum_eq_partition` | 55205 | none | none | none | none |

The three general theorems reach no case module at all (their counts are unchanged from the
2026-10-07 audit: 34124, 55244, 55205). The three case theorems reach only the case modules that
supply the fields, their invariants, the Panayi certificate and the weights; the modules holding
the earlier classification (`RamifiedClassification`, `UnramifiedUniqueness`, `Classification`,
`MassTest`) are not imported by `Cases/Q3Deg2/Completeness.lean` and contribute no constant.

Sanity probes (reachable through proofs only): `GeneralMassFormula.ramificationIdx_mul_inertiaDeg`,
`PadicFields.AdicComplete.isLocalRing_of_isIdempotentElem` and
`PadicFields.AdicComplete.isPrecomplete_of_basis` (the completeness and locality lemmas behind the
degree formula, formerly `Example15`/`Example14`) are reachable from the five theorems that use
the general mass formula; `tsum_one_div_w_mul_q_pow_d_degree` from the two degree-2 theorems;
`Q3Deg2.Certificate.valid_certXSqAddSix` (the Panayi run) from the two theorems that separate
`K'` from `L'`; `Q3Deg2.Unramified.ramificationIdx_U'` from the two theorems that involve `U'`
together with `K'`, `L'` — all as expected. No constant without a readable body (other than
axioms) was encountered.

Import boundary (`lake env lean scripts/ImportBoundary.lean`, same date): the import closure of
the reusable roots `PadicFields` and `GeneralMassFormula` contains 10779 modules, of which 8 are
`PadicFields.*`, 13 are `GeneralMassFormula.*`, and none is a `Cases.*` module.

Why the first audit (2026-10-07, earlier) missed dependencies: it read bodies with
`ConstantInfo.value?`, which in Lean v4.34 returns `none` for theorems (only definitions have a
"value" for reduction), so the walk followed statements and definitions only. The script matches
on `ConstantInfo` directly and reads theorem proofs.
