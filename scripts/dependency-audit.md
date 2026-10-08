# Dependency audit — completeness from matching mass (2026-10-07)

Produced by `lake env lean scripts/DependencyAudit.lean` (Lean v4.34.0, after `lake build`).
The script walks every constant reachable from the statement and the proof of each theorem,
transitively through theorem proofs, definitions, instances and auxiliary lemmas.

Forbidden results (checked for every audited theorem): `Example15.existsUnique_algEquiv`,
`Example14.nonempty_algEquiv_U'`, `Example11.sigma_eq`, and G6's
`QuadraticTest.isDegreeRepresentativeSet`, `isPartitionRepresentativeSet_ramified`,
`isPartitionRepresentativeSet_unramified`, `tsum_degree_two`, `tsum_ramified`,
`tsum_unramified`, `sum_discWeight_eq_tsum`, `sum_discWeight_ramified_eq_tsum`.

| Theorem | reachable constants | forbidden reachable | `Example11` | `Example14` (permitted) | `Example15` (permitted) | bodies unavailable |
| --- | --- | --- | --- | --- | --- | --- |
| `QuadraticTest.existsUnique_algEquiv_of_mass` | 56421 | none | none | `isPrecomplete_of_basis`, `mem_smul_top_iff_of_basis`, the `Finite (𝒪[ℚ₃] ⧸ 𝓂[ℚ₃])` instance | `isLocalRing_of_isIdempotentElem`, `isLocalRing_of_quotient`, `eq_zero_or_eq_one_of_isIdempotentElem`, `isUnit_of_isUnit_mk` | none |
| `QuadraticTest.existsUnique_algEquiv_of_mass_ramified` | 56230 | none | none | `isPrecomplete_of_basis`, `mem_smul_top_iff_of_basis` | the same four | none |
| `QuadraticTest.existsUnique_algEquiv_of_mass_unramified` | 56136 | none | none | as for `existsUnique_algEquiv_of_mass` | the same four | none |
| `existsUnique_of_sum_eq_tsum` | 34124 | none | none | none | none | none |
| `existsUnique_of_sum_eq_degree` | 55244 | none | none | `isPrecomplete_of_basis`, `mem_smul_top_iff_of_basis` | the same four | none |
| `existsUnique_of_sum_eq_partition` | 55205 | none | none | `isPrecomplete_of_basis`, `mem_smul_top_iff_of_basis` | the same four | none |

The permitted `Example14`/`Example15` constants are the base-independent completeness and
locality lemmas used by `GeneralMassFormula.DegreeFormula` (`isAdicComplete_I`,
`isLocalRing_quotient`, the instance `IsLocalRing (B E)`), reached through the degree formula
`ramificationIdx_mul_inertiaDeg` and G5's mass theorems. None of the classification results is
reachable, and no constant of `Example11` is.

Sanity probes (reachable through proofs only): `GeneralMassFormula.ramificationIdx_mul_inertiaDeg`,
`PadicFields.Example15.isLocalRing_of_isIdempotentElem`, `PadicFields.Example14.isPrecomplete_of_basis`
are reachable from the five theorems that use the general mass formula, and
`tsum_one_div_w_mul_q_pow_d_degree` from the two degree-2 theorems — as expected.

Why the first audit (2026-10-07, earlier) missed the permitted dependencies: it read bodies with
`ConstantInfo.value?`, which in Lean v4.34 returns `none` for theorems (only definitions have a
"value" for reduction), so the walk followed statements and definitions only and reported about
4000 constants per theorem. The script now matches on `ConstantInfo` directly and reads theorem
proofs; no constant without a readable body (other than axioms) was encountered.
