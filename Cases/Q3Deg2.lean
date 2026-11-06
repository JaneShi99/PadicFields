import Cases.Q3Deg2.Fields
import Cases.Q3Deg2.Ramified
import Cases.Q3Deg2.Unramified
import Cases.Q3Deg2.Certificate
import Cases.Q3Deg2.Weights
import Cases.Q3Deg2.Completeness
import Cases.Q3Deg2.RamifiedClassification
import Cases.Q3Deg2.UnramifiedUniqueness
import Cases.Q3Deg2.Classification
import Cases.Q3Deg2.MassTest

/-!
# The case `(p, n) = (3, 2)`: the quadratic extensions of `ℚ₃`

Root module of the case. Namespace `Q3Deg2`; the fields live directly in it, each other file in
its own sub-namespace named after the file. The case consumes the reusable libraries
`PadicFields` and `GeneralMassFormula` and supplies only the concrete objects and facts below.

**The classification from the mass** (the route of `roadmap.md`):

* `Fields` (namespace `Q3Deg2`): the polynomials `X² + 3`, `X² + 6`, `X² + 2X + 2` and their
  irreducibility; the quotient fields `K`, `L`, `U`; chosen roots in the separable closure; the
  subfields `K'`, `L'`, `U'`; their degrees; `equiv_K`, `equiv_L`, `equiv_U`.
* `Ramified` (`Q3Deg2.Ramified`): `e = 2`, `f = 1`, uniformizers, residue fields `𝔽₃` and
  membership in `sigma ℚ_[3] 2` for `K'`, `L'`, all read off from `PadicFields.Eisenstein`.
* `Unramified` (`Q3Deg2.Unramified`): the residue field `𝔽₉` of `U'`, `e = 1`, `f = 2`;
  `U' ≇ K'`, `U' ≇ L'`; `K' ≠ U'`, `L' ≠ U'`.
* `Certificate` (`Q3Deg2.Certificate`): the Panayi tree for `X² + 6`, the residue data of
  `integers K'`, its validity; `X² + 6` has no root in `K'`; `K' ≇ L'`; `K' ≠ L'`.
* `Weights` (`Q3Deg2.Weights`): `q = 3`; `c = 0` and `d = 1` on the ramified class; `w = 2` for
  all three; `d U' = 0`; the weights `1/6, 1/6, 1/2`; partition memberships; the sums `1/3` and
  `5/6`; the degree-`2` mass `5/6`.
* `Completeness` (`Q3Deg2.Completeness`): **`existsUnique_algEquiv_of_mass`**, every quadratic
  extension of `ℚ₃` is isomorphic to exactly one of `K'`, `L'`, `U'`, from the general criterion;
  and the partition versions from `1/3` and `1/2`.

**The earlier results**, preserved (the mass route does not depend on them):

* `RamifiedClassification` (`Q3Deg2.RamifiedClassification`): the expected mass `1` and `1/3`
  over any representative set of `sigma ℚ_[3] 2`, the comparison with the candidates, and
  `sigma ℚ_[3] 2 = {K', L'}` from MassFormula's first formula.
* `UnramifiedUniqueness` (`Q3Deg2.UnramifiedUniqueness`): `nonempty_algEquiv_U'`, a quadratic
  extension with `f = 2` is isomorphic to `U'` (Hensel lift of `√−1`).
* `Classification` (`Q3Deg2.Classification`): `(e, f) = (2, 1)` or `(1, 2)`, and
  `existsUnique_algEquiv` by combining the two partitions.
* `MassTest` (`Q3Deg2.MassTest`): G6, `{K', L'}`, `{U'}`, `{K', L', U'}` are representative
  sets, the general totals `1/3`, `1/2`, `5/6`, and their agreement with the certified weights.

`scripts/DependencyAudit.lean` checks that the three theorems of `Completeness` reach none of the
earlier classification results through their proofs; `scripts/ImportBoundary.lean` checks that
the reusable libraries import nothing from `Cases`.
-/
