# PadicFields

Lean and mathlib: **4.34.0**.

MassFormula requires a local compatibility patch for this version. See
[dependency notes](dependency-notes.md) for setup, validation, and restoring
the patch on a fresh checkout.

## Layout

Three Lake libraries, with the dependency direction
`Cases → PadicFields, GeneralMassFormula → MassFormula, Mathlib`:

| Library | Root | Contents |
| --- | --- | --- |
| `PadicFields` (reusable) | `PadicFields.lean` | `Qp` (`ℤ_[p] = 𝒪[ℚ_[p]]`, residue field `𝔽_p`, `q = p`), `Eisenstein` (`X² + a` and the fields `ℚ_[p]⟮x⟯`: `e = 2`, `f = 1`), `Invariants` (`e`, `f` are isomorphism invariants), `AdicComplete` (completeness, Hensel lifts, locality), `Quadratic` (`w = 2`), `Panayi/Certificate` and `Panayi/Soundness` (residue-branching certificates and their soundness) |
| `GeneralMassFormula` (reusable) | `GeneralMassFormula.lean` | the `(e, f)` partition mass `1 / (f q^{f(e−1)})`, the degree-`n` mass `∑_{f ∣ n} 1 / (f q^{n−f})`, and completeness from matching mass; see `GeneralMassFormula/README.md` |
| `Cases` (case-specific) | `Cases.lean` | one directory per case; `Cases/Q3Deg2/` is `(p, n) = (3, 2)`, the quadratic extensions of `ℚ₃`, with the classification from the mass `5/6` in `Cases/Q3Deg2/Completeness.lean` (map in `Cases/Q3Deg2.lean`) |

No reusable module imports a case module. Checks, run from the project root after `lake build`:

```bash
lake env lean scripts/ImportBoundary.lean   # the reusable roots reach no `Cases` module
lake env lean scripts/DependencyAudit.lean  # the mass-route theorems avoid the earlier classification
```
