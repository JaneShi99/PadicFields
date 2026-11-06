import Cases.Q3Deg2

/-!
# `Cases`: the case-specific classifications

One directory `Cases/<Case>/` per classification problem `(p, n)`, each consuming the reusable
libraries `PadicFields` and `GeneralMassFormula` and supplying only its own polynomials, fields,
residue data, certificates, invariant values and weights. The dependency direction is
`Cases → PadicFields, GeneralMassFormula → MassFormula, Mathlib`; no reusable module imports a case
(`scripts/ImportBoundary.lean`).

* `Cases.Q3Deg2`: the quadratic extensions of `ℚ₃`, classified from the mass `5/6`.
-/
