import PadicFields.Qp
import PadicFields.Eisenstein
import PadicFields.Invariants
import PadicFields.AdicComplete
import PadicFields.Quadratic
import PadicFields.Panayi.Certificate
import PadicFields.Panayi.Soundness

/-!
# `PadicFields`: reusable local-field theory for classifying extensions of `ℚ_p`

Root module of the reusable library. It contains no case-specific objects: nothing here depends on
a particular prime, degree or defining polynomial, and no module of this library imports the
`Cases` library.

* `PadicFields.Qp`: `ℤ_[p]` is the valuation ring of `ℚ_[p]`, `𝓂 = (p)`, the residue field is
  `𝔽_p`, `q ℚ_[p] = p`.
* `PadicFields.Eisenstein`: the Eisenstein quadratics `X² + a` and the fields `ℚ_[p]⟮x⟯` they
  generate, with their invariants `e = 2`, `f = 1`, uniformizer and residue field.
* `PadicFields.Invariants`: `e` and `f` are `K`-isomorphism invariants of subextensions of the
  separable closure; different invariants exclude an isomorphism.
* `PadicFields.AdicComplete`: completeness and locality of rings of integers, Hensel lifts.
* `PadicFields.Quadratic`: a separable quadratic extension has two automorphisms.
* `PadicFields.Panayi`: residue-branching certificates (`Certificate`) and their soundness
  (`Soundness`): a valid certificate shows that a polynomial has no integral root.

The general mass formula and completeness from matching mass are the second reusable library,
`GeneralMassFormula`, which builds on this one. The case `(p, n) = (3, 2)` is `Cases.Q3Deg2`.
-/
