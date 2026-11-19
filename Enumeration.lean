import Enumeration.Checker
import Enumeration.Valuation
import Enumeration.Semantics
import Enumeration.Spec
import Enumeration.Poly
import Enumeration.Soundness
import Enumeration.Fields
import Enumeration.Discriminant
import Enumeration.Complete
import Enumeration.Cases.Q2E2
import Enumeration.Cases.Q2E4
import Enumeration.Cases.Q3E2
import Enumeration.Cases.Q3E3
import Enumeration.Cases.Q5E5

/-!
# Enumeration

Exploratory library (started 2026-11-18, kept apart from the reviewed libraries; not a default
Lake target, build it with `lake build Enumeration`). Its aim is to verify the completeness of the
LMFDB's lists of `p`-adic fields without one certificate per pair of fields.

For an Eisenstein polynomial `φ` over `ℚ_p` with root `π`, the checker walks the tree of the
uniformizers `δ π`, `π' + γ π' ^ (m + 1)`, … of `ℚ_p(π)` and keeps, at each node, the polynomials
of a given list that can still have a root there. One run per field bounds the number of roots in
that field of every listed polynomial: this gives pairwise non-isomorphism and an upper bound for
the number of automorphisms, and with the mass formula of `GeneralMassFormula` it gives
completeness. The mathematical input is one lemma (Krasner; Monge; Proposition 6.6 (1) of
Guàrdia–Jones–Keating–Pauli–Roberts–Roe, *Distinguished defining polynomials for extensions of
p-adic fields*, ANTS XVII), `Enumeration.le_coeff_sub_of_root`.

## Modules

* `Enumeration.Checker`: the computation (natural numbers and lists only, kernel-evaluable).
* `Enumeration.Valuation`: valuations of power-basis expansions in a ramified extension of
  discrete valuation rings (the lemma above, the level bound, roots of Eisenstein polynomials).
* `Enumeration.Semantics`: the checker's arithmetic computes in `B / p ^ c B`.
* `Enumeration.Spec`: what the checker's bookkeeping (valuations, binomials, level bound) computes.
* `Enumeration.Poly`: coefficient lists as polynomials; `vp` as the valuation.
* `Enumeration.Soundness`: `checkTarget_sound`, the soundness of the check of one field, in the
  abstract setting `Enumeration.Setting`.
* `Enumeration.Fields`: the rings of integers of the fields `ℚ_[p]⟮x⟯` are instances of that
  setting; `class_sound`, the checker's verdict on a class of totally ramified fields.
* `Enumeration.Discriminant`: `d_le_discExp`, the discriminant exponent of a listed field.
* `Enumeration.Complete`: `complete`, `complete_sigma`: a list accepted by the checker represents
  every totally ramified extension of `ℚ_[p]` of degree `e` exactly once.
* `Enumeration.Cases.QpEe`: the totally ramified extensions of degree `e` of `ℚ_p` of the LMFDB,
  with `sound` and `complete`; the kernel's computation is in `Enumeration.Cases.QpEe.Check`.
  Present: `Q2E2` (6 fields), `Q2E4` (48), `Q3E2` (2), `Q3E3` (9), `Q5E5` (25). The files are
  generated from the LMFDB by `Enumeration/tools/gen_case.py`.

## Status (2026-11-18): IN PROGRESS

Proved, without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only: if a
list of Eisenstein polynomials of degree `e` over `ℚ_[p]` passes the checker, then every totally
ramified extension of `ℚ_[p]` of degree `e` is isomorphic to the field of exactly one listed
polynomial (`complete_sigma`); the five instances above.

Remaining obligations, in order:

1. Residue degree `f > 1`: Eisenstein polynomials over the unramified extension of degree `f`
   (coefficients in `ℤ[t] / (ν)`), the twists by Frobenius, and the bridge through the unramified
   subfield of `GeneralMassFormula`. The unramified fields (`e = 1`).
2. A degree: all the classes `(e, f)` with `e f = n` together, for `(p, n) = (2, 4)` first; then
   milestone text for the roadmap, for the user and the reviewer.
3. The LMFDB's absolute polynomials (column `coeffs`): one root certificate per field.
4. Scale. Measured kernel times: `0.6` s per field for `Q2E4`, `1.9` s per field for `Q5E5`, and
   about `2` GB of memory per `decide`, so the checks are cut into pieces
   (`checkTargets_append`). Not done: the pruning of children by the second part of Proposition
   6.6, packed arithmetic, string-encoded data. The three largest cases, `(2, 16)`, `(2, 20)` and
   `(3, 18)`, are to be discussed with the user before any other trust base is used.
-/
