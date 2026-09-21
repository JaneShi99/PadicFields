# Part 1, milestone 1: the two quadratic fields

## Claim

The quotients K = Q₃[x]/(x² + 3) and L = Q₃[x]/(x² + 6) are fields,
and each has dimension 2 over Q₃.

## Natural-language proof

1. Work first over Z₃. Both polynomials are monic of degree 2.
2. Their non-leading coefficients are divisible by 3, while their constant
   coefficients, 3 and 6, are not divisible by 9.
3. Eisenstein therefore gives irreducibility over Z₃. Gauss's lemma transfers
   irreducibility to its fraction field Q₃.
4. A polynomial quotient by an irreducible polynomial over a field is a field.
5. The quotient has dimension equal to the polynomial degree, hence dimension 2.

## Lean implementation

File: `PadicFields/Examples/QuadraticThree/Fields.lean`.
Namespace: `PadicFields.Examples.QuadraticThree`.

- `integralPolynomial_eisenstein` proves the coefficient test for a constant
  integer a satisfying 3 ∣ a and 9 ∤ a.
- `definingPolynomial_irreducible` transfers that result to Q₃.
- `irreducible_three` and `irreducible_six` specialize it to our polynomials.
- `K` and `L` use mathlib's `AdjoinRoot` quotient construction, with field and
  finite-dimensional instances.
- `finrank_K` and `finrank_L` establish dimension 2.

The general Eisenstein, Gauss, quotient-field, and quotient-dimension results
are reused from mathlib. No dependency source was changed.

## Verification

The proof file passed Lean 4.34.0. A separate check verified field and
finite-dimensional instances for both quotients. The four final irreducibility
and degree theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorry` dependency. Independent review is recorded in `review.md`.

## Next milestone

Certify uniformizers, ramification index, and residue field degree. This first
milestone supplies the algebraic field extensions; it does not yet construct or
certify their valuations or residue fields.

Project integration: `lake build` passed. The algebraic proof is complete; see review.md for independent review status.
