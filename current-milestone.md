# Part 1, milestone 2: ramification index and residue field degree

## Starting point: reviewed milestone 1

Claude's implementation is in `PadicFields/example1.lean`, namespace
`PadicFields.Example1`. GPT reviewed the source and checked it with Lean 4.34.0:

- `isEisensteinAt_X_sq_add_C` and `irreducible_X_sq_add_C` prove the general
  Eisenstein argument, specialized by `irreducible_three` and `irreducible_six`.
- `K` and `L` are the intended quotient fields, with finite-dimensional instances.
- `finrank_K` and `finrank_L` prove degree 2 over Q₃.
- All six named theorems use only `propext`, `Classical.choice`, and `Quot.sound`;
  no `sorry` dependency was found. No correctness issue was identified.

This establishes the algebraic field extensions. Their rings of integers,
maximal ideals, and residue-field identifications remain to be certified.

## Goal

For the existing fields K = Q₃[x]/(x² + 3) and L = Q₃[x]/(x² + 6), prove

- e(K/Q₃) = e(L/Q₃) = 2;
- f(K/Q₃) = f(L/Q₃) = 1.

Use the ramification index of the prime above (3), and define f as the dimension
of the residue-field extension. Also retain usable identifications of each
residue field with F₃ for the later Panayi branches.

## Natural-language proof

Let α and β be the images of x in K and L. Their defining relations are
α² = −3 and β² = −6. Both polynomials are Eisenstein, so their roots are
uniformizers and generate the respective rings of integers over Z₃.
Consequently the maximal ideals are (α) and (β).

The relations give (3)O_K = (α)² and (3)O_L = (β)²; in the second case, 2 is a
unit in Z₃. Thus both ramification indices are 2.

Reducing the integral generators to zero identifies O_K/(α) and O_L/(β)
with Z₃/(3) = F₃, compatibly with the base residue map. Hence both residue
field degrees are 1. Reduction here is modulo α or β in the extension,
not modulo 3 in its ring of integers.
