# Part 2: mass and completeness for quadratic extensions of Q₃

## Overall goal and starting point

The totally ramified quadratic partition is complete: K = Q₃(√−3) and
L = Q₃(√−6) account for its entire mass, and `Example11` proves they are
its only representatives. The next goal is to extend the example to all
quadratic extensions of Q₃ by adding the unramified field.

Part 1 is complete for this pair. Their degree and invariants e = 2, f = 1
are certified, both intermediate-field models belong to `MassFormula.sigma`,
and `Example7.isEmpty_algEquiv_K_L` proves non-isomorphism of the original
quotient fields. The corresponding result for K′ and L′ is also available.

There are three quadratic Q₃-fields in the LMFDB search: our two totally
ramified fields and one unramified field with e = 1, f = 2. The imported
mass formula sums only over totally ramified fields. We now construct
the unramified candidate; certifying its invariants and uniqueness follows
in separate steps.

## Steps and status

| Step | Status | Goal |
| --- | --- | --- |
| 1 | COMPLETE | Specialize the imported formula and establish the expected mass and discriminant exponents. |
| 2 | COMPLETE | Prove that each candidate has exactly two Q₃-automorphisms. |
| 3 | COMPLETE | Evaluate the candidates' contributions and compare with the expected mass. |
| 4 | COMPLETE | Prove completeness in the totally ramified quadratic partition. |
| 5 | **CURRENT** | Construct the candidate defined by X² + 2X + 2 and prove that its degree is two. |
| 6 | LATER | Certify its invariants e = 1, f = 2, and distinguish it from the ramified pair. |
| 7 | LATER | Prove uniqueness in the unramified partition and combine both partitions to classify all quadratic extensions. |
| 8 | LATER | Certify the unramified candidate’s d = 0 and w = 2, then establish the full discriminant mass 5/6. |

## The two calculations, in natural language

Write d(E) for the discriminant exponent and w(E) for the number of
Q₃-automorphisms. For totally ramified degree-two fields, the imported
exponent is c(E) = d(E) − 1. Its weight is

\[
\widetilde m(E)=\frac{1}{w(E)3^{c(E)}}.
\]

**Expected total, independently of our list.** The imported representative-set
formula says that the sum of these weights over all totally ramified
quadratic isomorphism classes is 1. It does not require identifying those
classes with our candidates first.

**Our contribution, independently of the total.** Each candidate is tame,
because 3 does not divide 2, so d = 1 and c = 0. Its only automorphisms are
identity and conjugation, so w = 2. Hence the candidate sum is

\[
\frac{1}{2\cdot3^0}+\frac{1}{2\cdot3^0}=1.
\]

The automorphism counts, candidate sums, and completeness of this partition
are proved. Step 4 below records the completed argument; Step 5 starts the
unramified candidate.

### How the third field fits the full calculation

For a common weight valid across both partitions, use the discriminant weight

\[
m(E)=\frac{1}{w(E)3^{d(E)}}.
\]

For our totally ramified quadratics, this is one third of the imported
normalized weight. Thus the formula predicts total discriminant mass 1/3
for that partition. Separately, the unique unramified quadratic extension
has d = 0 and w = 2, giving mass 1/2. Every quadratic extension has ef = 2,
so these are the only two partitions. The expected mass of all quadratic
fields is therefore 1/3 + 1/2 = 5/6.

The three explicit fields give the same answer:

| Defining polynomial | (e, f) | Polynomial discriminant | d | w | Discriminant weight |
| --- | --- | --- | --- | --- | --- |
| X² + 3 | (2, 1) | −12 | 1 | 2 | 1/6 |
| X² + 6 | (2, 1) | −24 | 1 | 2 | 1/6 |
| X² + 2X + 2 | (1, 2) | −4 | 0 | 2 | 1/2 |

These polynomials give integral power bases locally: the first two are
Eisenstein, and the third has irreducible reduction modulo 3. Thus their
polynomial discriminants give the field discriminant exponents shown.
The explicit sum is 1/6 + 1/6 + 1/2 = 5/6.

This full calculation is context for later work. It uses uniqueness of the
unramified extension in addition to the imported mass formula. Also, the
LMFDB's discriminant exponent called c is our d; it is not the imported
normalized c. The normalized c = d − 1 identity is used only in the
totally ramified degree-two class.

## Step 1 — COMPLETE: the expected mass

The reviewed implementation is in
[example8.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example8.lean).
It proves:

- `Example8.q_eq` and `Example8.ringChar_residueField`: the base residue
  cardinality and characteristic are both 3.
- `Example8.c_eq_zero` and `Example8.d_eq_one`: every member of
  `MassFormula.sigma ℚ_[3] 2` has c = 0 and d = 1. These apply to K′ and L′
  through their existing membership theorems.
- `Example8.tsum_one_div_w_mul_three_pow_c` and `Example8.tsum_one_div_w`:
  the normalized mass over any complete representative set is 1.
- `Example8.tsum_one_div_w_mul_three_pow_d`: the corresponding
  discriminant-weighted mass is 1/3.

The proof of d = 1 includes the lower bound d ≥ 1, so the natural-number
subtraction in c is handled correctly. The representative set remains
abstract: completeness of {K′, L′} and their automorphism counts are not
assumed. The user's successful Lean check is accepted; this review concerns
the statements and mathematical argument.

## Step 2 — COMPLETE: the automorphism counts

The reviewed implementation in
[example9.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example9.lean:22)
proves `Example9.natCard_algEquiv_eq_two`: any separable quadratic field
extension has exactly two base-field automorphisms. It obtains finite
dimensionality from degree 2, uses the quadratic Galois instance, and applies
`IsGalois.card_aut_eq_finrank`.

`Example9.w_K'` and `Example9.w_L'` specialize this result to our two
intermediate-field models. Their degree comes from the existing membership
certificates; separability is available because they lie in the separable
closure. No ramification condition is needed by the general counting lemma.
The review found no substantive issues, and the user's successful Lean check
is accepted.

## Step 3 — COMPLETE: the candidate weights and their sum

The reviewed implementation in
[example10.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example10.lean)
proves:

- `Example10.K'_ne_L'`: the intermediate-field models are distinct, using
  the existing non-isomorphism theorem.
- `Example10.weight_K'`, `weight_L'`, `discWeight_K'`, and `discWeight_L'`:
  the individual normalized weights are 1/2 and the discriminant weights
  are 1/6.
- `Example10.sum_weight` and `sum_discWeight`: the finite candidate sums
  are 1 and 1/3, using distinctness to count both fields once.
- `Example10.sum_weight_eq_tsum` and `sum_discWeight_eq_tsum`: these agree
  with the totals over any abstract complete representative set.

The candidate calculation uses only the certified invariants. The mass
formula enters only in the final comparison, with its representative-set
hypothesis explicit. No completeness assumption about the candidates has
been introduced. The review found no substantive issues, and the user's
successful Lean check is accepted.

## Step 4 — COMPLETE: completeness of the totally ramified partition

The reviewed implementation in
[example11.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example11.lean)
proves:

- `Example11.tsum_one`: the first mass formula becomes a sum of ones equal
  to 2 over `MassFormula.sigma ℚ_[3] 2`.
- `Example11.encard_sigma`: this set has extended cardinality 2.
- `Example11.sigma_eq`: as embedded intermediate fields, its members are
  exactly K′ and L′.
- `Example11.isRepresentativeSet`: {K′, L′} is a complete set of
  representatives for the totally ramified quadratic isomorphism classes.

The proof is short: every field in this class has c = 0, so each contributes
1 to the first mass formula, whose total is 2. Our two distinct fields
belong to the class; equality of cardinalities proves that they exhaust it.
Non-isomorphism then gives uniqueness of the representative. This counts
representative fields, not isomorphisms between them.

The argument assumes neither completeness nor the LMFDB count. It uses the
first mass formula over embedded fields, with total 2; the representative-set
formula still has normalized total 1. The review found no substantive issues,
and the user's successful Lean check is accepted. This completes the
ramified partition.

## Step 5 — CURRENT: construct the unramified quadratic candidate

### Mathematical goal

Let g(X) = X² + 2X + 2. Establish the third candidate in the same framework
as the first pair:

- g is irreducible over Q₃, so U = Q₃[X]/(g) is a field of degree two.
- For a root α in the fixed separable closure, U′ = Q₃(α) is an intermediate
  field of degree two, with a Q₃-algebra equivalence U ≃ U′.
- The defining root relation and minimal polynomial are available, and α
  is integral over the base valuation ring 𝒪[Q₃].

U and U′ are descriptive names; Lean names and implementation choices are
left to Claude. The target here is the field construction and degree. The
claim that its invariants are e = 1, f = 2 belongs to Step 6.

### Natural-language proof

1. Reduce g modulo 3. At all possible residues,
   \[
   \bar g(0)=2,\qquad \bar g(1)=2,\qquad \bar g(2)=1.
   \]
   None is zero. A quadratic over a field is irreducible precisely when
   it has no root, so the reduction is irreducible over 𝔽₃.
2. g is monic with coefficients in ℤ₃. Irreducibility of its reduction
   implies irreducibility over ℤ₃; Gauss's lemma then gives irreducibility
   over its fraction field Q₃.
3. g is irreducible and Q₃ has characteristic zero, so g is separable. It
   therefore has a root
   α in the separable closure. Since g is monic and irreducible, it is the
   minimal polynomial of α. Hence [Q₃(α) : Q₃] = deg(g) = 2.
4. Evaluation at α identifies Q₃[X]/(g) with Q₃(α). Finally, α satisfies
   the same monic polynomial with coefficients in 𝒪[Q₃], which proves
   integrality over that ring.

The reusable mathematics is reduction of a monic polynomial followed by
Gauss's lemma and the standard construction of a simple extension. The
three residue evaluations are specific to this example.

### Completion criterion

Both models of the candidate are established and identified, their degree
is proved to be two, and the defining root relation, minimal polynomial,
and integrality are certified without proof gaps. No ramification,
uniqueness, or discriminant calculation is required for this step.

### Useful references

- The existing quotient-field construction and use of Gauss's lemma are
  in [example1.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example1.lean:46).
  The root in the separable closure and the equivalence with the quotient
  are illustrated in
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:209).
- `PadicInt.toZMod` is the reduction homomorphism ℤ₃ → 𝔽₃:
  [RingHoms.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/NumberTheory/Padics/RingHoms.lean:300).
  `Polynomial.irreducible_of_degree_le_three_of_not_isRoot` gives the
  small-degree irreducibility criterion:
  [SpecificDegree.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/Polynomial/SpecificDegree.lean:58).
- `Polynomial.Monic.irreducible_of_irreducible_map` lifts irreducibility
  from the residue field:
  [Eval/Irreducible.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/Polynomial/Eval/Irreducible.lean:42).
  `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` passes
  from an integrally closed domain to its fraction field:
  [GaussLemma.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Polynomial/GaussLemma.lean:149).
- `IsSepClosed.exists_aeval_eq_zero` supplies a root of a nonconstant
  separable polynomial:
  [IsSepClosed.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/IsSepClosed.lean:169).
- `IntermediateField.adjoinRootEquivAdjoin` identifies the quotient by a
  minimal polynomial with the generated intermediate field:
  [Adjoin/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean:417).
  `IntermediateField.adjoin.finrank` in the same file at line 489 gives
  its degree. The existing `Example2.minpoly_eq_of_field` illustrates the
  monic irreducible minimal-polynomial argument.

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
