# Part 2: mass of the totally ramified quadratic extensions of Q₃

## Overall goal and starting point

Show that K = Q₃(√−3) and L = Q₃(√−6) account for the entire mass of
the totally ramified quadratic extensions of Q₃, and deduce completeness
within this class.

Part 1 is complete for this pair. Their degree and invariants e = 2, f = 1
are certified, both intermediate-field models belong to `MassFormula.sigma`,
and `Example7.isEmpty_algEquiv_K_L` proves non-isomorphism of the original
quotient fields. The corresponding result for K′ and L′ is also available.

There are three quadratic Q₃-fields in the LMFDB search: our two totally
ramified fields and one unramified field with e = 1, f = 2. The imported
mass formula sums only over totally ramified fields. The unramified
partition will be handled after the current pair.

## Steps and status

| Step | Status | Goal |
| --- | --- | --- |
| 1 | COMPLETE | Specialize the imported formula and establish the expected mass and discriminant exponents. |
| 2 | COMPLETE | Prove that each candidate has exactly two Q₃-automorphisms. |
| 3 | **READY FOR REVIEW** | Evaluate the candidates' contributions and compare with the expected mass. |
| 4 | LATER | Combine distinctness, membership, and positivity to prove completeness in the totally ramified partition. |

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

The automorphism counts are proved; evaluating the candidate sum is now the
current step. Together with Part 1, equality of masses will exclude any further
class in Step 4: it would contribute a strictly positive additional weight.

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

## Step 3 — CURRENT: the candidate weights and their sum

### Mathematical goal

Let C = {K′, L′} be our finite candidate collection, with each field occurring
once. Both candidates belong to the totally ramified quadratic class, and
Part 1 proves that they are not isomorphic, hence are distinct.

For the two weights already used above, establish the individual values

\[
\widetilde m(K′)=\widetilde m(L′)=\frac12,\qquad
m(K′)=m(L′)=\frac16,
\]

and the finite sums

\[
\sum_{E\in C}\widetilde m(E)=1,\qquad
\sum_{E\in C}m(E)=\frac13.
\]

Here the weights are exactly

\[
\widetilde m(E)=\frac{1}{w(E)3^{c(E)}},\qquad
m(E)=\frac{1}{w(E)3^{d(E)}}.
\]

The arithmetic takes place in the nonnegative extended reals, as in the
imported theorem and `Example8`. These are evaluations of the mass-formula
weights at our actual fields, using the established invariants.

Compare the candidate sums with the independently proved totals in
`Example8`: for any full representative set R, its normalized sum is 1 and
its discriminant-weighted sum is 1/3. Thus each candidate sum equals the
corresponding total over R. This comparison keeps R abstract and does not
assume that C is a full representative set.

### Natural-language proof

1. The membership certificates for K′ and L′ allow the general results of
   Step 1 to give c = 0 and d = 1 for each field. Step 2 gives w = 2.
2. Substitute these values into the full weights. Each normalized weight is
   1/(2 · 3⁰) = 1/2, and each discriminant weight is 1/(2 · 3¹) = 1/6.
3. The candidates are distinct: equality of the intermediate fields would
   give a Q₃-algebra isomorphism, contradicting the existing non-isomorphism
   theorem. Both therefore occur separately in the finite sum over C.
4. The sums are 1/2 + 1/2 = 1 and 1/6 + 1/6 = 1/3. The expected-mass theorems
   in `Example8` give the same two values for any full representative set R.

This calculation is independent of the mass theorem: the theorem supplies
only the expected totals used in the final comparison. In particular, the
imported theorem is not applied with C as its representative set; proving
that C is exhaustive belongs to Step 4.

### Completion criterion

The individual weights and finite candidate sums are proved from the
existing invariants, with the candidates' distinctness and membership
justified. Their agreement with the corresponding `Example8` totals is
established without assuming completeness of C. The results pass Lean
checking without proof gaps.

This step ends with the mass comparison. The completeness argument and the
unramified quadratic field remain later work. Lean names and implementation
choices are left to Claude.

### Useful references

- The proved automorphism counts are `Example9.w_K'` and `Example9.w_L'`:
  [example9.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example9.lean:30).
- The general invariant calculations are `Example8.c_eq_zero` and
  `Example8.d_eq_one`; the base residue cardinality is `Example8.q_eq`:
  [example8.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example8.lean:28).
- The expected sums are `Example8.tsum_one_div_w_mul_three_pow_c` and
  `Example8.tsum_one_div_w_mul_three_pow_d`:
  [example8.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example8.lean:55).
- Class membership is `Example2.K'_mem_sigma` and `Example2.L'_mem_sigma`:
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:268).
- Non-isomorphism of the intermediate-field models is
  `Example7.isEmpty_algEquiv_K'_L'`:
  [example7.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example7.lean:47).
- `Finset.sum_pair` evaluates a sum over two distinct elements. It is the
  additive version of `Finset.prod_pair` in
  [Finset/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:85).

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
