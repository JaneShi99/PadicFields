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
| 3 | COMPLETE | Evaluate the candidates' contributions and compare with the expected mass. |
| 4 | **READY FOR REVIEW** | Combine distinctness, membership, and positivity to prove completeness in the totally ramified partition. |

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

The automorphism counts and candidate sums are proved. The current step is
to establish completeness: any additional field would contribute a positive
weight beyond the total allowed by the mass formula.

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

## Step 4 — CURRENT: completeness of the totally ramified partition

### Mathematical goal

Let Σ = `MassFormula.sigma ℚ_[3] 2` and C = {K′, L′}, with K′ and L′ the
existing `Example2` intermediate fields. Prove that C is a complete set of
representatives: every E in Σ is Q₃-isomorphic to exactly one member of C.

The formal endpoint is `MassFormula.IsRepresentativeSet 2 C`. Uniqueness
concerns the representative field, not the isomorphism: each field has two
automorphisms.

For this example, there is a short proof of the stronger statement

\[
\Sigma=\{K′,L′\}
\]

as sets of intermediate fields of the fixed separable closure. Together
with the existing non-isomorphism result, it gives the representative-set
claim and finishes completeness for the totally ramified quadratic class.

### Natural-language proof

The imported code also proves the first form of the mass formula, which
sums over the embedded fields themselves and has no representative-set
hypothesis:

\[
\sum_{E\in\Sigma}\frac{1}{3^{c(E)}}=2.
\]

This is a convenient way to make the completeness argument unconditional.
Its weights and total differ from the representative-set formula already
used: for these quadratics they are 1 and 2, whereas the normalized weights
per isomorphism class are 1/2 and total 1. The automorphism count 2 explains
the relation between the two forms.

1. **Every term is 1.** Step 1 proves c(E) = 0 for every E in Σ, so the first
   formula simplifies to a sum of ones equal to 2.
2. **Our pair already contributes 2.** The membership certificates place
   K′ and L′ in Σ, and `Example10.K'_ne_L'` makes them distinct. Each has
   weight 1 in this version of the formula.
3. **A third field is impossible.** If some E in Σ were different from
   both, the finite partial sum over {K′, L′, E} would be 3. A finite partial
   sum of nonnegative terms cannot exceed the full sum, so this would imply
   3 ≤ 2. Therefore every E in Σ equals K′ or L′, and Σ = C.
4. **Pass to isomorphism classes.** Equality supplies an isomorphism to a
   member of C. If E were isomorphic to both candidates, composing one
   isomorphism with the inverse of the other would give an isomorphism
   between K′ and L′, contradicting Part 1. Thus the representative is unique.

The partial-sum argument works directly with nonnegative extended reals;
finiteness of Σ is not needed in advance. In particular, no representative
set containing the candidates has to be assumed or constructed before the
mass argument. Once completeness is established, C satisfies the hypothesis
of the representative-set formula used in Steps 1–3.

### Completion criterion

There is an unconditional proof that C is a complete representative set for
`MassFormula.sigma ℚ_[3] 2`, with existence and uniqueness of its representative
for every member of that class. The stronger embedded-field classification
above is a short route to this conclusion.

The proof uses the imported mass formula, the established c = 0 result,
class membership, and non-isomorphism. It does not assume completeness,
an independently chosen full representative set, or the LMFDB field count.
The results pass Lean checking without proof gaps.

This completes Part 2 for the totally ramified quadratic partition, joining
Part 1's distinctness with the mass calculation. Constructing the unramified
quadratic field and proving completeness for all quadratic extensions remain
later work. Lean names and implementation choices are left to Claude.

### Useful references

- `MassFormula.tsum_one_div_q_pow_c` is the first mass formula. Its index
  type is `sigma K n`, and its total is n:
  [First.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/First.lean:2687).
  This theorem is already imported by the project.
- `Example8.c_eq_zero` applies to every member of Σ, and `Example8.q_eq`
  identifies the base residue cardinality:
  [example8.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example8.lean:28).
- `ENNReal.sum_le_tsum` bounds any finite partial sum by the full sum:
  [InfiniteSum/ENNReal.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean:119).
  `ENNReal.tsum_set_one` in the same file at line 636 also expresses a sum
  of ones as the extended cardinality of its indexing set.
- The two membership certificates are `Example2.K'_mem_sigma` and
  `Example2.L'_mem_sigma`:
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:268).
  Distinctness is `Example10.K'_ne_L'`:
  [example10.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example10.lean:28).
- `Example7.isEmpty_algEquiv_K'_L'` excludes two representatives for the
  same class:
  [example7.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example7.lean:47).
- `MassFormula.IsRepresentativeSet` spells out membership and unique
  representation:
  [Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Defs.lean:122).

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
