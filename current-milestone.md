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
| 1 | **READY FOR REVIEW** | Specialize the imported formula and establish the expected mass and discriminant exponents. |
| 2 | LATER | Prove that each candidate has exactly two Q₃-automorphisms. |
| 3 | LATER | Evaluate the candidates' contributions and compare with the expected mass. |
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

The automorphism counts and this equality are later steps. Together with
Part 1, equality of masses will exclude any further class: it would
contribute a strictly positive additional weight.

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

## Step 1 — CURRENT: the expected mass

### Mathematical goal

Establish that Q₃ has residue field cardinality 3 and residue characteristic 3.
For every E in `MassFormula.sigma ℚ_[3] 2`, establish c(E) = 0 and d(E) = 1.
In particular these conclusions apply to `Example2.K'` and `Example2.L'`.

For any complete representative set R of this class, specialize the imported
theorem to obtain

\[
\sum_{E\in R}\frac{1}{w(E)3^{c(E)}}
=\sum_{E\in R}\frac{1}{w(E)}=1.
\]

The corresponding discriminant-weight sum is

\[
\sum_{E\in R}\frac{1}{w(E)3^{d(E)}}=\frac13.
\]

R remains an arbitrary complete representative set. Completeness of the
specific pair {K′, L′} is the conclusion of Step 4, not a premise here.

### Natural-language proof

1. The existing residue-field equivalence identifies the residue field of Q₃
   with ZMod 3. Its cardinality and characteristic are therefore both 3.
2. If E belongs to the degree-two totally ramified class, the imported tame
   criterion gives c(E) = 0 because 3 does not divide 2.
3. The imported discriminant bound gives 1 ≤ d(E). Combined with
   c(E) = d(E) + 1 − 2 = 0, this yields d(E) = 1. The bound justifies
   interpreting the natural-number subtraction in the definition of c.
4. Apply the imported mass formula to degree 2 and the abstract full
   representative set R. Replacing the residue cardinality by 3 gives the
   specialized formula; c(E) = 0 simplifies each normalized weight to 1/w(E).
5. Since d(E) = 1, each discriminant weight is one third of that normalized
   weight. Its sum is consequently 1/3.

### Completion criterion

The residue constants, the general c = 0 and d = 1 statements, and the
two versions of the expected total are proved without proof gaps.
The results apply to every full representative set of the specified class,
without assuming that our pair is exhaustive or assuming its automorphism
orders. This step requires no new field construction or explicit integral-basis
discriminant computation. Lean names and proof choices are left to Claude.

### Useful references

- `Example2.residueFieldEquiv` identifies the base residue field with ZMod p:
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:61).
  The same file has `K'_mem_sigma` and `L'_mem_sigma` at lines 268 and 271.
- The definitions of `sigma`, `d`, `c`, `w`, and `IsRepresentativeSet` are in
  [Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Defs.lean:81).
  In particular, `IsRepresentativeSet` includes exhaustiveness.
- The tame criterion is `MassFormula.c_eq_zero_iff`:
  [Tame.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Tame.lean:133).
- The discriminant lower bound is `MassFormula.sub_one_le_d`:
  [Discriminant.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Discriminant.lean:637).
- The representative-set mass formula is `MassFormula.tsum_one_div_w_mul_q_pow_c`:
  [Second.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Second.lean:81).
  It uses nonnegative extended reals and is already imported by the project.

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
