# Part 1, milestones 4–7: Panayi certificates and non-isomorphism

## Overall goal and starting point

Certify the residue-branching argument showing that K = Q₃(√−3) and
L = Q₃(√−6) are not isomorphic over Q₃.

The first three milestones are complete: the fields are constructed, both have
e = 2 and f = 1, and differing e or f implies non-isomorphism. The remaining
argument treats this pair within its shared (e, f) partition.

## Steps and status

| Step | Roadmap milestone | Status | Goal |
| --- | --- | --- | --- |
| 1 | 4 | **READY FOR REVIEW** | Define finite certificates and their local correctness conditions. |
| 2 | 5 | PENDING | Construct the certificate for X² + 6 in K. |
| 3 | 6 | PENDING | Prove general tree soundness and apply it to the certificate. |
| 4 | 7 | PENDING | Justify integrality of candidate roots and deduce non-isomorphism. |

## Overall natural-language proof

A Q₃-isomorphism L → K would send √−6 to a root of H(X) = X² + 6.
That root belongs to the ring of integers O_K because H is monic over Z₃.

With π = √−3, the maximal ideal of O_K is (π) and its residue field is F₃.
Every integral element therefore has the form a + πy for some a in {0, 1, 2}
and y in O_K. Reduction of H gives X², so residues 1 and 2 are rejected.

At residue 0, the exact identity

H(πY) = π²(Y² − 2)

turns a hypothetical root into an integral root of Y² − 2. Its values at
residues 0, 1, 2 are respectively 1, 2, 2 in F₃. All branches are rejected.

The general proof follows this same reasoning by induction on a finite tree:
every integral root must enter a branch; rejection contradicts its residue,
while continuation produces a root at a smaller subtree. A valid certificate
therefore rules out every integral root. The isomorphism cannot exist.

## Step 1 — CURRENT: certificate definitions

### Mathematical goal

Describe finite certificates using the following mathematical data and local
conditions. The Lean representation is left to Fable.

- **Setting:** a commutative integral domain O, a nonzero element π, a finite
  residue field k, and a surjective reduction map O → k with kernel (π).
  A representative a_c in O is given for every c in k, reducing to c.
  In the intended application, O is a ring of integers and π is a uniformizer.
- **Node:** a polynomial H with coefficients in O, with one branch for every
  c in k. Every residue must be accounted for.
- **Rejection:** the branch at c has evidence that the reduction of H evaluated
  at c is nonzero.
- **Continuation:** the branch at c has a nonnegative integer m, a polynomial
  G with coefficients in O, and a child certificate for G, together with the
  exact polynomial identity H(a_c + πY) = π^m G(Y).
- **Finiteness:** the tree is finite, and all terminal branches have valid
  rejection evidence.

Node polynomials need not be monic. Normalization is certified by the displayed
identity; no choice of a maximal power of π is required for soundness. The
correctness conditions consist of these algebraic identities and residue
checks, without assuming that the node polynomial already has no roots.

### Natural-language justification

For any x in O, let c be its residue. Then x − a_c belongs to the kernel (π),
so x = a_c + πy for some y in O. This proves that the branches exhaust the
possible integral roots.

If H(x) = 0, its reduction is zero, so its branch cannot have valid rejection
evidence. In a continuing branch, substitution gives π^m G(y) = 0. Since O
is a domain and π is nonzero, G(y) = 0. These are the local facts needed for
the induction in Step 3.

### Completion criterion

The certificate definitions and their local correctness conditions are present
and pass Lean checking without proof gaps. They can express the tree described
above, and the later soundness statement is clear: a valid certificate for H
implies that H has no root in O.

The explicit example certificate belongs to Step 2; the general soundness proof
belongs to Step 3. Sage generation, JSON parsing, and general search termination
remain future work.

### Useful references

- Existing field data: `maximalIdealAbove_K'`, `residueEquiv_K'`, and
  `equiv_K` in
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean).
- Residue equality and divisibility: `Ideal.Quotient.eq_zero_iff_mem` in
  [Ideal/Quotient/Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Ideal/Quotient/Defs.lean:111)
  and `Ideal.mem_span_singleton` in
  [Ideal/Span.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Ideal/Span.lean:181).
- Evaluation under reduction and substitution: `Polynomial.eval_map_apply`
  and `Polynomial.eval_comp` in
  [Polynomial/Eval/Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/Polynomial/Eval/Defs.lean:580).

## Coordination

Fable implements only the CURRENT step, using the other steps as context.
On completion, Fable marks it READY FOR REVIEW and reports the changed files,
the mathematical definitions or statements added, and the Lean-check result.
If a missing prerequisite requires expanding the scope, Fable reports the issue
for discussion.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its details
prepared before implementation.
