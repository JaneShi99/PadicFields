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
| 1 | 4 | COMPLETE | Define finite certificates and their local correctness conditions. |
| 2 | 5 | COMPLETE | Certify the existing tree for X² + 6 in K. |
| 3 | 6 | **READY FOR REVIEW** | Prove general tree soundness and apply it to the certificate. |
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

## Step 1 — COMPLETE: certificate definitions

The reviewed definitions are in `PadicFields.Panayi` in
[example4.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example4.lean).
They provide `ResidueData`, the exhaustive-branching lemma
`exists_eq_rep_add_mul`, the tree `Cert`, its local validity predicate
`Cert.Valid`, and the example tree shape `certXSqAddSix`.

The generic tree allows arbitrary residue types; the finiteness claim here
applies to the chosen residue field `ZMod 3`.

## Step 2 — COMPLETE: certify the quadratic example

The reviewed implementation in
[example5.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example5.lean)
provides the concrete ring `Example5.OK`, its residue data `Example5.resData`,
and the theorem `Example5.valid_certXSqAddSix`. It certifies every local
condition of the existing tree, including the normalization identity and all
rejections over `ZMod 3`.

## Step 3 — CURRENT: tree soundness and its application

### Mathematical goal

For any commutative integral domain O, commutative residue ring k, residue
data D, and certificate t, prove:

If `Panayi.Cert.Valid D t`, then `t.poly.eval x ≠ 0` for every x in O.

The statement is general in the polynomial, its degree, the coefficient ring,
and the residue ring. The domain assumption ensures cancellation of the
nonzero normalization factor. Induction on the existing certificate structure
is enough; the argument does not require a separate bound on tree depth or a
search-termination theorem.

Then apply this result to `Example5.resData` and the already certified tree
`Panayi.certXSqAddSix Example5.OK`, obtaining:

For every x in `Example5.OK`, x² + 6 ≠ 0.

This is a no-root statement in the ring of integers. Passing to all elements
of the field and deducing non-isomorphism remain Step 4.

### Natural-language proof

Induct on the certificate, proving that validity implies absence of roots
for every element of O.

1. **Bare rejection.** A standalone `reject` is never valid, so this case
   contradicts the validity hypothesis.

2. **A node.** Suppose the node polynomial H has a root x in O. Let c = ρ(x).
   The residue-data lemma gives x = rep(c) + πy for some y in O. Consider
   the child at this residue.

3. **Rejected child.** Validity says that the reduction of H evaluated at c
   is nonzero. But evaluation commutes with reduction, so this value equals
   ρ(H(x)) = ρ(0) = 0, a contradiction.

4. **Continuing child.** Validity provides a child polynomial G, a valid child
   certificate, and the identity

   H(rep(c) + πY) = π^m G(Y).

   Evaluating at y gives 0 = π^m G(y). Since π ≠ 0 and O is a domain,
   π^m ≠ 0, so G(y) = 0. The induction hypothesis for the valid child rules
   out that root, giving a contradiction.

Every possible child leads to a contradiction, so H has no root in O.
This proves the general theorem.

For the example, `Example5.valid_certXSqAddSix` supplies its validity
hypothesis. The tree's root polynomial is X² + 6, so the conclusion is
x² + 6 ≠ 0 for every x in `Example5.OK`. The residue calculations from
Step 2 are already contained in the validity proof.

### Completion criterion

There is a general soundness theorem for the existing `Cert.Valid` definition,
and a concrete corollary excluding roots of X² + 6 in `Example5.OK` obtained
from that theorem and the existing validity proof. Both pass Lean checking
without proof gaps.

The general theorem is independent of the quadratic example and can be reused
for later certificates. The existing definitions and mathematical claims
retain their meaning. Refactoring, certificate generation, and Step 4 remain
outside this step. Lean names and implementation choices are left to Claude.

### Useful references

- In
  [example4.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example4.lean:58),
  `ResidueData.exists_eq_rep_add_mul` gives the exhaustive residue decomposition.
  `Cert.not_valid_reject`, `Cert.Valid.map_eval_ne_zero`,
  `Cert.Valid.comp_eq`, and `Cert.Valid.child` expose the local facts.
- `Polynomial.eval_map_apply`, `Polynomial.eval_comp`, and
  `Polynomial.eval_C_mul` in
  [Polynomial/Eval/Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/Polynomial/Eval/Defs.lean)
  express evaluation under reduction, substitution, and multiplication by
  a constant. `pow_ne_zero` and `mul_eq_zero` give the cancellation argument.
- The concrete inputs are `Example5.resData` and
  `Example5.valid_certXSqAddSix` in
  [example5.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example5.lean:98).
  `Cert.poly_node` in `example4.lean` identifies a node's polynomial.

## Coordination

Claude (currently Opus) implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical definitions or statements added, and the Lean-check result.
If a missing prerequisite requires expanding the scope, Claude reports the issue
for discussion.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its details
prepared before implementation.
