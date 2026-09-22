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
| 2 | 5 | **READY FOR REVIEW** | Certify the existing tree for X² + 6 in K. |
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

## Step 1 — COMPLETE: certificate definitions

The reviewed definitions are in `PadicFields.Panayi` in
[example4.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example4.lean).
They provide `ResidueData`, the exhaustive-branching lemma
`exists_eq_rep_add_mul`, the tree `Cert`, its local validity predicate
`Cert.Valid`, and the example tree shape `certXSqAddSix`.

The generic tree allows arbitrary residue types; the finiteness claim here
applies to the chosen residue field `ZMod 3`.

## Step 2 — CURRENT: certify the quadratic example

### Mathematical goal

Let O be `MassFormula.integers Example2.K'`, the ring of integers of our
certified model of Q₃(√−3). Equip O with residue data D over `ZMod 3`, using
π = √−3 and representatives 0, 1, 2. Prove that the existing tree
`Panayi.certXSqAddSix O` is valid for D:

`Panayi.Cert.Valid D (Panayi.certXSqAddSix O)`.

This goal includes establishing the concrete residue data and every local
condition in the tree. The validity result should have no extra unproved
hypotheses about π, the reduction map, or the representatives. Lean names and
implementation choices remain open.

### Natural-language proof

1. **Residue data.** View the integral generator √−3 as an element π of O.
   Its defining relation gives π² = −3, and π ≠ 0 because 3 is nonzero in
   the containing field. The previously certified maximal ideal is (π).
   Composing the quotient map O → O/(π) with the existing residue-field
   identification gives a ring homomorphism ρ : O → F₃ with kernel (π).
   The representatives 0, 1, 2 reduce to their respective residues. In
   particular, the representative of zero is exactly zero.

2. **Root node.** For H(X) = X² + 6, reduction gives X². All three residues
   are accounted for:

   | Residue | Reduced value | Branch |
   | --- | --- | --- |
   | 0 | 0 | Continue with exponent 2 and polynomial Y² − 2. |
   | 1 | 1 | Reject. |
   | 2 | 1 | Reject. |

   At residue zero, the exact polynomial identity in O[Y] is

   H(0 + πY) = π²Y² + 6 = π²(Y² − 2),

   using π² = −3. This is precisely the normalization condition required
   by the existing tree.

3. **Child node.** The polynomial G(Y) = Y² − 2 has the following reduced
   values:

   | Residue | Reduced value | Branch |
   | --- | --- | --- |
   | 0 | 1 | Reject. |
   | 1 | 2 | Reject. |
   | 2 | 2 | Reject. |

   Every child branch has valid rejection evidence. Together with the root
   rejections and normalization identity, this establishes validity of the
   entire concrete certificate.

### Completion criterion

The concrete residue data D and a proof of
`Panayi.Cert.Valid D (Panayi.certXSqAddSix O)` are present and pass Lean checking
without proof gaps. The proof uses the existing field model and accounts for
every residue at both nodes.

The result of this step is certificate validity. General tree soundness and
its application belong to Step 3; integrality of candidate roots and the final
non-isomorphism theorem belong to Step 4. Sage and JSON work remain deferred.

### Useful references

- The existing tree and validity conditions are in
  [example4.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example4.lean:90):
  `Cert.Valid`, `Cert.valid_node_iff`, and `certXSqAddSix`.
- The root relation, integral generator, maximal ideal, and residue field are
  already available through `Example2.aeval_root3`, `Example2.isIntegral`,
  `Example2.maximalIdealAbove_K'`, and `Example2.residueEquiv_K'` in
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean).
  `MassFormula.integralGen` packages the integral generator in the ring of
  integers; its definition is in
  [RootLifting.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/RootLifting.lean:243).
- `Ideal.Quotient.eq_zero_iff_mem` in
  [Ideal/Quotient/Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Ideal/Quotient/Defs.lean:111)
  describes the kernel of the quotient map.
- `ZMod.val`, `ZMod.val_zero`, and `ZMod.natCast_zmod_val` in
  [ZMod/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Data/ZMod/Basic.lean)
  describe the representatives 0, 1, 2 and their reductions.

## Coordination

Fable implements only the CURRENT step, using the other steps as context.
On completion, Fable marks it READY FOR REVIEW and reports the changed files,
the mathematical definitions or statements added, and the Lean-check result.
If a missing prerequisite requires expanding the scope, Fable reports the issue
for discussion.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its details
prepared before implementation.
