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
| 3 | 6 | COMPLETE | Prove general tree soundness and apply it to the certificate. |
| 4 | 7 | **READY FOR REVIEW** | Justify integrality of candidate roots and deduce non-isomorphism. |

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

## Step 3 — COMPLETE: tree soundness and its application

The reviewed results in
[example6.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example6.lean)
are `Panayi.Cert.Valid.eval_ne_zero`, the general soundness theorem, and
`Example6.no_root_X_sq_add_six`, its application to our certificate.
Thus x² + 6 ≠ 0 for every x in `Example5.OK`.

## Step 4 — CURRENT: from no integral root to non-isomorphism

### Mathematical goal

Let R = 𝒪[Q₃], K′ = `Example2.K'`, L′ = `Example2.L'`, and
O_K = `Example5.OK` = `MassFormula.integers K'`.

Justify that any root of X² + 6 in K′ is integral over R. Together with
Step 3, this gives x² + 6 ≠ 0 for every x in the whole field K′.

Then prove that no Q₃-algebra isomorphism L′ → K′ exists, and transfer this
conclusion to the original fields `Example1.L` and `Example1.K`.
An isomorphism in the opposite direction is also excluded, since it would
have an inverse. The non-isomorphism claims concern Q₃-algebra isomorphisms,
so the base field is fixed.

### Natural-language proof

1. **Every candidate root is integral.** Suppose x in K′ satisfies x² + 6 = 0.
   The polynomial X² + 6 lies in R[X] and is monic. This polynomial and its
   vanishing at x witness exactly the definition of integrality over R.

2. **The field has no such root.** The ring `MassFormula.integers K'` is
   defined to be the integral closure of R in K′. Therefore x is an element
   of O_K. Its relation x² + 6 = 0 also holds there, since the inclusion
   O_K → K′ is injective. This contradicts
   `Example6.no_root_X_sq_add_six`.

3. **An isomorphism would supply a root.** Let β be the generator √−6 of L′.
   Its defining relation is β² + 6 = 0. If φ : L′ → K′ were a Q₃-algebra
   isomorphism, applying φ to this relation would give
   φ(β)² + 6 = 0 in K′. The no-root result rules this out.

4. **Return to the original fields.** The existing equivalences identify
   `Example1.K` with K′ and `Example1.L` with L′. Composing any supposed
   isomorphism between the original fields with these equivalences would
   give the forbidden isomorphism between K′ and L′.

This completes the chain: valid certificate → no integral root → no field
root → no Q₃-isomorphism. The argument uses the completed Panayi result and
the defining relations of the fields.

### Completion criterion

There is a no-root theorem for X² + 6 in K′, and non-isomorphism theorems for
both the intermediate-field models and the original quotient fields. The
latter can be expressed as `IsEmpty` statements for their Q₃-algebra
equivalence types, in either orientation.

The conclusions follow from `Example6.no_root_X_sq_add_six` and existing
field constructions, without additional unproved assumptions, and pass Lean
checking without proof gaps. This completes the current Part 1 example.
Mass-formula calculations, Sage/JSON generation, and refactoring remain
separate work. Lean names and implementation choices are left to Claude.

### Useful references

- The starting result is `Example6.no_root_X_sq_add_six` in
  [example6.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example6.lean:61).
- Integrality is defined using a monic polynomial and its vanishing in
  [IsIntegral/Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/IntegralClosure/IsIntegral/Defs.lean:53).
  `mem_integralClosure_iff` in
  [IntegralClosure/Algebra/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/IntegralClosure/Algebra/Basic.lean:224)
  identifies integral elements with membership in the integral closure.
  `Polynomial.monic_X_pow_add_C` is the existing monicity result.
- The source generator and its relation are `Example2.root6` and
  `Example2.aeval_root6`; `Example2.L'` is the field it generates.
  The equivalences `Example2.equiv_K` and `Example2.equiv_L` connect the
  two field presentations. These are all in
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:232).
- `Polynomial.aeval_algHom_apply` in
  [Polynomial/AlgebraMap.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/Polynomial/AlgebraMap.lean:413)
  expresses preservation of polynomial relations under algebra homomorphisms.
  Also, `Example3.integersEquiv` in
  [example3.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example3.lean:71)
  already gives the equivalent direct route: a field isomorphism sends
  integral elements to integral elements.

## Coordination

Claude (currently Opus) implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical definitions or statements added, and the Lean-check result.
If a missing prerequisite requires expanding the scope, Claude reports the issue
for discussion.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its details
prepared before implementation.
