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
mass formula sums only over totally ramified fields. `Example12` now
constructs the unramified candidate and proves its degree is two. The
current step certifies its invariants and separates it from the ramified pair.

## Steps and status

| Step | Status | Goal |
| --- | --- | --- |
| 1 | COMPLETE | Specialize the imported formula and establish the expected mass and discriminant exponents. |
| 2 | COMPLETE | Prove that each candidate has exactly two Q₃-automorphisms. |
| 3 | COMPLETE | Evaluate the candidates' contributions and compare with the expected mass. |
| 4 | COMPLETE | Prove completeness in the totally ramified quadratic partition. |
| 5 | COMPLETE | Construct the candidate defined by X² + 2X + 2 and prove that its degree is two. |
| 6 | **READY FOR REVIEW** | Certify its invariants e = 1, f = 2, and distinguish it from the ramified pair. |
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
are proved. Step 4 records the completed argument. The unramified candidate
is constructed in Step 5; Step 6 certifies its invariants.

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

## Step 5 — COMPLETE: construct the unramified quadratic candidate

The reviewed implementation in
[example12.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example12.lean)
proves:

- `Example12.irreducible_map_toZMod` and `irreducible_g`: g = X² + 2X + 2
  is irreducible modulo 3 and over Q₃, using the three residue checks,
  monic lifting, and Gauss's lemma.
- `Example12.finrank_U`: the quotient U = Q₃[X]/(g) is a quadratic field.
- `Example12.aeval_rootU`, `minpoly_rootU`, and `isIntegral_rootU`: the
  chosen root satisfies g, has minimal polynomial g, and is integral over
  the base valuation ring.
- `Example12.finrank_U'` and `equiv_U`: the embedded field U′ = Q₃(rootU)
  also has degree two and is Q₃-isomorphic to U.

The statements match the milestone, with no additional mathematical
assumptions or proof gaps found. The user's successful Lean check is accepted.
The values e = 1 and f = 2 are the current goal.

## Step 6 — CURRENT: certify e = 1, f = 2 and non-isomorphism

### Mathematical goal

For the existing `Example12.U'`, prove

\[
e(U′/Q₃)=1,\qquad f(U′/Q₃)=2.
\]

These should concern the existing invariants: `MassFormula.ramificationIdx`
and the `Ideal.inertiaDeg` of `MassFormula.maximalIdealAbove U'` over 𝒪[Q₃].
Then prove that U′ is not Q₃-isomorphic to either K′ or L′. The existing
model equivalences transfer these conclusions to U, K, and L.

A useful intermediate conclusion is that the maximal ideal of the ring of
integers of U′ is generated by 3, and its residue field is the quadratic
field 𝔽₃[X]/(X² + 2X + 2).

### Natural-language proof

Write A = 𝒪[Q₃], m = (3), B = `MassFormula.integers U'`, and I = mB = 3B.
The base residue field k = A/m is identified with 𝔽₃ by `Example2`.

1. **The reduction algebra has dimension two.** Since U′/Q₃ is finite
   separable of degree two, its integral closure B is a finite free
   A-module of rank two. Reduction modulo m preserves this rank, so B/I
   has dimension two over k. In particular, B/I is nonzero.
2. **Identify that algebra as a field.** The integral root α = rootU
   belongs to B, and its image in B/I satisfies the reduction of g.
   `Example12` proves that this reduction is irreducible. Evaluation
   therefore gives a k-algebra map from the degree-two field k[X]/(ḡ)
   into B/I. The map is injective because its source is a field and its
   target is nonzero. Both sides have dimension two, so it is surjective
   as well. Thus B/I is exactly this quadratic residue field.
3. **Read off f.** Because B/I is a field, I is maximal and hence radical.
   It lies over m. By its definition, `maximalIdealAbove U'` is the radical
   of I, so it equals I. The residue extension therefore has degree f = 2.
4. **Read off e.** The extension of the base maximal ideal is already
   I = `maximalIdealAbove U'`, to the first power. In the Dedekind domain
   B this nonzero proper ideal has ramification index one. It is nonzero
   because it contains the nonzero image of 3. Hence e = 1.
5. **Separate the candidates.** K′ and L′ have e = 2 and f = 1; U′ has
   e = 1 and f = 2. Either invariant, together with the preservation
   theorem from `Example3`, excludes both isomorphisms. Transport along
   `equiv_U`, `equiv_K`, and `equiv_L` gives the quotient-model statements.

This argument uses the dimension of B/3B to establish that it is a field.
It does not presuppose an integral power basis or an already certified
unramified extension. Lean names and implementation choices are left to Claude.

### Completion criterion

The values e = 1 and f = 2 are certified for the actual embedded candidate,
and its non-isomorphism with each member of the ramified pair is proved.
Together with the earlier result, all three candidates are pairwise
non-isomorphic. Uniqueness among all unramified quadratic fields remains
Step 7; the discriminant and full mass calculation remain Step 8.

### Useful references

- The existing residue irreducibility is `Example12.irreducible_map_toZMod`:
  [example12.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example12.lean:43).
  The same file provides integrality at line 90 and `finrank_U'` at line 96.
  `MassFormula.integralGen` places the integral root inside B:
  [RootLifting.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/RootLifting.lean:243).
  `Example2.residueFieldEquiv` identifies the base residue field:
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:61).
- `IsIntegralClosure.finite`, `module_free`, `rank`, and `isDedekindDomain`
  supply the general facts about B:
  [IntegralClosure.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean:175).
  Their hypotheses are finite separability and the usual DVR properties
  of A, already available in this setting.
- `IsLocalRing.finrank_quotient_map` gives the dimension of B/mB from the
  rank of B. It requires the base ring A to be local:
  [LocalRing/Quotient.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/LocalRing/Quotient.lean:65).
- `AdjoinRoot.liftAlgHom` gives evaluation into B/I:
  [AdjoinRoot.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/AdjoinRoot.lean:323).
  `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` supplies the
  equal-dimension argument:
  [FiniteDimensional/Lemmas.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean:197).
- `Ideal.Quotient.maximal_of_isField` proves maximality of I:
  [Ideal/Quotient/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Ideal/Quotient/Basic.lean:151).
  The radical definition of `MassFormula.maximalIdealAbove` is in
  [Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Defs.lean:62).
- `Ideal.ramificationIdx'_map_self_eq_one` matches the ramification-index
  definition used by MassFormula, once I is known to be nonzero and proper:
  [Ramification.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/NumberTheory/RamificationInertia/Ramification.lean:233).
  `Ideal.inertiaDeg_eq_of_isMaximal` identifies f with the quotient degree:
  [Inertia.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/RamificationInertia/Inertia.lean:111).
- `Example3.isEmpty_algEquiv_of_ramificationIdx_ne` and its residue-degree
  counterpart give non-isomorphism:
  [example3.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example3.lean:102).
  The invariants of K′ and L′ are in
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:246).

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
