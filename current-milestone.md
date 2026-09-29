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
mass formula sums only over totally ramified fields. `Example12` constructs
the third candidate, and `Example13` certifies its invariants e = 1, f = 2
and its non-isomorphism with the ramified pair. The current goal is
uniqueness in this unramified partition. The remaining completeness work
is split into Steps 7a and 7b so that each has one focused endpoint.

## Steps and status

| Step | Status | Goal |
| --- | --- | --- |
| 1 | COMPLETE | Specialize the imported formula and establish the expected mass and discriminant exponents. |
| 2 | COMPLETE | Prove that each candidate has exactly two Q₃-automorphisms. |
| 3 | COMPLETE | Evaluate the candidates' contributions and compare with the expected mass. |
| 4 | COMPLETE | Prove completeness in the totally ramified quadratic partition. |
| 5 | COMPLETE | Construct the candidate defined by X² + 2X + 2 and prove that its degree is two. |
| 6 | COMPLETE | Certify its invariants e = 1, f = 2, and distinguish it from the ramified pair. |
| 7a | **READY FOR REVIEW** | Prove that every quadratic extension with residue degree two is isomorphic to U′. |
| 7b | LATER | Prove that the two partitions exhaust all quadratic extensions, then combine their classifications. |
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
are proved. Steps 5 and 6 construct the unramified candidate and certify
its invariants. Step 7a now proves uniqueness in that partition.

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
Step 6 also certifies e = 1 and f = 2 and separates this field from the ramified pair.

## Step 6 — COMPLETE: e = 1, f = 2 and non-isomorphism

The reviewed implementation in
[example13.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example13.lean)
proves:

- `Example13.finrank_B` and `finrank_quotient`: the integral closure is
  finite free of rank two, and its reduction modulo 3 has dimension two.
- `Example13.resEquiv`: that reduction is the quadratic field defined by
  `gRes = X² + 2X + 2` over the base residue field.
- `Example13.maximalIdealAbove_eq_span`, `inertiaDeg_U'`, and
  `ramificationIdx_U'`: the maximal ideal is generated by 3, with f = 2
  and e = 1.
- The `Example13.isEmpty_algEquiv_*` results separate U′ from K′ and L′
  in both directions and transfer the results to U, K, and L.

The proof establishes maximality of 3B from the residue-field equivalence
before reading off either invariant. Its non-isomorphism statements use
`Example3` and the existing model equivalences. No substantive issues or
proof gaps were found; the user's successful Lean check is accepted.
All three explicit candidates are now certified pairwise non-isomorphic.

## Step 7a — CURRENT: uniqueness of the unramified quadratic field

### Mathematical goal

Let E be any intermediate field of the fixed separable closure of Q₃.
Prove that

\[
[E:Q₃]=2\quad\text{and}\quad f(E/Q₃)=2
\quad\Longrightarrow\quad E\cong_{Q₃} U′.
\]

Here f is the existing `Ideal.inertiaDeg` of
`MassFormula.maximalIdealAbove E` over 𝒪[Q₃], and U′ is `Example12.U'`.
The endpoint is `Nonempty (E ≃ₐ[ℚ_[3]] Example12.U')` under these two
hypotheses. This proves that U′ represents the only isomorphism class in
the residue-degree-two quadratic partition. Its ramification index is
then one by isomorphism invariance and `Example13.ramificationIdx_U'`.
Uniqueness concerns the field up to isomorphism, not a unique isomorphism.

### Natural-language proof

Write A = 𝒪[Q₃], m = (3), k = A/m ≅ 𝔽₃, B = `MassFormula.integers E`,
I = mB, and M = `MassFormula.maximalIdealAbove E` = √I.

1. **Identify the two quotient dimensions.** As in Step 6, B is finite
   free of rank two over A, so dimₖ(B/I) = 2. The hypothesis f = 2 implies
   that M is prime: the definition gives inertia degree zero for a
   nonprime ideal. M contains the nonzero image of 3, so it is a nonzero
   prime in the Dedekind domain B and is therefore maximal. Its contraction
   is m. Thus f = 2 says dimₖ(B/M) = 2.
2. **Show I = M.** The natural map B/I → B/M is surjective between
   two-dimensional k-vector spaces, hence injective as well. Its kernel
   is M/I, so M = I. Consequently B/I itself is the quadratic residue field.
3. **Obtain root lifting in B.** A is complete for powers of m. A finite
   A-basis of B makes Cauchy sequences and their limits coordinatewise,
   so B is complete and separated for powers of I = mB. Hensel's lemma
   therefore lifts any simple root modulo I to an actual root in B.
   This completeness argument applies to any finite free A-algebra.
4. **Lift a root of our polynomial.** The finite fields B/I and
   k[X]/(X² + 2X + 2) both have degree two over k, hence are k-isomorphic.
   Therefore g = X² + 2X + 2 has a root ā in B/I. This root is simple:
   if 2ā + 2 = 0, then ā = −1, but g(−1) = 1. Lift ā to B and apply
   Hensel's lemma to obtain β in B with g(β) = 0.
5. **Turn the root into an isomorphism.** Evaluation at β gives a
   Q₃-algebra map U = Q₃[X]/(g) → E. It is injective because U is a field,
   and surjective because both fields have degree two over Q₃. Composing
   the resulting equivalence with `Example12.equiv_U` identifies E with U′.

The new mathematical ingredient is simple-root lifting in the integral
closure. The dimension arguments and residue polynomial reuse the work
of Steps 5 and 6. Lean names and implementation choices are left to Claude.

### Completion criterion

Every quadratic E with residue degree two is proved Q₃-isomorphic to U′.
Completeness of B and the required root are proved from the stated
hypotheses, rather than left as extra assumptions. Together with the
already certified degree and residue degree of U′, this completes that
partition.

Step 7b still needs to establish that every quadratic extension belongs
to the (2,1) or (1,2) partition and combine their classifications. The
full three-field completeness statement and mass calculation remain later
steps.

### Useful references

- `Example13` illustrates the integral-closure and quotient-dimension
  arguments, starting at
  [example13.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example13.lean:43).
  Its `gRes`, `irreducible_gRes`, and `resEquiv` are already available;
  its instances for B concern U′ specifically. The general results for
  an arbitrary E are `IsIntegralClosure.finite`, `module_free`, `rank`,
  and `isDedekindDomain` in
  [IntegralClosure.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean:175).
- `Ideal.inertiaDeg_of_not_isPrime` and `inertiaDeg_eq_of_isMaximal`
  connect the hypothesis f = 2 to the quotient degree:
  [Inertia.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/RamificationInertia/Inertia.lean:58).
  `Ideal.IsPrime.isMaximal_of_ne_bot` gives maximality:
  [KrullDimension/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/KrullDimension/Basic.lean:182).
- `IsLocalRing.finrank_quotient_map` supplies dimₖ(B/I):
  [LocalRing/Quotient.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/LocalRing/Quotient.lean:65).
  `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` handles both
  equal-dimension arguments:
  [FiniteDimensional/Lemmas.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean:197).
- `MassFormula.isAdicComplete_integer` proves completeness of A:
  [RootLifting.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/RootLifting.lean:75).
  The coefficientwise argument in `isPrecomplete_of_basis`, at line 188
  of that file, is a proof reference; that helper is private. Separation
  follows coordinatewise from separation of A as well.
  `IsAdicComplete.map_algebraMap_iff` relates module completeness at m
  to ring completeness at mB:
  [AdicCompletion/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/AdicCompletion/Basic.lean:713).
- `IsAdicComplete.henselianRing` gives the Henselian property from
  completeness; `HenselianRing.is_henselian` lifts a simple residue root:
  [Henselian.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Henselian.lean:94).
  The completeness instance is at line 170 in the same file.
- `FiniteField.algEquivExtension` identifies finite extensions of the
  same finite base field and degree. Comparing both degree-two residue
  fields with this common extension gives the needed k-isomorphism:
  [Finite/Extension.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/Finite/Extension.lean:130).
- `AdjoinRoot.liftAlgHom` supplies the map defined by a root:
  [AdjoinRoot.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/AdjoinRoot.lean:323).
  The final model equivalence is `Example12.equiv_U`:
  [example12.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example12.lean:100).

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
