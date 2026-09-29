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
and its non-isomorphism with the ramified pair. `Example14` now proves
uniqueness in the unramified quadratic partition. **Current (Step 7b):**
prove that every quadratic extension belongs to one of these two
partitions and hence is isomorphic to exactly one of our three candidates.

## Steps and status

| Step | Status | Goal |
| --- | --- | --- |
| 1 | COMPLETE | Specialize the imported formula and establish the expected mass and discriminant exponents. |
| 2 | COMPLETE | Prove that each candidate has exactly two Q₃-automorphisms. |
| 3 | COMPLETE | Evaluate the candidates' contributions and compare with the expected mass. |
| 4 | COMPLETE | Prove completeness in the totally ramified quadratic partition. |
| 5 | COMPLETE | Construct the candidate defined by X² + 2X + 2 and prove that its degree is two. |
| 6 | COMPLETE | Certify its invariants e = 1, f = 2, and distinguish it from the ramified pair. |
| 7a | COMPLETE | Prove that every quadratic extension with residue degree two is isomorphic to U′. |
| 7b | **READY FOR REVIEW** | Prove that the two partitions exhaust all quadratic extensions, then combine their classifications. |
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
its invariants; Step 7a proves uniqueness in that partition. Step 7b
will prove that these partitions exhaust all quadratic extensions.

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

## Step 7a — COMPLETE: uniqueness of the unramified quadratic field

The reviewed implementation in
[example14.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example14.lean)
proves:

- `isPrecomplete_of_basis`: precompleteness passes to any module with
  a finite basis. For finite E/Q₃, `isAdicComplete_I` gives completeness
  of its integral closure at I = 3B.
- `maximalIdealAbove_eq`: for quadratic E with f = 2, the surjection
  B/I → B/M has equally sized finite source and target, so M = I.
- `exists_sq_add_one_eq_zero`: Hensel's lemma lifts a square root of −1
  from the nine-element residue field. Subtracting 1 gives a root of
  X² + 2X + 2.
- `nonempty_algEquiv_U'`: [E:Q₃] = 2 and f(E/Q₃) = 2 imply
  `Nonempty (E ≃ₐ[ℚ_[3]] Example12.U')`, with no extra hypotheses.

The cardinality argument and change of root preserve the intended proof.
Review of the shortened version found no substantive mathematical issues.
Compilation was not rerun; the user's reported Lean checks are accepted.

## Step 7b — CURRENT: completeness of the three-field list

### Mathematical goal

Let E be any intermediate field of the fixed separable closure of Q₃,
with [E:Q₃] = 2. Prove the partition statement

\[
(e(E/Q₃),f(E/Q₃))=(2,1)\quad\text{or}\quad(1,2).
\]

Then, for R = {K′, L′, U′}, prove

\[
\forall E,\ [E:Q₃]=2\ \Longrightarrow\
\exists!\,F,\quad F\in R\ \land\ E\cong_{Q₃}F.
\]

Every member of R already has certified degree two. Here e is
`MassFormula.ramificationIdx`, f is the existing `Ideal.inertiaDeg`
of `MassFormula.maximalIdealAbove E`, and the representatives are
`Example2.K'`, `Example2.L'`, and `Example12.U'`.
Uniqueness concerns the representative, not the isomorphism.

The imported `MassFormula.IsRepresentativeSet` concerns only totally
ramified fields; the displayed statement is the goal for all quadratic
extensions.

### Natural-language proof

Write A = 𝒪[Q₃], m = (3), B = `MassFormula.integers E`, I = mB,
C = B/I, and M = `MassFormula.maximalIdealAbove E` = √I.

1. **Use the infrastructure from 7a.** B is a Dedekind domain, finite
   free of rank two over A, and complete at I. The ideal I is nonzero
   and proper, and C is a finite nonzero ring. These facts hold without
   assuming a value of f.

2. **Lift idempotents.** If ā² = ā in C, it is a simple root of X² − X:
   the derivative 2ā − 1 is a unit because (2ā − 1)² = 1. Hensel's lemma
   lifts ā to b in B with b² = b. Since B is a domain, b = 0 or b = 1,
   so ā = 0 or ā = 1. Hensel's lemma here applies at I without assuming
   I is maximal.

3. **Deduce locality and identify M.** A finite commutative nonzero ring
   is a finite product of local rings. Two or more factors would give
   an idempotent other than 0 and 1, so C has a unique maximal ideal.
   Completeness puts I inside the Jacobson radical of B; hence every
   maximal ideal of B contains I. The quotient correspondence gives a
   unique maximal ideal of B. Every prime containing the nonzero ideal
   I is maximal because B is Dedekind, so √I is precisely this maximal
   ideal. Its contraction to A is m.

4. **Apply the degree formula.** The fundamental identity sums e(Q)f(Q)
   over all primes Q of B above m and gives rank_A(B) = 2. There is only
   one such prime, M, so e(E/Q₃)f(E/Q₃) = 2. The only pairs of natural
   factors are (2,1) and (1,2). Mathlib's modern formula has a comparison
   theorem identifying its ramification index with the older definition
   used by MassFormula in this Dedekind-domain setting.

5. **Combine the classifications.** In the (2,1) case, E belongs to
   `MassFormula.sigma ℚ_[3] 2`, so `Example11.sigma_eq` places it in
   {K′, L′}. In the (1,2) case, `Example14.nonempty_algEquiv_U'` gives
   E ≅ U′. Two isomorphisms from E to different candidates would compose
   to an isomorphism between those candidates, contradicting their
   already proved pairwise non-isomorphism.

The new ingredient is locality of the integral closure, which turns the
degree formula into a single product. The idempotent argument uses only
completeness, the domain property, and a finite nonzero quotient, so it
can be reused beyond the quadratic case. The finite-ring decomposition
is an auxiliary argument to justify, not an extra assumption.
Lean names and implementation choices are left to Claude.

### Completion criterion

Both the partition and unique-representative statements are proved from
[E:Q₃] = 2 alone. Locality, maximality of M, and ef = 2 are established
within the proof; no positive-residue-degree hypothesis is left over.
This proves completeness independently of the LMFDB count.

Step 8 still certifies d(U′) = 0 and w(U′) = 2 and establishes the full
discriminant mass 5/6.

### Useful references

- **Existing infrastructure:** `Example14` provides finite freeness,
  finiteness of B/I, `I_ne_bot`, `I_ne_top`, and `isAdicComplete_I` for
  arbitrary finite E/Q₃. Its final `nonempty_algEquiv_U'` is the f = 2
  classification:
  [example14.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example14.lean:139).

- **Idempotent lifting:** `HenselianRing.is_henselian` works at a general
  ideal, and `IsAdicComplete.henselianRing` supplies its hypotheses:
  [Henselian.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Henselian.lean:94).
  `IsIdempotentElem.iff_eq_zero_or_one` treats idempotents in a domain:
  [Idempotent.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/GroupWithZero/Idempotent.lean:37).

- **Finite-ring decomposition:** `IsArtinianRing.quotNilradicalPowEquivPi`
  decomposes a quotient by a power of the nilradical into factors indexed
  by maximal ideals:
  [Artinian/Module.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Artinian/Module.lean:616).
  `IsArtinianRing.isNilpotent_nilradical` makes a sufficiently high power
  zero, giving a decomposition of C itself:
  [Artinian/Ring.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Artinian/Ring.lean:61).
  A coordinate idempotent rules out two distinct maximal ideals.

- **Pass from C to B:** `IsAdicComplete.le_jacobson_bot` ensures all
  maximal ideals contain I:
  [AdicCompletion/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/AdicCompletion/Basic.lean:880).
  `IsLocalRing.of_unique_max_ideal` gives locality:
  [LocalRing/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/LocalRing/Basic.lean:73).
  `Ideal.radical_eq_sInf` and `Ideal.IsPrime.isMaximal_of_ne_bot` identify
  √I with the unique maximal ideal; the latter is in
  [KrullDimension/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/KrullDimension/Basic.lean:182).

- **Degree formula:** `Ideal.sum_ramification_inertia_eq_finrank` applies
  to a finite flat algebra:
  [RamificationInertia/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/RamificationInertia/Basic.lean:72).
  Freeness provides flatness; `IsIntegralClosure.rank` identifies
  rank_A(B) with [E:Q₃]. The comparison
  `Ideal.ramificationIdx'_eq_ramificationIdx'` uses the nonzero ideal I
  to match MassFormula's old ramification index:
  [Ramification.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/RamificationInertia/Ramification.lean:138).
  The inertia degree in the modern formula is already the project's one.

- **Final classification:** `Example11.sigma_eq` gives the ramified case:
  [example11.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example11.lean:41).
  Pairwise non-isomorphism is in
  [example7.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example7.lean:43)
  and
  [example13.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example13.lean:203).

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
