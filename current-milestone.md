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
| 2 | **READY FOR REVIEW** | Prove that each candidate has exactly two Q₃-automorphisms. |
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

The automorphism counts are the current step; evaluating the candidate sum
comes next. Together with Part 1, equality of masses will exclude any further
class: it would contribute a strictly positive additional weight.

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

## Step 2 — CURRENT: the automorphism counts

### Mathematical goal

Establish the reusable fact that a separable quadratic field extension E/F
has exactly two F-automorphisms:

\[
|\operatorname{Aut}_F(E)|=[E:F]=2.
\]

Apply this to our two fields to prove

\[
\operatorname{MassFormula.w}(K′)=2,\qquad
\operatorname{MassFormula.w}(L′)=2,
\]

where K′ = `Example2.K'` and L′ = `Example2.L'` are the intermediate-field
models used by the mass formula. Both have degree 2, and characteristic zero
provides separability. This argument depends only on the quadratic extension,
so it will also apply to the unramified quadratic field when that field is
constructed later.

### Natural-language proof

1. A quadratic extension is normal. A generator α has a minimal polynomial
   X² + bX + c, and its other root −b − α also lies in E. Thus that polynomial
   splits in E.
2. Separability makes the two roots distinct. Together with normality, this
   makes E/F a finite Galois extension. In our examples, separability follows
   from the characteristic-zero base field Q₃.
3. A finite Galois extension has as many base-field automorphisms as its
   degree. The degree is 2, so the automorphism group has order 2.
4. The previously proved degree statements apply this fact to K′ and L′.
   `MassFormula.w` is exactly this automorphism count.

Concretely, the two automorphisms are identity and conjugation. For X² + 3
and X² + 6, conjugation sends the generator to its negative. Mathlib already
contains the normality, Galois, and cardinality results behind this argument,
so the proof path can stay short.

### Completion criterion

The two numerical conclusions `MassFormula.w Example2.K' = 2` and
`MassFormula.w Example2.L' = 2` follow from a reusable quadratic-extension
argument, without assuming the automorphism counts or completeness of the
candidate list. The required separability and Galois hypotheses are justified.
The results pass Lean checking without proof gaps.

Step 3 will substitute these counts into the candidate weights; Step 4 will
prove completeness. The present step ends with the automorphism counts.
Lean names and implementation choices are left to Claude.

### Useful references

- `Algebra.IsQuadraticExtension` records degree 2:
  [StrongRankCondition.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/LinearAlgebra/Dimension/StrongRankCondition.lean:678).
- `Algebra.IsQuadraticExtension.isGalois` supplies Galoisness for a separable
  quadratic extension:
  [Galois/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/Galois/Basic.lean:766).
  Its normality ingredient is `Algebra.IsQuadraticExtension.normal` in
  [Normal/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/Normal/Basic.lean:290).
- `Algebra.IsSeparable.of_integral` supplies separability in characteristic zero:
  [Separable.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/Separable.lean:664).
- `IsGalois.card_aut_eq_finrank` states that the natural-number cardinality
  of the automorphism group equals the extension degree:
  [Galois/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/Galois/Basic.lean:109).
- The degree of each intermediate-field model is already part of
  `Example2.K'_mem_sigma` and `Example2.L'_mem_sigma`:
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:268).
- `MassFormula.w` is `Nat.card` of the base-field algebra-equivalence type:
  [Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Defs.lean:115).

## Coordination

Claude implements only the CURRENT step, using the other steps as context.
On completion, Claude marks it READY FOR REVIEW and reports the changed files,
the mathematical statements added, and the Lean-check result.

The user brings the result back to GPT for review. After review and agreement,
the step becomes COMPLETE and the next step becomes CURRENT, with its goal,
natural-language proof, and references prepared before implementation.
