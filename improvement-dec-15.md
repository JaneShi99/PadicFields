# From table entries to isomorphism classes

**Deferred proposal · 15 December 2026 · snapshot `cc27a38`**

For each pair `(n, p)`, prove that the positions in its row are in bijection
with the ℚₚ-isomorphism classes of degree-n extensions of ℚₚ. Summing the row
counts would then give **1,393,286 isomorphism classes** across the 1,058 pairs
with 1 ≤ n ≤ 23 and p prime below 200.

## Why the distinction matters

[`IsCompletePair`](Enumeration/Statement.lean#L101-L110) says that every
represented field has degree n and that each degree-n field in a fixed
separable closure has exactly one representing position. The uniqueness
statement starts with a field. To count positions, we also need to know what
happens when we start with a position.

An empty position would increase the count without affecting either statement.
Conversely, imagine replacing the two ramified quadratics over ℚ₃ with the
single polynomial (X² + 3)(X² + 6). Each root still generates a quadratic
field, but one position now accounts for two different isomorphism classes.
These examples illustrate the logical distinction. The product would fail
the degree check below.

## Proposed argument

For every [entry](Enumeration/Statement.lean#L65-L85) in a row of degree n,
establish that f = deg ν and e = degₓ φ are positive and ef = n. The entry
stores the coefficients below the leading monic term, so f and e are the
lengths of the two outer lists. Specializing the coefficients of φ at a root
of ν preserves its leading term.

1. **Every position represents a field.** The separable closure of ℚₚ is
   algebraically closed in characteristic zero. Choose a root ζ of ν, then a
   root x of φ(ζ, X). Put K = ℚₚ(ζ) and E = K(x).
2. **All choices give isomorphic fields.** By `IsCompletePair.finrank` and
   the tower law,

   n = [E : ℚₚ] = [E : K] · [K : ℚₚ] ≤ e · f = n.

   Both degree bounds are equalities. Thus ν and φ(ζ, X) are the minimal
   polynomials at their respective steps. For a second choice ζ′, x′, the
   isomorphism sending ζ to ζ′ carries φ(ζ, X) to φ(ζ′, X). It therefore
   extends by sending x to x′. The two embedded fields may be distinct.
3. **Each class occurs exactly once.** Every degree-n extension embeds in
   the separable closure. An ℚₚ-isomorphism carries a generating pair to a
   generating pair for the same entry. If two positions represented isomorphic
   fields, both would therefore represent the same embedded field, contradicting
   `IsCompletePair.existsUnique` unless the positions coincide.

## What remains for Lean

Prove the general implication in a new module, establish the degree conditions
for every position in `table ++ nativeTable`, and derive the count from the
row bijections and coverage. The separate link to the LMFDB column `coeffs`
is unnecessary. Record the theorem and its assumptions before updating
[§3.2 of the paper plan](paper/README.md#proposed-layout). For now the
[recorded count](paper/Evidence.md#claims-and-their-support) is **1,393,286 entries**.
