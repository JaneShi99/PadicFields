# Part 1, milestone 3: different invariants imply non-isomorphism

## Goal

For two finite extensions A and B of Q_p, with their certified rings of integers
and maximal ideals above (p), prove that a Q_p-algebra isomorphism preserves both
the ramification index e and the residue field degree f. Consequently,

- e(A/Q_p) ≠ e(B/Q_p), or
- f(A/Q_p) ≠ f(B/Q_p)

implies that A and B are not isomorphic over Q_p. This justifies partitioning
candidate fields by (e, f); no assumption of total ramification is needed.

Milestone 2 established e = 2 and f = 1 for both `Example2.K'` and `Example2.L'`,
and identified them with the original fields through `equiv_K` and `equiv_L`.
The present criterion does not distinguish this pair; that remains the purpose
of the later Panayi milestone.

## Natural-language proof

Suppose φ : A → B is an isomorphism fixing Q_p. Write R for the base ring of
integers, m for its maximal ideal, and O_A, O_B for the extension rings of integers.

1. **The rings of integers correspond.** An element integral over R satisfies a
   monic polynomial with coefficients in R. Applying φ preserves that equation,
   since φ fixes R. Applying φ⁻¹ gives the converse. Hence φ restricts to an
   R-algebra isomorphism O_A ≅ O_B.

2. **The maximal ideals correspond.** This isomorphism sends m O_A to m O_B and
   preserves radicals. In the current model, the maximal ideal above m is
   defined as √(m O_A), and likewise for B. Thus it sends m_A to m_B.

3. **The ramification indices agree.** Ideal powers and inclusions are preserved,
   so, for every nonnegative integer r,
   m O_A ⊆ m_A^r if and only if m O_B ⊆ m_B^r. The same exponents therefore
   occur in the definition of the ramification index, giving e(A/Q_p) = e(B/Q_p).

4. **The residue degrees agree.** The induced isomorphism O_A/m_A ≅ O_B/m_B
   fixes the base residue field R/m. These residue fields therefore have the same
   dimension over R/m, giving f(A/Q_p) = f(B/Q_p).

Either inequality contradicts these equalities, so no Q_p-algebra isomorphism
can exist. The argument only uses transport of integral elements, ideals, and
residue fields.

## Hints on where to look

These are pointers to existing results, with the implementation choices left open.

- **Current definitions:** `MassFormula.integers`, `maximalIdealAbove`, and
  `ramificationIdx` are in
  [Defs.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Defs.lean:51).
  The residue degree used in
  [example2.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example2.lean:253)
  is `Ideal.inertiaDeg` over the base ring of integers.
- **Restricting to integral elements:** `AlgEquiv.mapIntegralClosure` in
  [IsIntegralClosure/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean:179)
  supplies the ring-of-integers equivalence after viewing the field isomorphism
  over R.
- **Transporting ideals:** `Ideal.map_map`, `Ideal.map_pow`, and
  `Ideal.map_radical_of_surjective` in
  [Ideal/Maps.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Ideal/Maps.lean)
  express the identities used above; an isomorphism is surjective with zero kernel.
- **Ramification invariance is already available:**
  `Ideal.ramificationIdx'_map_eq` (or `ramificationIdx'_comap_eq`) in
  [Ramification.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/NumberTheory/RamificationInertia/Ramification.lean:168)
  matches the primed invariant used by MassFormula.
- **Residue-degree invariance:** `Ideal.residueFieldAlgEquiv'` in
  [ResidueField/Ideal.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/LocalRing/ResidueField/Ideal.lean:191)
  gives an equivalence over the base residue field, for corresponding prime
  ideals lying over the base prime. `Ideal.inertiaDeg_eq` in
  [Inertia.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/RamificationInertia/Inertia.lean:80)
  identifies f with this dimension, and `LinearEquiv.finrank_eq` gives equality.
