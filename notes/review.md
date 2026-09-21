# Review: Part 1, milestone 1

## Independent Claude review

## Verdict

The file successfully establishes the stated milestone goal. The chain of reasoning is mathematically sound and complete for what's claimed:

- Eisenstein's criterion at the maximal ideal of `ℤ_[3]` is correctly formalized (leading coeff a unit, constant/linear coeffs `≡ 0 mod 𝔪`, constant term `∉ 𝔪²`) and correctly instantiated for `a = 3` and `a = 6` (`3∣3, 9∤3` and `3∣6, 9∤6`).
- Gauss's lemma (`irreducible_iff_irreducible_map_fraction_map`) correctly transports irreducibility from `ℤ_[3][X]` to `ℚ_[3][X]`, giving the two `Irreducible (definingPolynomial ·)` theorems.
- These feed `Fact` instances that `AdjoinRoot.instField` needs to produce genuine `Field K`/`Field L` instances, and the ordering of declarations is correct for instance resolution.
- `finrank_K`/`finrank_L` unfold `AdjoinRoot` to the literal quotient `ℚ_[3][X] ⧸ Ideal.span {…}` via `change` (this is definitional, so it genuinely proves dimension of *that* quotient, not just an isomorphic stand-in) and get 2 from `natDegree`.
- Choosing `a = 3, 6` is mathematically apt: `-3 ≡ 3·(nonsquare unit)` and `-6 ≡ 3·(square unit)` mod the unit square classes of `ℤ_3^×`, so these two polynomials do target the two distinct ramified quadratic extensions of `ℚ_3` — the right setup for a later non-isomorphism milestone, even though that's out of scope here.

No sorries, and the reported axiom set (`propext`, `Classical.choice`, `Quot.sound`) is the standard Mathlib baseline, so nothing is smuggled in.

## Follow-up notes (not blockers for this milestone)

1. **`private instance : Fact (Nat.Prime 3)`** is file-scoped, so later milestone files (ramification, valuations, non-isomorphism) building on `ℤ_[3]`/`ℚ_[3]` here will have to re-derive it rather than reuse it. Fine to leave private if each future file is self-contained, but worth a deliberate decision now.
2. There's no comment/lemma recording *why* `3` and `6` (rather than, say, `3` and `12`) were chosen — i.e., that they land in the two different classes of `ℚ_3^×/(ℚ_3^×)²` among the ramified extensions. Since the next milestone needs exactly this fact, a one-line note here would let a milestone-1-only reviewer confirm the pair is well-chosen without redoing the unit-square-class computation by hand.
3. The `AdjoinRoot = literal polynomial quotient` unfolding is done ad hoc inside the `finrank` proofs via `change`. If later milestones want to talk about the quotient ring directly (e.g., to define an extended valuation), they'll need to rediscover the same defeq; a small reusable lemma exposing it would save that work.

## Lean verification

The file and separate field/finite-dimensional instance checks pass Lean 4.34.0.
The four final irreducibility and degree theorems have only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorry` dependency.

Ramification, valuations on the extensions, non-isomorphism, and the mass formula
are later milestones and are not claimed here.

Project integration: `lake build` passed.
