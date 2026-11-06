# GeneralMassFormula

Reusable Lean library (see `lakefile.toml`) for the general mass formula of a nonarchimedean local
field, kept apart from the case-specific classifications in `Cases/`.

- Namespace: `GeneralMassFormula`.
- One file per step of the table of the general-mass-formula milestone, imported from
  `../GeneralMassFormula.lean`:

| Step | File |
| --- | --- |
| G1 | `EmbeddingCount.lean` |
| G2a | `LocalFieldExtension.lean` (spike: local-field structure on a finite extension) |
| G2b | `DegreeFormula.lean` (`e f = [E : K]` over a general local field; the ring of integers is local and complete) |
| G2c | `Unramified.lean` (the embedded unramified `K_f`) |
| G2d | `BaseCompatibility.lean` (`𝒪[K_f] = integers K_f`, `q(K_f) = q^f`) |
| G3a | `Discriminant.lean` (`discIdeal` = discriminant of an integral basis) |
| G3b | `DiscriminantTower.lean` (general algebra: the tower formula for discriminants, reduction modulo the maximal ideal, multiplicities in a DVR) and `DiscriminantScaling.lean` (`d(E/K) = f d(E/K_f)`) |
| G4 | `Transport.lean` (Serre over `K_f` moved to the `(e, f)` partition over `K`) |
| G5 | `Partition.lean` (the partition formula and its degree-`n` sum) |
| Part 2 completeness | `Completeness.lean` (completeness from matching mass, in degree `n` and in the `(e, f)` partition) |

- G6, the test on the quadratic extensions of `ℚ₃`, and the classification of that case from the
  mass `5/6` are case code: `Cases/Q3Deg2/MassTest.lean` and `Cases/Q3Deg2/Completeness.lean`.
- The library imports the reusable local-field theory of `PadicFields` (`Invariants`: `e`, `f`
  are isomorphism invariants; `AdicComplete`: completeness and locality lemmas). No module here
  imports anything from `Cases`; `scripts/ImportBoundary.lean` checks this.
- Build: `lake build GeneralMassFormula` (also part of `lake build`).
- `LocalFieldExtension.lean` is adapted from the Tau Ceti project
  (`TauCeti/NumberTheory/LocalField/FiniteExtension/Basic.lean`, Copyright 2026 The Tau Ceti
  contributors, Apache License 2.0); the attribution is kept in that file's header.
