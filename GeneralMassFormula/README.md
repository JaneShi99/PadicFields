# GeneralMassFormula

Separate Lean library (see `lakefile.toml`) for the general mass formula, kept apart from the
numbered `PadicFields/exampleN.lean` chain of the quadratic `ℚ₃` example.

- Namespace: `GeneralMassFormula`.
- One file per step of the table in `../current-milestone.md`, imported from
  `../GeneralMassFormula.lean` as it lands:

| Step | File |
| --- | --- |
| G1 | `EmbeddingCount.lean` |
| G2a | `LocalFieldExtension.lean` (spike: local-field structure on a finite extension) |
| G2b | `DegreeFormula.lean` (`e f = [E : K]` over a general local field) |
| G2c | `Unramified.lean` (the embedded unramified `K_f`) |
| G2d | `BaseCompatibility.lean` (`𝒪[K_f] = integers K_f`, `q(K_f) = q^f`) |
| G3a | `Discriminant.lean` (`discIdeal` = discriminant of an integral basis) |
| G3b | `DiscriminantTower.lean` (general algebra: the tower formula for discriminants, reduction modulo the maximal ideal, multiplicities in a DVR) and `DiscriminantScaling.lean` (`d(E/K) = f d(E/K_f)`) |
| G4 | `Transport.lean` (Serre over `K_f` moved to the `(e, f)` partition over `K`) |
| G5 | `Partition.lean` (the partition formula and its degree-`n` sum) |
| G6 | `QuadraticTest.lean` (`ℚ₃`, `n = 2`: `5/6`) |
| Part 2 completeness | `Completeness.lean` (completeness from matching mass; the quadratic classification of `ℚ₃` from `5/6`) |

- Results needed from the example chain (e.g. the base-independent locality lemmas of
  `PadicFields.Example15`) are imported from `PadicFields`; nothing in `PadicFields` imports this
  library.
- Build: `lake build GeneralMassFormula` (also part of `lake build`).
- `LocalFieldExtension.lean` is adapted from the Tau Ceti project
  (`TauCeti/NumberTheory/LocalField/FiniteExtension/Basic.lean`, Copyright 2026 The Tau Ceti
  contributors, Apache License 2.0); the attribution is kept in that file's header.
