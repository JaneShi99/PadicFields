# Instructions for agents

This repository proves in Lean 4 that lists of `p`-adic fields from the LMFDB are complete.
Read `debrief.md` first, then `README.md`. The current state is in the docstrings of
`Enumeration.lean` and `EnumerationNative.lean`; the dated notes in the root are history.

## For every agent

- **Reading needs no build.** `lake build` builds the three default libraries only. Build
  `Enumeration` (about 90 hours of one core) or `EnumerationNative` only when asked to.
- **Limit memory.** A Lean check here can take all the memory of a machine. On Linux with
  systemd, `scripts/run_capped.sh COMMAND...` runs a command under 6 GB.
- **Do not edit `Enumeration/Checker.lean` or `Enumeration/Statement.lean`.** Every kernel
  check depends on them: a change repeats about 90 hours.
- **Do not edit a generated file by hand.** A file whose header names a generator command is
  written by `Enumeration/tools`: change the generator.
- **Trust.** No `sorry`, no new axioms, `native_decide` only in `EnumerationNative`.
  `scripts/EnumerationAudit.lean` checks this.
- **Name a case by its pair `(n, p)`** and a class by `(e, f)`.

## Direction

The aim is every pair by the kernel alone. Today 1,050 pairs are, and 8 use `native_decide`:
`(n, p) = (16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3), (20, 5), (21, 7)`.
No work on these is under way; it starts on the author's word.

- One verified checker and data, not a proof script per case.
- Methods are combined through one designed interface, not by patches for single cases.
