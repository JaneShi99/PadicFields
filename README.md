# PadicFields

New here? Read [debrief.md](debrief.md) first: the result, what is trusted, and what to read
next.

Lean and mathlib: **4.34.0**.

MassFormula requires a local compatibility patch for this version. See
[dependency notes](dependency-notes.md) for setup, validation, and restoring
the patch on a fresh checkout.

## Layout

Three Lake libraries, with the dependency direction
`Cases → PadicFields, GeneralMassFormula → MassFormula, Mathlib`:

| Library | Root | Contents |
| --- | --- | --- |
| `PadicFields` (reusable) | `PadicFields.lean` | `Qp` (`ℤ_[p] = 𝒪[ℚ_[p]]`, residue field `𝔽_p`, `q = p`), `Eisenstein` (`X² + a` and the fields `ℚ_[p]⟮x⟯`: `e = 2`, `f = 1`), `Invariants` (`e`, `f` are isomorphism invariants), `AdicComplete` (completeness, Hensel lifts, locality), `Quadratic` (`w = 2`), `Panayi/Certificate` and `Panayi/Soundness` (residue-branching certificates and their soundness) |
| `GeneralMassFormula` (reusable) | `GeneralMassFormula.lean` | the `(e, f)` partition mass `1 / (f q^{f(e−1)})`, the degree-`n` mass `∑_{f ∣ n} 1 / (f q^{n−f})`, and completeness from matching mass; see `GeneralMassFormula/README.md` |
| `Cases` (case-specific) | `Cases.lean` | one directory per case; `Cases/Q3Deg2/` is `(p, n) = (3, 2)`, the quadratic extensions of `ℚ₃`, with the classification from the mass `5/6` in `Cases/Q3Deg2/Completeness.lean` (map in `Cases/Q3Deg2.lean`) |

No reusable module imports a case module. Checks, run from the project root after `lake build`:

```bash
lake env lean scripts/ImportBoundary.lean   # the reusable roots reach no `Cases` module
lake env lean scripts/DependencyAudit.lean  # the mass-route theorems avoid the earlier classification
```

## The enumeration libraries (exploratory, 2026-11)

Two more Lake libraries, neither a default target. They prove that lists of `p`-adic fields
generated from the LMFDB (table `lf_fields`) are complete, for the 1,058 pairs `(n, p)` with
`n ≤ 23` and `p < 200`: 1,393,286 fields. They are not part of `roadmap.md`.

| Library | Root | Contents |
| --- | --- | --- |
| `Enumeration` | `Enumeration.lean` | the checker, its soundness, and `table_complete`: 1,050 pairs, 24,677 fields, by the kernel alone (`propext`, `Classical.choice`, `Quot.sound`) |
| `EnumerationNative` | `EnumerationNative.lean` | the other 8 pairs, 1,368,609 fields, their wild classes by `native_decide`; `fullTable_complete` and `tableKeys_fullTable` for all 1,058 pairs |

The theorems are about the lists as they are written in the files; that these are the LMFDB's
lists is how they were generated, and is not a theorem. A theorem says of a row that every
extension of degree `n` of `ℚ_p` is given by exactly one entry of it; the numbers of fields
here are numbers of entries ("What is counted" in `Enumeration.lean`). The two root files say
what is proved and what is trusted; `nov-19.md` and `Nov26.md` are the history, the files
`nov-*-review.md` the reviews.

**Building.** The generated Lean files are in the repository: a build needs neither the
generators nor the network.

```bash
LEAN_NUM_THREADS=2 lake build Enumeration
lake build +Enumeration.Checker:dynlib +Enumeration.Rows:dynlib   # alone, before the next
LEAN_NUM_THREADS=4 lake build EnumerationNative
```

- `Enumeration` is about 90 hours of one core, nearly all of it the kernel; the largest file
  takes 3.6 GB of memory, and two jobs fit a machine with 16 GB. A build that is stopped keeps
  the files that are done.
- `EnumerationNative` was 9.8 hours on the clock with 4 jobs when it had 16 pairs (37.4 hours of
  CPU for the trees, of which 1.8 hours were the eight pairs that have since moved to the
  kernel); a file takes up to 2.0 GB.
- These figures are sums over builds made in parts between 20 and 30 November 2026. One build
  from a clean clone has not been run yet.
- A Lean computation that is larger than expected can take all the memory of the machine.
  `scripts/run_capped.sh COMMAND...` runs a command in a systemd slice limited to 6 GB;
  `python3 scripts/guarded_build.py 2 Enumeration` builds inside it and records the memory of
  each file.

**Checking the result**, after the build (about two minutes; an error if a check fails):

```bash
lake env lean scripts/EnumerationAudit.lean   # statements, counts, axioms of the tables
```

**Generating.** The scripts in `Enumeration/tools` wrote the Lean files of the classes and of
the pairs from the LMFDB (`gen_case.py`, `gen_rel.py`, `gen_link.py` for a class, `gen_pairs.py`
for the tables; each file names its command in its header). To write the tables again as they
are, with the dates that the files record:

```bash
python3 Enumeration/tools/gen_pairs.py --all --date 2026-11-21 --cache DIR
python3 Enumeration/tools/gen_pairs.py --native 2:16,18,20,22 3:18,21 5:20 7:21 \
    --date 2026-11-24 --cache DIR2
```

`--cache` keeps the answers of the LMFDB in a folder and reuses them; without saved answers
the scripts ask the LMFDB, and give the same files only as long as its table has not changed.
`gen_pairs.py` does not write an existing file of `Enumeration/Unram` again unless
`--rewrite-unram` is given: every class with `f > 1` imports one, and Lake would check all of
them again.
