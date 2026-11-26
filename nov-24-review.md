# Review note: the native library and the whole table

24 November 2026, updated 25 November. **Status: COMPLETE.** See the review in section 7.
All 1,058 pairs: 1,042 by the kernel (commit `ccf2c7c`, unchanged), 16 by `native_decide`
(this note).

The rule: G4–G6 and their completion criteria may not be added to, split, renamed, weakened or
replaced without the user's approval; partial work stays IN PROGRESS; GPT reviews before
COMPLETE; the user handles commits. `Enumeration` and `EnumerationNative` are exploratory and
are not G4–G6.

The design is `nov-24-native-design.md` (with the design review, section 7); the measurements
are `nov-19.md`, sections 25 to 30. Sections 2 and 3 below were written for the first eight
pairs (commit `040e840`); the other eight were added with the same generators and no change to
any hand-written file.

## 1. What is claimed

- `Enumeration.table_complete` is as before: 1,042 pairs, 12,818 fields, axioms `propext`,
  `Classical.choice`, `Quot.sound`. No file that it depends on was edited or generated again.
- `Enumeration.tableKeys_table` (new, no axioms): the rows of `table` are those of the pairs
  (n, p), 1 ≤ n ≤ 23, p < 200 prime, each once, without the 16 pairs of `nativePairs`.
- `Enumeration.nativeTable_complete` (new): the 16 pairs of `nativePairs`, 1,380,468 fields.
- `Enumeration.fullTable_complete : IsCompleteTable (table ++ nativeTable)` (new): 1,058 rows,
  1,393,286 fields; the three standard axioms and 229 of `native_decide` (39 static checks,
  190 ranges).
- `Enumeration.tableKeys_fullTable : (tableKeys (table ++ nativeTable)).Perm allPairs` (new):
  the rows are those of the pairs (n, p), 1 ≤ n ≤ 23, p < 200 prime, each once; the three
  standard axioms.

## 2. What to read

By hand, in `Enumeration` (kernel-checked, nothing existing imports them):

- `Enumeration/Rows.lean`: `decodeLine`, `decodeRows`, `decodeNums`, `decodeCodeRows`. These
  are part of what a theorem of the native library states: `listed` is what they return on the
  text. They do not check the text.
- `Enumeration/Ranges.lean`: `checkTargets_drop_of_take`, `checkTargets_of_drop_zero`.
- `Enumeration/Coverage.lean`: `primesBelow200`, `allPairs`, `mem_allPairs`, `tableKeys`,
  `nativePairs`, `tableKeys_table`, `perm_allPairs`.
- `lakefile.toml`: the stanza of `EnumerationNative`.
- `EnumerationNative.lean`: what the library is and what it trusts.

Tools:

- `Enumeration/tools/native.py` (new): the paged download and the writers of a native class.
- `gen_case.py`, `gen_rel.py`: `--native`, `--ranges`; the statements `sound` and `complete`
  are now one function for both modes (`field_statements`).
- `gen_pairs.py`: `--native`; the library written is a parameter (`LIB`, `ROOT`);
  `write_unram_native`, `write_native_table`; `poly_lines`, `conj_lines`, `irred_lines` shared
  by both modes.

Generated, in `EnumerationNative/` (353 files, 55 MB, of which 52 MB are the text of the three
pairs coded D). One class is enough to read, for
example (15, 3) class (3, 5): `Cases/Q3E3F5/Data1.lean`, `Check.lean`, `Range1.lean`,
`Range2.lean`, `Cases/Q3E3F5.lean`; then `Unram/Q2/Check.lean` (new polynomials and
conjugates), `Pairs/Q2.lean`, `Pairs.lean`.

## 3. Points for the reviewer

1. **The statement is about decoded text.** In `Check.lean`, `listed := List.flatten
   [decodeRows rows1, …]`. Is that acceptable as the statement of a list? `classOK` checks
   every polynomial of the list (length, reduced codes, Eisenstein, different exponent) and
   the mass formula, so a wrongly decoded list cannot pass; but the reader sees text, not a
   Lean list. `#eval` shows the list.
2. **One `native_decide` for the static checks.** `static` proves a conjunction; the kernel
   takes it apart (`Bool.and_eq_true_iff`) into `classOK_listed`, `trieOK_listed` and, for
   f > 1, `conjOK_conjs`.
3. **Ranges.** `range k` states `checkTargets … t ((ws.drop t).take k) = true`, the last one
   `checkTargets … t (ws.drop t) = true`; `check` is `checkTargets_of_drop_zero` of the chain
   of `checkTargets_drop_of_take`. The offsets are literals, and the kernel checks `t + k`
   against the next offset by computation.
4. **The trie is computed.** `trie := mkTrie … listed`; `trieOK` is still checked, natively.
5. **`dynlibs` on the new library.** `+Enumeration.Checker:dynlib` and
   `+Enumeration.Rows:dynlib` are loaded when the files of `EnumerationNative` are elaborated,
   so the interpreter calls the compiled functions. `precompileModules` on `Enumeration` would
   do the same and make Lake check every file again (measured on a model; `nov-19.md` section
   27). Lake's source: `Lake/Build/Module.lean`, `computeModuleDeps`.
6. **The files of a prime are written again when a pair is added** (a departure from the
   design review, point 3, which proposed files by prime and residue degree). In the native
   library no class file imports `EnumerationNative/Unram`, `TameCases` or `Pairs`: the wild
   classes take their unramified polynomials from `Enumeration`, which has every degree below
   n. So adding a pair builds again a few small files and no computation of `native_decide`.
   Is that enough, or are the separate files wanted?
7. **Lake builds a shared library twice** when several files ask for it at once, and one of
   the two fails. Building the two libraries alone first avoids it
   (`EnumerationNative.lean`, "Building"). Seen once.

## 4. What was checked

- `lake build Enumeration EnumerationNative`: all 9,876 jobs up to date (25 November).
- After every step, `lake build --no-build Enumeration`: all jobs up to date (9,514, then
  9,517 with the three new files; only the root file was built again).
- The kernel modes of the generators give the existing files byte for byte:
  `gen_case.py 7 7 --budget 40 --date 2026-11-21`, `gen_rel.py 3 3 2 --budget 40 --date
  2026-11-21`, `gen_pairs.py --all --date 2026-11-21`, each followed by `git status`.
- The native path against the kernel: the 16 wild classes of the 8 pairs coded B, in the
  native format on a scratch project, are all accepted (83 s of CPU; the kernel took 72.9
  hours). Nothing of this is in the library.
- Counts by `#eval`: `nativeTable` 16 rows, 1,380,468 fields; `table` 1,042 rows, 12,818
  fields; together 1,058 rows, 1,393,286 fields, the number of rows of `lf_fields`.
- `#print axioms`: `table_complete`, `tableKeys_nativeTable` and `tableKeys_fullTable` the
  three standard axioms; `tableKeys_table` none; `fullTable_complete` the three and 229 named
  `X.static._native.native_decide.ax_1_1` or `X.range k._native.native_decide.ax_1_1`.
- The paged download: a class of 3,936 rows in four pages gives the same rows as in one; the
  largest class, 765,088 rows in 16 pages, passed the count.
- The memory of a range, on the first and the last fields of each class coded D, before the
  run (`nov-19.md`, section 29): 2.0 GB for (16, 2) class (16, 1), no cost of the lookup by
  index (design review, point 4).
- No line over 100 characters outside the text of the data; no linter warning in the new
  files but the header warning that every file of `Enumeration` has.

## 5. Times

The trees of the 16 pairs: 37.4 hours of CPU, 9.8 hours on the clock with 4 jobs, in three
runs: 1,727 s for the eight small pairs coded C (1,770 s estimated), 37,116 s for the five
large ones (38,700 s estimated), 95,734 s for the three coded D (about 97,000 s from samples
of 48 fields per class). `nov-19.md`, sections 28 to 30.

## 6. Not done

- The kernel does not check the trees of the 16 pairs. Moving the 13 pairs coded C to the
  kernel is a later goal by the user's decision; not started.
- The `coeffs` link for the classes with e, f > 1 (461 pairs have it: the 458 of the kernel
  table and (17, 17), (19, 19), (23, 23)).
- That the files hold the LMFDB's rows is checked by the generators (labels, counts, the
  different exponents, `coeffs` for f = 1), not by Lean.

## 7. Codex review, 25 November

**Accepted at `f23e6ad` for the full 1,058-pair enumeration.** I inspected the source and
relied on Claude's reported clean build and axiom output. `fullTable_complete` establishes
completeness and uniqueness within each row. `tableKeys_fullTable` establishes coverage of
every requested degree and prime, with each pair appearing once. Together they cover the
reported 1,393,286 fields. [Table proofs](EnumerationNative/Pairs.lean)

I counted 39 static checks and 190 range checks in the generated source. In every wild
class the ranges start at zero, meet at consecutive offsets, and end with the entire
remaining suffix. Across those classes I counted 1,380,425 polynomial rows, each with a
corresponding weight. The generator pages by label and checks uniqueness and the database
count. Agreement with the retrieved LMFDB records is a generator check. The Lean theorems
classify the fields represented by the decoded entries. [Generator](Enumeration/tools/native.py)

The per-prime layout resolves the rechecking concern. The expensive wild-class checks do
not import the new per-prime tables, and the new conjugate certificates are available to
the tame proofs. One documentation correction remains in the library overview. Its
“if and only if” claim about the kernel is too broad. `tableKeys_fullTable` itself lives
in `EnumerationNative` and uses only the standard axioms. The 229 extra native axioms
belong to the proof of `fullTable_complete`. [Library overview](EnumerationNative.lean)

The 1,058-pair target was reviewed as one indivisible milestone. G4–G6 and their fixed
completion criteria retain their approved scope. The user handles commits.
