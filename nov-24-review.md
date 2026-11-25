# Review note: the native library and its first eight pairs

24 November 2026. For the reviewer (GPT). **Status: IN PROGRESS.** 1,050 of the 1,058 pairs:
1,042 by the kernel (commit `ccf2c7c`, unchanged), 8 by `native_decide` (this note). Not
started: 8 pairs, 1,367,964 fields.

The rule: G4–G6 and their completion criteria may not be added to, split, renamed, weakened or
replaced without the user's approval; partial work stays IN PROGRESS; GPT reviews before
COMPLETE; the user handles commits. `Enumeration` and `EnumerationNative` are exploratory and
are not G4–G6.

The design is `nov-24-native-design.md` (with the design review, section 7); the measurements
are `nov-19.md`, sections 25 to 28.

## 1. What is claimed

- `Enumeration.table_complete` is as before: 1,042 pairs, 12,818 fields, axioms `propext`,
  `Classical.choice`, `Quot.sound`. No file that it depends on was edited or generated again.
- `Enumeration.tableKeys_table` (new, no axioms): the rows of `table` are those of the pairs
  (n, p), 1 ≤ n ≤ 23, p < 200 prime, each once, without the 16 pairs of `nativePairs`.
- `Enumeration.nativeTable_complete` (new): (n, p) = (12, 2), (18, 2), (15, 3), (15, 5),
  (14, 7), (17, 17), (19, 19), (23, 23), 12,504 fields.
- `Enumeration.fullTable_complete : IsCompleteTable (table ++ nativeTable)` (new): the three
  standard axioms and 50 of `native_decide`.

The theorem that the whole table has every pair once (`tableKeys_fullTable`) is written by the
generator only when all 16 pairs are in; until then `tableKeys_nativeTable` lists the 8.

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

Generated, in `EnumerationNative/` (108 files, 578 KB). One class is enough to read, for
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

- `lake build Enumeration EnumerationNative`: `Build completed successfully (9631 jobs)`.
- After every step, `lake build --no-build Enumeration`: all jobs up to date (9,514, then
  9,517 with the three new files; only the root file was built again).
- The kernel modes of the generators give the existing files byte for byte:
  `gen_case.py 7 7 --budget 40 --date 2026-11-21`, `gen_rel.py 3 3 2 --budget 40 --date
  2026-11-21`, `gen_pairs.py --all --date 2026-11-21`, each followed by `git status`.
- The native path against the kernel: the 16 wild classes of the 8 pairs coded B, in the
  native format on a scratch project, are all accepted (83 s of CPU; the kernel took 72.9
  hours). Nothing of this is in the library.
- Counts by `#eval`: `nativeTable` 8 rows, 12,504 fields; `table` 1,042 rows, 12,818 fields.
- `#print axioms`: `table_complete` and `tableKeys_nativeTable` the three standard axioms;
  `tableKeys_table` none; `fullTable_complete` the three and 50 named
  `X.static._native.native_decide.ax_1_1` or `X.range k._native.native_decide.ax_1_1`.
- The paged download: a class of 3,936 rows in four pages gives the same rows as in one.
- No line over 100 characters outside the text of the data; no linter warning in the new
  files but the header warning that every file of `Enumeration` has.

## 5. Times

The trees of the 8 pairs: 1,727 s of CPU against 1,770 s estimated; pair by pair between 0.6
and 1.2 times the estimate (`nov-19.md`, section 28). 12 minutes on the clock with 4 jobs.

## 6. Not done

- The pairs (n, p) = (20, 5), (21, 3), (21, 7), (22, 2), (22, 11) (about 11 CPU-hours) and
  (16, 2), (20, 2), (18, 3) (about 37 CPU-hours, about 70 MB of text). They wait for the user.
- For them: the conjugates (3, 9), (5, 10), (11, 11); the memory of a range of a real D class
  on its first and last range (design review, point 4); a download of more than 100,000 rows.
- The `coeffs` link for the classes with e, f > 1 (unchanged; 458 pairs, plus (17, 17),
  (19, 19), (23, 23) here).
