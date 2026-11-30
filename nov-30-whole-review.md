# Review note: the whole state of the enumeration, 30 November 2026

30 November 2026. **Status: READY FOR REVIEW; reviewed by GPT (section 7): accept with
corrections, which are made.** The branch
`enumeration-prototype` at commit `9089c7a`, with the changes of the working tree that
section 3 lists (not committed when it was reviewed; committed after it, section 7).

The rule: G4–G6 and their completion criteria may not be added to, split, renamed, weakened or
replaced without the user's approval; partial work stays IN PROGRESS; GPT reviews before
COMPLETE; the user handles commits. `Enumeration` and `EnumerationNative` are exploratory and
are not G4–G6. `roadmap.md`, `current-milestone.md`, `AGENTS.md`, `CLAUDE.md` and
`Enumeration/Checker.lean` have no change since `f23e6ad` (25 November).

The reviewer does not run the Lean toolchain (`AGENTS.md`); section 4 reports what was built.

## 1. The target, and what is claimed

**The target.** The user, on 30 November, after the move of eight pairs to the kernel: "i think
we're dong for now. get GPT to review. i'll bring this up later at a workshop, to see how we
could continue." So the target of this review is the state as it stands, all 1,058 pairs
`(n, p)` with `n ≤ 23` and `p < 200`: 1,050 by the kernel alone and 8 with `native_decide`.
The same day the user put off: the rules "C on a basis" and U ("we can skil the C and U rules
for now"), and one build from a clean clone ("a TODO for the future").

**The theorems** (`scripts/EnumerationAudit.lean` pins the statements):

- `Enumeration.table_complete : IsCompleteTable table`: 1,050 pairs, 24,677 fields. Axioms:
  `propext`, `Classical.choice`, `Quot.sound`.
- `Enumeration.listTable_complete : IsCompleteListTable listTable`: 10 pairs of prime degree,
  1,570 fields, each field by one polynomial over `ℤ_p`. The same three axioms.
- `Enumeration.nativeTable_complete : IsCompleteTable nativeTable`: 8 pairs, `(n, p)` =
  (16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3), (20, 5), (21, 7), 1,368,609 fields. The
  three axioms and 177 of `native_decide`: the static checks of each of 24 wild classes and
  153 ranges of fields.
- `Enumeration.fullTable_complete : IsCompleteTable (table ++ nativeTable)`: 1,058 pairs,
  1,393,286 fields; the same 180 axioms.
- `Enumeration.tableKeys_table` (no axiom), `Enumeration.perm_allPairs`,
  `Enumeration.tableKeys_fullTable` (the three axioms): the rows of the two tables are those
  of the pairs `(n, p)`, `1 ≤ n ≤ 23`, `p < 200` prime, each pair once.

**What is not claimed.** That the lists are the LMFDB's: they were generated from its table
`lf_fields`, and the theorems are about the lists as written in the files. That the kernel
checks the trees of the 8 pairs of `nativeTable`. That the LMFDB's polynomials over `ℤ`
(column `coeffs`) are linked for every pair: `linked n` exists for 461 of the 1,050 pairs.

## 2. The reviews before this one

| note | state reviewed | verdict |
|---|---|---|
| `nov-20-review.md`, `nov-21-review.md` | checkpoints: (4, 2), then the kernel table as it grew to 1,042 pairs | notes for the reviewer; the state was reviewed as a whole in the next |
| `nov-24-review.md`, section 7 | `f23e6ad`: all 1,058 pairs, 1,042 by the kernel and 16 native | accepted, one correction of wording (`ed35933`) |
| `nov-30-review.md`, section 7 | `ed35933..1b95e84`: the traversal with the rules S and C, fields in pieces, the trie in parts, 15 classes in the kernel | accept with corrections; made |
| `nov-30-move-review.md`, section 6 | `1b95e84..ed70101`: eight pairs move from the native table to the kernel table; 15 native classes deleted | accept with corrections; made in `5db239f`, `fb050cd` |

So every commit up to `ed70101` has been before a reviewer. Not yet: the four commits after it
and the working tree (section 3).

## 3. What is new, and what to read

Commits after `ed70101`:

- `5db239f`: `Enumeration/tools/gen_pairs.py` does not write an existing file of
  `Enumeration/Unram` again (`below_header`, `write_unram`, the loop in `main`,
  `--rewrite-unram`). This answers the SHOULD FIX of `nov-30-move-review.md`.
- `fb050cd`: wording in `Enumeration.lean` and `EnumerationNative.lean`: the theorems are about
  the lists as written. This answers the two MINOR remarks.
- `3708e99`, `9089c7a`: notes only.

In the working tree, not committed when it was reviewed (`git status`, `git diff`):

- `scripts/EnumerationAudit.lean` (new): the statements, the counts and the axioms of the
  tables, each check an error if it fails. Lean counts the fields of the native table here
  for the first time; before, 1,368,609 was the generator's count.
- `scripts/run_capped.sh`, `scripts/guarded_build.py` (new): a memory limit for a command and
  a guarded build. Tools; no proof depends on them.
- `README.md`: a section on the two libraries: what is proved, how to build, how to check, how
  the files were generated.
- `Enumeration.lean`, `EnumerationNative.lean`: the status paragraphs (READY FOR REVIEW, the
  target, the audit, the build from a clean clone as an open item). No import, definition or
  theorem changes.
- `nov-30-comparison.md` (new): a table for a paper, native against kernel for the eight
  pairs that moved. Numbers from the notes and from counts of files; nothing was built for it.
- `.gitignore`: `/lmfdb_cache`, a local folder with the saved answers of the LMFDB.
- `paper_plan.md` (untracked, the user's file): on the user's word, lines marked **[Claude]**
  correct its facts. Not part of the libraries.

The statements themselves are in `Enumeration/Statement.lean` (`IsCompleteList`,
`IsCompleteListTable`, `IsCompleteClass`, `IsCompletePair`, `IsCompleteTable`, `IsLinkedPair`);
the tables in `Enumeration/Pairs.lean` and `EnumerationNative/Pairs.lean`; the coverage in
`Enumeration/Coverage.lean`.

## 4. What was built and checked (reported; the reviewer does not build)

- `lake build Enumeration EnumerationNative` after the change of the two root files: 65 s,
  status 0, `Build completed successfully (10205 jobs)`; only the two root files were built.
  Every other file was built earlier, in parts, between 20 and 30 November, and Lake counts
  it up to date by the hash of its source.
- `lake env lean scripts/EnumerationAudit.lean`: exit 0, about two minutes. Its output:
  `table_complete`, `listTable_complete`, `perm_allPairs`, `tableKeys_nativeTable`,
  `tableKeys_fullTable`: `[propext, Classical.choice, Quot.sound]`; `tableKeys_table`: `[]`;
  `nativeTable_complete` and `fullTable_complete`: the three and 177 axioms of
  `native_decide`, 24 static checks and 153 ranges, of the classes `Q2E10F2` (1 range),
  `Q2E16` (28), `Q2E18` (2), `Q2E20` (12), `Q2E22` (3), `Q2E2F10` (4), `Q2E2F11` (6),
  `Q2E2F8` (1), `Q2E2F9` (2), `Q2E4F4` (2), `Q2E4F5` (16), `Q2E6F3` (2), `Q2E8F2` (10),
  `Q3E18` (8), `Q3E21` (4), `Q3E3F6` (3), `Q3E3F7` (12), `Q3E6F3` (2), `Q3E9F2` (8),
  `Q5E10F2` (3), `Q5E20` (4), `Q5E5F4` (8), `Q7E21` (4), `Q7E7F3` (8).
- The audit was also run on a copy with three checks made wrong (1,051 rows; 152 ranges;
  `nativeTable_complete` asked to be without `native_decide`): three errors, exit 1.
- The fields of the native table, as Lean counts them: (16, 2) 890,111; (18, 2) 2,991; (20, 2)
  314,543; (22, 2) 8,942; (18, 3) 130,647; (21, 3) 10,004; (20, 5) 7,587; (21, 7) 3,784.
- `gen_pairs.py`, after `5db239f`, with the saved answers of the LMFDB: `--all` with another
  date changes no file under `Enumeration/Unram` (and the headers of 100 other generated
  files); `--all --date 2026-11-21` then gives the tree byte for byte; `2:2,4`, which would
  shorten the first file of `ℚ_2`, stops with a message and writes nothing; `--native …` with
  another date changes no file of `Enumeration`, and with `--date 2026-11-24` gives the tree
  byte for byte.

## 5. Known gaps, not claimed

- **No build from a clean clone.** The libraries were built in parts over ten days. Whether one
  build from nothing succeeds as the repository is has not been tried (about 90 hours of one
  core for `Enumeration`, about 36 hours of CPU for `EnumerationNative`).
- **The 8 pairs of `nativeTable`** rest on `native_decide`: Lean's compiler, the C compiler
  and Lean's runtime are trusted for 177 computations. They hold 98.2 % of the fields.
- **The lists and the LMFDB.** Not a theorem. The generators check counts and signs when they
  download (`nov-24-review.md`, section 7).
- **`coeffs`** is linked for 461 pairs.
- **The word for the state of 25 November.** `nov-24-review.md` and `Nov26.md` call it
  COMPLETE after the review of that day; the two root files say it "was READY FOR REVIEW".
  Left as it is: which word applies is the user's to say.
- **The saved answers of the LMFDB** are in a local folder that git ignores (380 MB). Another
  machine regenerates from the LMFDB itself, and gets the same files only while its table is
  unchanged.

## 6. Questions for the reviewer

1. **The claim as a whole.** Read `Enumeration/Statement.lean`. Do `IsCompleteTable`,
   `IsCompletePair`, `IsCompleteClass` and `IsCompleteList` say what `README.md` and the two
   root files say in words: that every extension of degree `n` of `ℚ_p` is isomorphic to
   exactly one field of the row? Is anything in the words stronger than the definitions?
2. **The audit.** Does each check of `scripts/EnumerationAudit.lean` test what its comment
   says? Can it pass while a claim is false: an axiom that is neither standard nor of
   `native_decide` (for example `sorryAx`) counted as one of them, a theorem missing from the
   list that the claims of section 1 need, a count that does not count fields?
3. **The generator.** After `5db239f`, can `gen_pairs.py` still write a file of
   `Enumeration/Unram` that exists, without `--rewrite-unram`? Is everything compared before
   anything is written? Does `below_header` leave out something that Lake would see?
4. **The words.** In `README.md`, the two root files, `nov-30-comparison.md` and the lines
   marked **[Claude]** of `paper_plan.md`: does any sentence claim more than the files
   support, or contradict another (counts, dates, "checked by the kernel", "the LMFDB's
   lists", rule U)? Check some numbers of `nov-30-comparison.md` against the notes it cites.
5. **The chain of reviews.** Section 2 says that every commit up to `ed70101` was before a
   reviewer. Check it with `git log` and the ranges that the notes name. Has any hand-written
   Lean file of `Enumeration` or `EnumerationNative` changed after `ed70101`, beyond the
   texts of the two root files?
6. **The contract.** Is READY FOR REVIEW the right word now: the target named by the user, the
   whole of it implemented, the checks of section 4, and nothing marked COMPLETE by Claude?
   Are `roadmap.md`, `current-milestone.md`, `AGENTS.md`, `CLAUDE.md` and
   `Enumeration/Checker.lean` unchanged since `f23e6ad`? Was any milestone or completion
   criterion added, split, renamed, weakened or replaced?

## 7. The review

By GPT (Codex CLI, reasoning effort high, read-only, without the Lean toolchain), 30 November
2026, on `9089c7a` and the working tree as it was when this note was written. The report, as
given (file links shortened):

---

### Findings

**BLOCKING:** None found.

**SHOULD FIX**

- `Enumeration/Statement.lean:37`: `IsCompleteList`, `IsCompleteClass`, and `IsCompletePair` give every qualifying embedded extension a unique *index*, but do not require every listed entry to generate a field or one entry to generate only one isomorphism class. The audit counts entries. Describe the results as unique representation by an entry, or supply the additional facts before calling the counts distinct fields.
- `scripts/EnumerationAudit.lean:99`: `isNative` accepts any axiom name containing `_native`. `nativeOnly` checks totals and broad `static`/`range` prefixes, but not the exact 24 classes, 153 range names, or the `native_decide` suffix. An ordinary `sorryAx` would fail; a differently named axiom shaped like these names could pass. The claim that all 177 axioms are identified one by one exceeds this check.
- `Enumeration/tools/gen_pairs.py:396`: `below_header` discards import lines as well as prose. A changed expected import would escape comparison even though Lean and Lake see it. Existing `Enumeration/Unram` files are still preserved without `--rewrite-unram`, so this is a safeguard gap, not an observed rewrite.

**MINOR**

- `EnumerationNative.lean:58`: “the whole of the LMFDB’s table `lf_fields`” sounds like a verified database match. The proved coverage is of the repository’s rows; the adjacent caveat and `README.md:38` say the database match is not a theorem.
- `README.md:84`: “never writes an existing file” needs the `--rewrite-unram` exception.
- `nov-30-whole-review.md:68`: Section 3 omits the working-tree edit to `Nov26.md` and untracked `earlyoom.default`, both shown by `git status`. I read the added `Nov26.md` section; it records this handoff and does not change a theorem or roadmap target.

### Six questions

1. **Claim.** I read `Enumeration/Statement.lean:37`, both table files, coverage, the roots, and README. The definitions prove that every degree-\(n\) intermediate field has exactly one representing index in its row, and coverage supplies every requested pair once. The stronger reading that every counted entry is one distinct field is not part of those definitions; see the first finding.
2. **Audit.** I read every check in `scripts/EnumerationAudit.lean:28`. The statement guards pin seven displayed types; the count guards sum entry-list lengths, including native rows. The standard-only checks reject `sorryAx`. The native axiom check has the naming gap above. I accept the reported exit status and failed-check trials; I did not run them.
3. **Generator.** I read `below_header`, both unramified writers, `main`, and commit `5db239f`. Without `--rewrite-unram`, the path to existing `Enumeration/Unram` files only reads and compares them. All those comparisons precede writes of generated Lean files. The comparison omits imports.
4. **Words and numbers.** I read the requested prose, `nov-30-comparison.md:1`, `paper_plan.md:1`, and cited notes. Spot checks agree: native CPU **73 s** for (12,2), **5,076 s** for (22,11), and **6,406 s** total against `nov-19.md` §§28–29; kernel **8,485 s** for (12,1), **19,271 s** for (11,2), and **2.9 GB** peak against `Nov26.md` §28; **21→11 minutes** for (17,17) and **111→16 minutes** for (14,7) class (7,2) against §29. The paper plan’s five groups, S/C use, U prototype, and (3,2) mass example agree with the notes and roots. The provenance and count wording needs the qualifications above.
5. **Review chain.** `git log` confirms `f23e6ad..ed35933`, `ed35933..1b95e84`, and `1b95e84..ed70101` match the named reviews; four commits follow `ed70101`. `git diff --stat ed70101 -- '*.lean'` shows only the two root files, with comment changes. No other hand-written Lean file changed after that review.
6. **Contract.** The user’s “done for now” target is the present 1,050 kernel plus 8 native pairs; section 4 reports clean checking, and Claude marks the state **READY FOR REVIEW**, never **COMPLETE**. That status fits the fixed contract. `git diff --stat f23e6ad -- roadmap.md current-milestone.md AGENTS.md CLAUDE.md Enumeration/Checker.lean` is empty. I found no added, split, renamed, weakened, or replaced milestone or criterion. **The milestone remains indivisible; partial work stays IN PROGRESS until its full criteria are met and reviewed.**

**Not checked:** I ran no Lean toolchain, build, generator, or script; made no file changes; did not read `lmfdb_cache` or `.lake`; and did not independently verify the reported compilation, live LMFDB data, or every generated field and range.

**Verdict: ACCEPT WITH CORRECTIONS.**

---

### What was done about it

- *SHOULD FIX, entries and fields.* Right, and it is the main point of this review.
  `IsCompletePair` says that a field given by an entry has degree `n` and that every extension
  of degree `n` is given by exactly one entry. It does not say that an entry gives a field, or
  that the fields of one entry are all isomorphic, so the 1,393,286 counted are entries. Both
  facts are true of these lists (the polynomials of an entry are irreducible) and neither is a
  theorem about the tables. Of the two ways the reviewer offers, the wording is corrected and
  the facts are not supplied: `Enumeration.lean` has a paragraph "What is counted";
  `EnumerationNative.lean`, `README.md`, the audit and `nov-30-comparison.md` say entries
  where they count; `paper_plan.md` has the point for the paper. `Enumeration/Statement.lean`
  is not touched: every class imports it, and Lake would check all of them again. To supply
  the facts would be new Lean work (a statement in a new file, and something about the
  degrees of the polynomials of each entry, also for the 1.4 million native ones); not
  started, and for the user to decide.
- *SHOULD FIX, the audit accepts any name with `_native`.* Right. Now `isNative` takes only the
  names `T._native.native_decide.ax_…`; the audit lists the 24 classes with the number of
  ranges of each and from them the 177 theorems `X.static`, `X.range k` (`nativeTheorems`),
  and asks for exactly one axiom for each; and it asks of each axiom that it is an axiom
  whose statement is `decide P = true` for the statement `P` of its theorem
  (`statesItsTheorem`). Run: exit 0, 127 s. Two copies made wrong (27 ranges for `Q2E16`;
  every axiom compared with the statement of `Q2E16.static`): errors, exit 1, as wanted.
- *SHOULD FIX, `below_header` leaves out the imports.* Right. The function is now
  `without_comment`: the imports and everything from the namespace on. All 92 files of
  `Enumeration/Unram` have imports, comment and namespace in that order. Tried again: a
  changed import is seen, a changed date is not; `2:2,4` stops and writes nothing; `--all`
  and `--native` with another date change no file of `Enumeration/Unram`, respectively of
  `Enumeration`; with the recorded dates the tree comes back byte for byte.
- *MINOR, "the whole of the LMFDB's table".* Corrected in `EnumerationNative.lean`: as many
  entries as the table had rows when the lists were generated, a check of the generators.
- *MINOR, `README.md` and `--rewrite-unram`.* Corrected.
- *MINOR, section 3 leaves out two things.* Right: `Nov26.md` has a new section 32 (the record
  of this day), and `earlyoom.default` is an untracked file left from the setup of the memory
  limit on 29 November; it is not part of the work and is not to be committed.

After these: `lake build Enumeration EnumerationNative`, 65 s, status 0, the two root files
only; the audit as above. The reviewer has not seen the corrections. They were committed
with the rest of the work of this day on the user's word ("Commit"): the four commits after
`9089c7a`.
