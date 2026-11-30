# Review note: eight pairs move from the native table to the kernel table

30 November 2026. **Status: IN PROGRESS; reviewed by GPT (section 6): accept with
corrections.** Commits `1b95e84..ed70101` of the branch `enumeration-prototype`:

| commit | what |
|---|---|
| `ff9f5c9` | the header of a statement file says when fields are checked in pieces (remark of `nov-30-review.md`) |
| `58c422d` | five classes generated and built again, with the rules S and C in place of rule S alone |
| `99a5e77` | the move: eight pairs are rows of `Enumeration.table` |
| `ed70101` | the 15 classes of these pairs checked by `native_decide` are deleted |

The rule: G4–G6 and their completion criteria may not be added to, split, renamed, weakened or
replaced without the user's approval; partial work stays IN PROGRESS; GPT reviews before
COMPLETE; the user handles commits. `Enumeration` and `EnumerationNative` are exploratory and
are not G4–G6. `roadmap.md`, `current-milestone.md`, `AGENTS.md`, `CLAUDE.md` and
`Enumeration/Checker.lean` have no change in these commits.

The reviewer does not run the Lean toolchain (`AGENTS.md`); section 3 reports what was built.
The history is in `Nov26.md`, sections 29 to 31.

## 1. What is claimed

- `Enumeration.table_complete : IsCompleteTable table` has 1,050 rows and 24,677 fields (before:
  1,042 and 12,818), with the axioms `propext`, `Classical.choice`, `Quot.sound`. The eight new
  rows are `(n, p)` = (12, 2), (15, 3), (15, 5), (14, 7), (22, 11), (17, 17), (19, 19),
  (23, 23), with 11,859 fields. Their 15 wild classes are the classes of `nov-30-review.md`
  (five of them built again in `58c422d`); their unramified class and their five tame classes
  are checked as everywhere.
- `Enumeration.nativeTable` has the 8 pairs left; `fullTable_complete` is about the same 1,058
  pairs and 1,393,286 fields as before, with 177 axioms of `native_decide` (before: 229);
  `tableKeys_fullTable` still says that every pair is there once.
- The unramified polynomials that only the eight pairs need are in new files
  `Enumeration/UnramMore/Q{p}/Check.lean` and `Enumeration/UnramMore/Q{p}.lean`, in the
  namespace `Enumeration.Unram.Q{p}`. `Enumeration/Unram/Q{p}/Check.lean` has no change, and no
  class was built again (the user's choice (B), `Nov26.md`, sections 30 and 31).
- No general theorem is changed. Hand-written Lean changed: `Enumeration/Coverage.lean`
  (`nativePairs`), and the texts and imports of `Enumeration.lean` and `EnumerationNative.lean`.
- Deleted: the 15 native classes of the eight pairs (`ed70101`), and the 13 table files of the
  native library for the primes 11, 17, 19, 23 (`99a5e77`).

## 2. What to read

- `Enumeration/tools/gen_pairs.py`, the change of `99a5e77`: `LATER_PAIRS`, `NATIVE_PAIRS`,
  `has_unram`, `kernel_unram`, `more_modules`, `write_unram_more`, `has_bound`, and in `main`
  the split between the first file of a prime and `UnramMore`.
- `Enumeration/UnramMore/Q2/Check.lean`, `Enumeration/UnramMore/Q2.lean`, and those of one
  other prime.
- `Enumeration/Pairs/Q2.lean`: `deg12`, `complete12`. `Enumeration/Pairs/Q17.lean`: `deg17`,
  `complete17`, `linked17`, `completeList17`. `Enumeration/Pairs.lean`.
- `Enumeration/TraversalNat.lean`: `isCompleteClass_tot_nb`, `isCompleteList_prime_nb`, used
  in a table for the first time; beside them `isCompleteClass_tot`
  (`Enumeration/CompositeDegree.lean`) and `isCompleteList_prime`
  (`Enumeration/PrimeDegree.lean`).
- `Enumeration/TameCases/Q2.lean`: the class `Q2E3F4` and the new import.
- `Enumeration/Coverage.lean`, `EnumerationNative/Pairs.lean`.
- `Enumeration.lean`, `EnumerationNative.lean`: the texts.
- One class of `58c422d`, for example `Enumeration/Cases/Q7E7F2` (`Check.lean`, one part file,
  the statement file).
- `git diff 1b95e84 ed70101 --stat`: that nothing under `Enumeration/Unram` changed, and what
  changed under `Enumeration/Cases`.

## 3. What was built (reported; the reviewer does not build)

- Before the build of the move, `lake build --no-build` on the 42 classes of
  `Enumeration/Cases` and on the 39 classes then in `EnumerationNative/Cases`: all up to date.
- `lake build Enumeration EnumerationNative`: 170 s, 50 modules built, none of them a class.
  Again after the deletion and the last change of the texts: 70 s, status 0.
- `#eval`: `table` 1,050 rows, 24,677 fields; `listTable` 10 rows, 1,570 fields; `nativeTable`
  8 rows; the eight rows that moved have 5,493, 1,172, 1,012, 654, 2,346, 290, 362, 530 fields.
- `#print axioms`: `table_complete`, `listTable_complete`, `tableKeys_nativeTable`,
  `tableKeys_fullTable`, `Pairs.Q2.complete12`, `Pairs.Q11.complete22`,
  `Pairs.Q23.completeList23`: the three standard axioms. `tableKeys_table`: none.
  `nativeTable_complete`, `fullTable_complete`: these three and 177 of `native_decide`.
- The five classes of `58c422d`: 1.8 hours of file time, at most 1.8 GB for a file; `check`,
  `bound`, `sound`, `complete` of each have the three standard axioms; their statements,
  polynomials, automorphism counts and conjugates were compared with the native classes, which
  were still there (`Nov26.md`, section 29).

## 4. Known gaps, not claimed

- The split of the unramified polynomials over two files is by date, not by mathematics.
- A pair with a class with `e, f > 1` and no file `Link.lean` has no theorem `linked`; that is
  so for five of the eight pairs, (12, 2), (15, 3), (15, 5), (14, 7), (22, 11), as it was in
  the native library. (17, 17), (19, 19), (23, 23) have `linked`.
- The number of fields of `nativeTable` was not evaluated in Lean this time; it is the
  generator's count.
- That the lists are the LMFDB's is not proved, as before. The generator asked the LMFDB on 30
  November for the rows of the 15 classes, for its own checks; the files say 2026-11-21, the
  date of everything that is written into them.
- With the native classes deleted, the tree has nothing to compare the kernel classes with;
  `99a5e77` is the last commit that has them.

## 5. Questions for the reviewer

1. **The eight rows.** In each `complete n` of the eight pairs: are the classes `(e, f)` all
   the pairs with `e f = n`; is each class proved complete by a theorem about the list that
   `deg n` shows, over the unramified polynomial `nu f` that `deg n` shows; is anything about a
   class assumed and not proved?
2. **The two theorems.** Do `isCompleteClass_tot_nb` and `isCompleteList_prime_nb` conclude
   what `isCompleteClass_tot` and `isCompleteList_prime` conclude?
3. **Two files of polynomials.** Can the split change what is proved: a name defined twice, an
   `irred f` about another list than the `nu f` of the entry, a class that reads a polynomial
   from the wrong file?
4. **Coverage.** With `nativePairs` the 8 pairs left, do `tableKeys_table` and
   `tableKeys_fullTable` still say that the two tables together have each of the 1,058 pairs
   once?
5. **The generator.** Can `gen_pairs.py --all` now leave a pair out of both tables without
   saying so, or change `Enumeration/Unram/Q{p}/Check.lean` on a later run?
6. **The deletions.** Does anything still import, generate or describe as present a deleted
   file?
7. **Claims.** Do the commit messages, `Nov26.md` sections 29 to 31 and the two root files
   claim more than the files support? The root files changed their status from READY FOR
   REVIEW (25 November) to IN PROGRESS (30 November); is that, and everything else here,
   within the roadmap contract?

## 6. The review

By GPT (Codex CLI, reasoning effort high, read-only, without the Lean toolchain), 30 November
2026, on the commits `1b95e84..ed70101` and on this note as it was in `3708e99`. The report, as
given (file links shortened):

---

### Findings

**BLOCKING:** None.

**SHOULD FIX**

- `Enumeration/tools/gen_pairs.py:847` defaults the recorded date to today, and `Enumeration/tools/gen_pairs.py:429` rewrites the original `Unram/Q{p}/Check.lean` files on every `--all` run. A later run without `--date 2026-11-21` can therefore change their headers and trigger the class rebuild that the two-file split is meant to avoid. The polynomial selection itself remains separated.

**MINOR**

- `Enumeration/tools/gen_pairs.py:80` says a wrong polynomial makes the build fail. The proofs establish completeness for the lists as written; a different valid representative could pass. They do not prove equality with the LMFDB data.
- `EnumerationNative.lean:6` and `Enumeration.lean:341` call the proved lists “the LMFDB’s lists.” That is their stated source, but the database match is not a Lean theorem, as the review note acknowledges. Wording that separates provenance from the proved claim would be clearer.

### Seven questions

1. **Eight rows.** I read the eight new `deg`/`complete` pairs, the class constructors, and `isCompletePair_of_classes`. Each `efs` contains exactly the factorizations \(ef=n\). Each proof targets the `listed` object and unramified polynomial used by its `deg` entry; its class checks and bounds are supplied by the named theorems. The final three `by decide` obligations establish the factorization coverage and lack of repetition. I found no assumed class completeness. This does not certify that the written lists equal the external database.

2. **Two theorems.** I compared `Enumeration/TraversalNat.lean:275` and its prime-list theorem at line 402 with the older theorems in `CompositeDegree.lean` and `PrimeDegree.lean`. They conclude the same `IsCompleteClass` and `IsCompleteList` statements. Their premises use `NatClassBound` in place of the older trie and target checks; the new bound is proved from those computations in the case files.

3. **Two polynomial files.** I read `UnramMore/Q2` and `UnramMore/Q17`, plus the generator’s module and degree selection. For the eight primes, the added definitions occupy degrees absent from their original files. `irred f` refers to the `nu f` defined in the imported check file; the new `conj4` for \(p=2\) tests the existing `nu4`. I found no duplicate name or wrong-file polynomial use in these rows.

4. **Coverage.** `Enumeration/Coverage.lean:65` lists the eight remaining native pairs. Its `tableKeys_table` and `perm_allPairs`, together with `EnumerationNative/Pairs.lean:47`, state that the combined tables contain each of the 1,058 pairs once. I accept the reported clean checking of these statements.

5. **Generator.** `Enumeration/tools/gen_pairs.py:215` visits every divisor class. Under `--all`, a missing wild class is recorded and printed as “left out” at lines 929–932, so it is not silent. The original `Unram` files *can* change on a later default-dated run, as noted above.

6. **Deletions and case changes.** Git shows **no change** under `Enumeration/Unram` in `1b95e84..ed70101`. Under `Enumeration/Cases`, seven statement files received the corrected “checked in pieces” wording; the five classes `Q7E14`, `Q7E7F2`, `Q17E17`, `Q19E19`, and `Q23E23` were regenerated with S and C and reorganized part files. Git reports 72 modified, 5 added, 12 deleted, and one detected rename there. I found no current Lean import, generator output path, or present-tense source description requiring a deleted native module. Historical design notes still mention those files as past or proposed states.

7. **Claims and contract.** I read the four commit messages, `Nov26.md` §§29–31, the review note, and both roots. The A choice is explicitly superseded by B; the roots correctly say **IN PROGRESS**, not COMPLETE. Counts and build and axiom results agree with the reported checks and the row structure, subject to the stated unevaluated native field count. Git shows no change to the roadmap, current milestone, AGENTS, CLAUDE, or checker files. No milestone or completion criterion was added, split, renamed, weakened, or replaced. The two provenance wording issues above are the claim corrections I recommend.

**Not checked:** I ran no Lean toolchain or generator, made no file changes, did not query the LMFDB, and did not independently recompute all certificate results, axiom counts, or every source-data comparison. I relied on section 3 for compilation.

**Verdict: ACCEPT WITH CORRECTIONS.** This review preserves the roadmap’s indivisible-milestone rule; partial work remains **IN PROGRESS** until its stated criteria and review are complete.

---

### What was done about it

- *SHOULD FIX, the generator can write the first files again.* Right: `write_unram` wrote
  `Enumeration/Unram/Q{p}/Check.lean` on every run, and a run with another `--date` would have
  changed its header, which is enough for Lake to check every class with f > 1 again. Corrected
  in `gen_pairs.py`: a file of `Enumeration/Unram` that exists is not written; the script
  compares what it would write with what the file has below its header, for every prime
  before it writes anything, and stops if they differ (`--rewrite-unram` writes them anyway).
  Tried: `--all --date 2099-01-01` changes no file under `Enumeration/Unram` (and the headers
  of 100 other generated files, which no class imports); `--all --date 2026-11-21` then gives
  the committed tree byte for byte; `gen_pairs.py 2:2,4`, which would shorten the first file
  of `ℚ_2`, stops with a message and writes nothing; `--native …` gives the committed files.
- *MINOR, "a wrong polynomial makes the build fail" in `gen_pairs.py`.* Corrected: the theorems
  are about the lists as they are written; a list that is not complete or has a field twice
  fails; that the lists are the LMFDB's is not proved. (The sentence of `gen_link.py` is about
  the test `linksOK` and stands.)
- *MINOR, "the LMFDB's lists" in the two root files.* Corrected in both: the lists are
  generated from the LMFDB, the theorems are about the lists as written, and that they are the
  LMFDB's is not a theorem. Built again: 70 s, status 0, only the two root files.

The user, on the report of this: "Ok. Fix the hazard as you proposed". The trials were run
again, with `--native` and another date as a fifth (no file of `Enumeration` changes). Asked
whether to commit them, the user: "Sure. Please commit and push". The corrections are the
three commits after `3708e99`; the reviewer has not seen them.
