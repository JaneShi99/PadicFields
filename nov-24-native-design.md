# Design note: the 16 pairs left, by `native_decide`

24 November 2026. For review by the user and Codex. **Status: IN PROGRESS; a proposal.**
Nothing in the library is changed by this note: no file of `Enumeration` was edited, and
`lakefile.toml` is as committed. The 16 pairs are not started.

The rule of the project stands: G4–G6 may not be added to, split, renamed, weakened or
replaced without the user's approval; partial work stays IN PROGRESS; GPT reviews before
COMPLETE; the user handles commits. `Enumeration` is the exploratory library of `nov-19.md`
and is not one of G4–G6.

## 1. What is left

Commit `ccf2c7c`: `table_complete` covers 1,042 of the 1,058 pairs, 12,818 fields, all checked
by the kernel. Left are 16 pairs with 1,380,468 fields, in 39 wild classes:

| Group | Pairs (n, p) | Fields | Wild classes |
|---|---|---|---|
| C, small | (12, 2), (14, 7), (15, 3), (15, 5), (17, 17), (18, 2), (19, 19), (23, 23) | 12,504 | 16 |
| C, large | (20, 5), (21, 3), (21, 7), (22, 2), (22, 11) | 32,663 | 11 |
| D | (16, 2), (18, 3), (20, 2) | 1,335,301 | 12 |

The user's decision of 19 November: these are done with `native_decide`; moving C to the
kernel is a later goal and not part of this design.

## 2. What was checked on 24 November

All of it in scratch projects, except one dry run in the repository that built nothing.

**[measured] Precompiling the checker's library makes Lake check the old files again.** On a
model project with the same structure (the three checker files, a file that imports the
checker, a file that imports that file): with `precompileModules = true` on the library, Lake
rebuilt every file that imports the checker, directly or through another file. Lake's source
says the same: the shared libraries of precompiled imports are part of a file's trace
(`Lake/Build/Module.lean`). In the library that would be the 73 hours of kernel time of
`nov-19.md` section 26.

**[measured] A second library that loads the checker's machine code leaves the old files
alone.** Lake can build the shared library of a single module (`+Module:dynlib`) and a
library can ask for such libraries to be loaded when its own files are elaborated (`dynlibs`).
With

```toml
[[lean_lib]]
name = "EnumerationNative"
dynlibs = ["+Enumeration.Checker:dynlib", "+Enumeration.SplitChecker:dynlib"]
```

- the model's old library stayed up to date, and a `native_decide` on the whole of (8, 2)
  class (8, 1) in the new library took 4.0 s (82 s interpreted; 19,944 s in the kernel);
- in the repository, with this stanza added, `lake build --no-build Enumeration` reported all
  9,514 jobs up to date, and the default targets all 8,974. The stanza was then removed;
  `git diff lakefile.toml` is empty.

**[measured] Compiling the checker to machine code takes about 1.5 s**, once: 1.0 s for
`Checker`, 0.25 s for `SplitChecker`, 0.03 s each to link. (I had estimated a minute.)

**[measured] The static checks cost nothing as machine code.** `classOK` (the list and the
mass formula), `mkTrie` (the trie computed from the list) and `trieOK`:

| Class | Fields | `classOK` | `mkTrie` | `trieOK` |
|---|---|---|---|---|
| (8, 2) class (8, 1) | 1,544 | 2 ms | 7 ms | 6 ms |
| (20, 5) class (20, 1) | 4,565 | 10 ms | 64 ms | 20 ms |
| synthetic, degree 20 | 684,750 | 1.5 s | 34 s | 0.6 s |

All true for the two real classes. (20, 5) class (20, 1) was fetched from the LMFDB for this;
its trees were not run. The synthetic list is that class 150 times over, the size of the
largest D class; it fails the checks by construction and is there for the times only.

**[measured] The list format of the pairs done does not reach the D pairs; text does.** The
same list in three formats: one literal `[[2, 0, …], …]` as now; literals of 256 rows joined;
and text, one row on a line, decoded by a function of three lines (`decodeRows`, section 3.3).

| Class | Fields | Format | Source | Elaboration | Compiled file | Peak memory |
|---|---|---|---|---|---|---|
| (8, 2) class (8, 1) | 1,544 | one literal | 51 KB | 3.0 s | 8.2 MB | 0.8 GB |
| | | literals of 256 rows | 51 KB | 3.5 s | 7.5 MB | 0.7 GB |
| | | text | 31 KB | 0.14 s | 60 KB | 0.5 GB |
| (20, 5) class (20, 1) | 4,565 | one literal | 322 KB | fails after 12 s | | 1.2 GB |
| | | literals of 256 rows | 323 KB | 22 s | 29 MB | 1.8 GB |
| | | text | 208 KB | 0.15 s | 246 KB | 0.5 GB |
| synthetic, degree 20 | 684,750 | text | 31 MB | 1.5 s | 33 MB | 0.7 GB |

The one literal fails with the elaborator's time limit (200,000 heartbeats). Literals cost
about 6 KB of compiled file per field, so (16, 2) would need over 5 GB. As text, a list of
the size of the largest D class is read in 1.5 s and decoded in 1.5 s.

**[measured] The proposed files, end to end, on the model.** (8, 2) class (8, 1) with the list
as text, the trie computed by `mkTrie`, the static checks in one file (0.16 s) and the trees
in two ranges of 772 fields in two files, built side by side (2.3 s and 2.9 s; 3.1 s on the
clock). Axioms of a range: `propext`, `Classical.choice`, `Quot.sound` and
`check0._native.native_decide.ax_1_1`.

**[proved, in a scratch file against the library]** The lemma that puts ranges together
(section 3.4), with axioms `propext`, `Quot.sound`.

**Not checked.** No tree of a class with n ≥ 15 has been run in any mode; the 2 CPU-days of
`nov-19.md` section 25 are still an extrapolation. The text format for classes with f > 1
(one more separator) is not tested. The download of 1.38 million rows is not tested.

## 3. The design

### 3.1 One interface: the Boolean facts of a class

The theorems of the library already take a class as Boolean equations and nothing else:

```lean
theorem isCompleteClass_tot (a : ℕ)
    (hclass : classOK (natBase p c) p 1 c n listed ws = true)
    (htrie : trieOK (natBase p c) c n listed trie = true)
    (hcheck : checkTargets (natBase p c) c n fuel [id] trie listed 0 ws = true) :
    IsCompleteClass p n 1 (listed.map fun phi => Entry.ofNat [a] (phi.map fun b => [b]))
```

and for f > 1, `isCompleteClass_rel` with `conjOK`, `classOK` and a `ClassBound`, which
`classBound_of_checkTargets` gives from `trieOK` and `checkTargets`. For the 1,042 pairs done
the kernel proves these equations (`decide +kernel`, the trees in pieces). For the 16 pairs
`native_decide` proves the same equations. So:

- no theorem of the library changes, and no new mathematics is needed;
- the checker is the one whose soundness is proved; `Checker.lean` stays frozen;
- a pair is assembled as now: `isCompletePair_of_classes`, then a row of a table;
- the unramified class and the tame classes of the 16 pairs stay in the kernel, as in every
  other pair (irreducibility test, power test).

What differs is only who evaluates the three or four equations of each wild class.

### 3.2 Two libraries

- `Enumeration`: as it is. Everything in it is checked by the kernel, and `table_complete`
  keeps its three standard axioms. No existing file is generated again. Two small files are
  added, which nothing existing imports: the decoder of section 3.3 and the lemma of section
  3.4. The only existing file edited is the root `Enumeration.lean` (two imports and the
  status), which no file imports.
- `EnumerationNative`: everything that rests on `native_decide`, and only that: the 16 pairs.
  It imports `Enumeration`. Its stanza in `lakefile.toml` is the one of section 2, with the
  decoder's module added to `dynlibs`.

The boundary of trust is then the boundary of a library: a statement is kernel-checked if and
only if it is in `Enumeration`.

### 3.3 The data: text

For a class with f = 1, the list is written one polynomial on a line, the coefficients of
`1, x, …, x^(e-1)` in decimal, separated by spaces, 4,096 rows to a string and at most 65,536
rows to a file:

```lean
def rows1 : String := "2 0 0 0 0 0 8 0
34 0 0 0 0 0 8 0
…"
```

decoded by (new file `Enumeration/Rows.lean`, no imports):

```lean
def decodeLine (s : String) : List Nat := (s.splitOn " ").map String.toNat!
def decodeRows (s : String) : List (List Nat) := (s.splitOn "\n").map decodeLine
```

and `listed := List.flatten [decodeRows rows1, …]`, `ws` likewise. The trie is not written
out: `trie := mkTrie … listed`, and `trieOK` checks it as now.

- The statement of a class is about `listed`, as now. What `listed` is, is fixed by the text
  and the decoder; `#eval` shows it. `classOK` checks every decoded row (length, reduced
  codes, Eisenstein, different exponent), so a badly decoded row cannot pass.
- The LMFDB labels, which are comments in the files of the pairs done, are not in the text.
- **[estimated]** Size, at 2.5 to 3 bytes for a number as measured: about 43 MB for (16, 2),
  19 MB for (20, 2), 7 MB for (18, 3), 3 MB for the 13 C pairs: about 70 MB of text in all,
  against 422 MB in the list format.

### 3.4 The trees of a class, in ranges of fields

One `native_decide` runs on one thread and cannot be resumed. So the fields of a class are
divided into ranges, one theorem in one file for each, and Lake runs the files side by side
and keeps the ones that are done:

```lean
theorem check3 : checkTargets (natBase 2 c) c 16 fuel [id] trie listed 131072
    ((ws.drop 131072).take 65536) = true := by native_decide
```

They are put together by a lemma that needs nothing about the length of `ws` (new file in
`Enumeration`; proved in scratch from the existing `checkTargets_append`):

```lean
theorem checkTargets_drop_of_take {ws : List ℕ} {t k : ℕ}
    (h₁ : checkTargets Bs c e fuel twists trie listed t ((ws.drop t).take k) = true)
    (h₂ : checkTargets Bs c e fuel twists trie listed (t + k) (ws.drop (t + k)) = true) :
    checkTargets Bs c e fuel twists trie listed t (ws.drop t) = true
```

The number of ranges of a class is chosen from its estimated time, about 20 CPU-minutes to a
range; ranges have equal numbers of fields. A range that turns out long costs time on the
clock and nothing else. The last range of a class is the whole rest, `ws.drop t`, so that it
is the second premise of the lemma as it stands (section 7, point 5; the model was run so).

### 3.5 The files of a class, a pair, a prime

For (16, 2) class (16, 1), as an example:

| File | Content | Checked by |
|---|---|---|
| `EnumerationNative/Cases/Q2E16/Data1.lean`, … | the rows as text | (data) |
| `EnumerationNative/Cases/Q2E16/Check.lean` | `listed`, `ws`, `trie`; the static checks | one `native_decide` |
| `EnumerationNative/Cases/Q2E16/Range1.lean`, … | one range of fields each | `native_decide` |
| `EnumerationNative/Cases/Q2E16.lean` | `check` from the ranges; `sound`, `complete` | kernel, from the above |

Per prime, as in `Enumeration`: `EnumerationNative/Unram/Q2.lean` (the unramified polynomials
of the new degrees, kernel-checked), `EnumerationNative/TameCases/Q2.lean` (kernel-checked),
`EnumerationNative/Pairs/Q2.lean` (the rows and `IsCompletePair` for (12, 2), (16, 2),
(18, 2), (20, 2), (22, 2)). The static checks of a class are one `native_decide` of a
conjunction, from which `classOK_listed`, `trieOK_listed` and, for f > 1, `conjOK_conjs`
follow in the kernel. Then:

```lean
theorem nativeTable_complete : IsCompleteTable nativeTable            -- the 16 pairs
theorem fullTable_complete : IsCompleteTable (table ++ nativeTable)   -- all 1,058 pairs
```

the second by the existing `IsCompleteTable.append` from `table_complete`.

**The unramified data.** Each of the 16 pairs needs one new unramified polynomial, of degree
n; the smaller degrees exist (checked against `Unram/Qp.lean` for the eight primes). The new
ones go into the new files above. `Unram/Qp/Check.lean`
is not written again, so the classes with f > 1 already done are not checked again (the open
point of `nov-19.md` section 24).

*Corrected after the review (section 7, point 3).* The polynomials are not all: a tame class
also needs the conjugates of `t` at its residue degree and their certificate `conjOK_nu f`,
and the library has these only for the residue degrees of the tame classes done. Eight tame
classes of the 16 pairs lack one; six certificates are missing, for (p, f) = (2, 4), (2, 6),
(3, 9), (5, 10), (7, 7), (11, 11). They go into new files, one for a prime and a residue
degree, kernel-checked.

### 3.6 The generators

The same three generators, with the method of a pair read from one table (kernel or native):
`gen_pairs.py` writes the per-prime files of a native pair into `EnumerationNative`;
`gen_case.py` and `gen_rel.py` get a mode that writes text, the static theorems and the
ranges instead of the trie, the plans and the pieces. Run again, they must give the files of
the 1,042 pairs done byte for byte; that is checked before anything is built.

### 3.7 What is trusted

- For the 1,042 pairs: as now, the kernel and the three standard axioms.
- For the 16 pairs, in addition: Lean's compiler, the C compiler of the toolchain, Lean's
  runtime, and that the shared library is the one built from the checked source (Lake tracks
  it). In Lean 4.34 each use of `native_decide` adds an axiom of its own, so
  `#print axioms fullTable_complete` will list one axiom for the static checks of each class
  and one for each range: 39 classes, and about 160 ranges if a range is 20 CPU-minutes
  **[estimated]**.
- Not trusted: the generators, the LMFDB's lists, the plans. A wrong list fails the checks.

### 3.8 The run

**[estimated]** About 2 CPU-days for the trees (`nov-19.md` section 25), seconds for the rest.
With ranges as separate jobs, 6 jobs and about 2 GB for a job (section 5), that is roughly
8 to 10 hours on the clock, if the estimate holds. A run that is stopped keeps the ranges
that are done.

Order, each step only on the user's word:

1. The 16 wild classes of the 8 B pairs once more, natively, in scratch: minutes. They are
   kernel-checked, so this tests the native path (text, `mkTrie`, ranges) against known
   answers. It is a test only: nothing of it enters the library, and the B pairs stay
   kernel-checked with the three standard axioms.
2. The pilot: the eight small C pairs, about 30 CPU-minutes. The first trees with n ≥ 15, so
   the first test of the estimate. Report.
3. The five large C pairs, about 11 CPU-hours. Report.
4. The three D pairs, about 37 CPU-hours.

## 4. Decisions for the user

| | Question | Proposal |
|---|---|---|
| 1 | Interpreted or machine code? | Machine code, through `dynlibs` on the new library: 16 times faster, and the old files are untouched. It adds the C compiler to what is trusted. |
| 2 | One theorem or two? | Both: `table_complete` stays kernel-only; `fullTable_complete` in the new library covers all 1,058 pairs and carries the new axioms. |
| 3 | The data | Text in Lean files, about 70 MB for the D pairs **[estimated]**. The list format cannot be used for D. This is the user's call under the rule on large files. |
| 4 | The unramified data | New degrees in new files of the new library; nothing existing is written again. |
| 5 | The size of a range | About 20 CPU-minutes: about 200 `native_decide` axioms in all, and a stopped run loses little. One range per class would give 78 axioms (39 static checks, 39 ranges; corrected after the review) and no resuming. |
| 6 | LMFDB labels in the data | Left out of the text. They could be kept as a second text, not used by any proof, for about 20 MB more. |

## 5. Open risks

- The estimate of the trees is extrapolated beyond n = 14; it was right or up to 1.7 times
  too low on the B pairs.
- Memory for a job on the largest classes is measured only for the static part (1.7 GB on
  the synthetic list).
- `mkTrie` took 34 s on the synthetic list, and each range computes it again; with 160 ranges
  that is at most 1.5 CPU-hours.
- The `coeffs` link to the LMFDB's defining polynomials exists for 458 pairs; this design
  does not add it for the 16 pairs.

## 6. Where the checks are

The scratch projects are in a temporary folder and will not survive a reboot; what they
showed is in section 2 and in `nov-19.md` section 27. The lemma of section 3.4, as proved:

```lean
theorem checkTargets_drop_of_take {ws : List ℕ} {t k : ℕ}
    (h₁ : checkTargets Bs c e fuel twists trie listed t ((ws.drop t).take k) = true)
    (h₂ : checkTargets Bs c e fuel twists trie listed (t + k) (ws.drop (t + k)) = true) :
    checkTargets Bs c e fuel twists trie listed t (ws.drop t) = true := by
  have hsplit : ws.drop t = (ws.drop t).take k ++ ws.drop (t + k) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hsplit]
  refine checkTargets_append _ _ t h₁ ?_
  by_cases hk : k ≤ (ws.drop t).length
  · rw [List.length_take, Nat.min_eq_left hk]
    exact h₂
  · have : ws.drop (t + k) = [] := by
      rw [List.drop_eq_nil_iff]
      have := List.length_drop (i := t) (l := ws)
      omega
    rw [this]
    rfl
```

## 7. Codex design review, 24 November

Keep the proposed two-library layout. With the new library stanza in place, Claude reports
that Lake found all 9,514 jobs of the existing `Enumeration` build up to date. The scratch
project also exercised the compiled checker on a known class in 4 seconds. This review relies
on the reported runs and on source inspection. Five points need attention before the bulk run.

1. **Page the LMFDB download.** The shared SQL helper requests at most 100,000 rows by
   default, and the class generator requests a whole class at once. The largest D class
   exceeds that limit. Fetch pages in a stable order with a unique tie-breaker, check that
   each label occurs once, and compare the number retrieved with the database count for that
   class before emitting Lean data. The generator can use the labels for this check even if
   the generated text omits them. See [the downloader and its class query](Enumeration/tools/gen_case.py).

2. **Check which pairs the final theorem covers.** `IsCompleteTable` proves completeness
   for each row present. Omitting a row or repeating one can leave that proposition true.
   Pair `fullTable_complete` with a theorem that the actual keys of `table ++ nativeTable`
   are exactly the degrees 1 through 23 paired with the primes below 200, each once. Prove
   this on the projected keys so checking coverage does not require evaluating the field
   lists. See [the table definition and append theorem](Enumeration/Statement.lean).

3. **Inventory conjugate certificates as well as polynomials.** Eight new tame classes need
   a certificate at a residue degree where the old generator did not emit one. For example,
   degree 12 over ℚ₂ has a tame class with `e = 3` and `f = 4`. Its polynomial `nu4`
   already exists, but its tame proof also needs `conjOK_nu4`. Generate missing conjugates
   and their certificates in new modules keyed by prime and residue degree. This lets later
   D cases reuse the C certificates without rewriting files imported by completed cases.
   See [the conditional generation and tame proof inputs](Enumeration/tools/gen_pairs.py).

4. **Measure lookup cost at D scale.** For target index `t`, `checkTarget` obtains the
   polynomial with `listed.getD t []`. Across 685,000 targets, one lookup per target takes
   about 234 billion linked-list steps. Splitting the targets into ranges still leaves each
   job indexing the full list. Time equal-sized ranges near the beginning and end of a
   D-sized list and measure peak memory before relying on the 8–10 hour forecast. If lookup
   dominates, a new checker can walk the polynomials and weights together, with a proof that
   its result implies the existing check. See [the target lookup and loop](Enumeration/Checker.lean).

5. **Check the entire suffix in the final range.** Use `(ws.drop t).take k` for each
   intermediate range and `ws.drop t` for the last. The final result then supplies the
   suffix premise of `checkTargets_drop_of_take` directly. This avoids asking the kernel
   to reduce the decoded weights to establish that a further drop is empty. Also correct
   decision 5 in section 4. With one static check and one range check per wild class,
   39 classes give **78 native axioms**.

**Indivisible-milestone rule.** The full enumeration target remains 1,058 pairs and its
status is IN PROGRESS. These comments concern implementation and verification within that
target. G4–G6 and their completion criteria remain fixed. Changes to the milestones require
explicit user approval. Claude implements, GPT reviews, and the user handles commits.

## 8. Claude's reading of the review, 24 November

All five points are right, and none changes the layout. Each was checked against the code.

| | Point | Checked | Consequence |
|---|---|---|---|
| 1 | Page the download | `run_sql(sql, limit=100000)` in `gen_case.py`; a class is one query. A short answer could not give a false theorem (`classOK` has the mass formula), but it would fail late. | Pages in a fixed order with the label as tie-breaker; each label once; the number of rows against `COUNT(*)` before any Lean is written. |
| 2 | Which pairs the table covers | `IsCompleteTable` is "for every row of the table"; no theorem says which rows there are. The counts so far (1,042 pairs) are from an `#eval` in scratch. | A theorem that the keys of `table ++ nativeTable` are the 23 degrees times the 46 primes, each once, on the projected keys. It is a gap of the present table as well. |
| 3 | Conjugate certificates | `gen_pairs.py` writes `conjOK_nu f` only for the residue degrees of tame classes (`conj_fs`). Missing for the 16 pairs: (p, f) = (2, 4), (2, 6), (3, 9), (5, 10), (7, 7), (11, 11); eight tame classes. | Section 3.5 corrected. New files by prime and residue degree, kernel-checked. |
| 4 | Lookup by index | `checkTarget` takes `listed.getD t []`, a walk of `t` cells. Measured below. | No new checker is needed for the lookup. Memory of a range on a real D class is still to be measured, on the first and the last range, before the D pairs are run. |
| 5 | The last range; the count of axioms | The model ran the last range as `ws.drop t`; the note did not say so. 39 + 39 = 78 for one range per class. | Sections 3.4 and 4 corrected. |

**[measured] Lookup by index** (point 4), on the synthetic list of 684,750 rows of section 2,
as machine code, 2,000 lookups each: 3 ms at the start of the list, 742 ms in the middle,
1,941 ms at the end. That is about 1.4 ns for a cell. One lookup for every field of such a
class is 2.3 × 10^11 cells, about 5 CPU-minutes; a class with f > 1 may look up once for each
conjugate, so up to f times that. Against the CPU-hours of the trees of a D class this is
small. Not measured: the same with six jobs running side by side.

**Status.** IN PROGRESS; nothing in the library is changed. The rule stands: G4–G6 are fixed
without the user's approval, GPT reviews before COMPLETE, the user handles commits.

## 9. Implemented for the pilot, 24 November

On the user's word the design was built and run on the eight small pairs coded C: results in
`nov-19.md`, section 28; what to review in `nov-24-review.md`. The estimate held: 1,727 s of
CPU for the trees against 1,770 s. Where the build differs from the sections above:

- `dynlibs` holds `Enumeration.Checker` and `Enumeration.Rows`; `SplitChecker` is not needed.
- The unramified polynomials, conjugates, tame classes and pairs of a prime are one file each,
  as in `Enumeration`, not files by prime and residue degree (section 7, point 3): no class
  file of the native library imports them, so writing them again costs seconds.
- Until all 16 pairs are in, the whole table is stated with the list of the pairs it has
  (`tableKeys_nativeTable`); `tableKeys_fullTable` is written when the last pair is.

**Status (25 November).** READY FOR REVIEW: all 16 pairs are done, and with them the whole
table, 1,058 pairs and 1,393,286 fields (`nov-19.md`, sections 29 and 30). The text of the
three pairs coded D is 52 MB, not the 70 MB estimated in section 3.3; the trees of the 16
pairs took 37.4 CPU-hours, not the 48 of the estimate. Not COMPLETE before the review.

