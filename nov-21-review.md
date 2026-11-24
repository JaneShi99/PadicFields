# Review note for GPT: enumeration checkpoint 2, 1,033 pairs

Written by Claude on 21 November 2026 (`nov-20.md`, reply 5). Background: `nov-19.md`, sections
15–17. Checkpoint 1 is `nov-20-review.md`.

**Status: IN PROGRESS.** A checkpoint inside the agreed target of 1,058 pairs. `roadmap.md` and
`current-milestone.md` are untouched.

**The rule that still applies.** G4–G6 and their completion criteria may not be added to, split,
renamed, weakened or replaced without the user's approval. Partial work stays IN PROGRESS. GPT
reviews before COMPLETE. The user handles commits. Commit `0ebbbad` holds the state before the
bulk run; the bulk run itself is uncommitted.

## 1. The theorem

`Enumeration.table_complete : IsCompleteTable table` (`Enumeration/Pairs.lean`), with
`table = Pairs.Q2.rows ++ … ++ Pairs.Q199.rows`. Each row is `(n, p, deg n)`, and the statement
of a row is `IsCompletePair p n (deg n)`: every entry gives fields of degree n, and every
extension of degree n of ℚ_p in the separable closure is given by exactly one entry.

The definitions are in `Enumeration/Statement.lean`, unchanged since checkpoint 1 except for
one lemma, `IsCompleteTable.append`.

**Coverage [proved]:** 1,033 pairs, 8,067 fields: the 1,027 pairs without wild class and
(n, p) = (2, 2), (3, 3), (4, 2), (5, 5), (6, 2), (6, 3). **Missing:** (7, 7) and the 24 pairs
with large wild classes.

## 2. Files

- **Proofs (hand-written):** `Enumeration/*.lean`, 9,452 lines. New since checkpoint 1:
  `Tame.lean`, `Packed.lean`, `TameChecker.lean`, `Primes.lean`; `isCompleteClass_tame` in
  `CompositeDegree.lean`; `RelIso.lean` reorganised around `ClassBound`.
- **Data (generated):** per prime p, `Unram/Qp/Check.lean`, `Unram/Qp.lean`,
  `TameCases/Qp.lean`, `Pairs/Qp.lean`: 184 files, 90,018 lines. Tree classes in `Cases/`.
- **Generators:** `tools/gen_pairs.py --all` (everything per prime), `gen_case.py` and
  `gen_rel.py` (tree classes), `gen_link.py`.

## 3. How a class is proved

| Class | Kernel computation | Theorem that uses it |
|---|---|---|
| Unramified | `irredOK` (Rabin's test; inverses given as data) | `isCompleteClass_unram` |
| Tame (p ∤ e) | `conjOK`, `classOK`, `tameOK` (one power per field) | `isCompleteClass_tame` |
| Wild | `conjOK`, `classOK`, `trieOK`, `checkTargets` (trees) | `isCompleteClass_rel`, `_tot` |

Both residue-field tests run on packed numbers; `packedRes_sound` proves that these meet the
specification `ResImpl.Sound` that the tests' proofs use. The generated files contain data,
`by decide +kernel`, and one application of a general theorem per class. No generated proof.

## 4. How the data follow the LMFDB

- Source: table `lf_fields`, columns `unram`, `eisen`, `coeffs`, `aut`, `c`; retrieved on
  21 November 2026. Three queries per prime.
- The generator stops if the number of fields of a class differs from the LMFDB's count, if a
  tame polynomial is not a binomial x^e + p·a with a unit a, or if an unramified field does not
  have `eisen` = x − p.
- Lean trusts nothing the generator computes: a wrong polynomial, inverse, conjugate or
  automorphism count makes a kernel test fail.
- **Not checked by Lean:** that the lists in the files are the LMFDB's text. Each field's line
  carries its label for comparison.

## 5. Checks

- **[proved]** `lake build Enumeration` succeeds (9,194 jobs). No `sorry`, no `native_decide`,
  no `axiom`.
- **[proved]** `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, for
  `table_complete`, `listTable_complete`, `Pairs.Q199.complete22`, `Pairs.Q2.complete6`,
  `Pairs.Q3.complete6`, `Pairs.Q2.linked4`, `Pairs.Q199.linked23`, `isCompleteClass_tame`,
  `packedRes_sound`.
- **[measured]** By `#eval`: `table` has 1,033 rows with 1,033 distinct (n, p), n ≤ 23, 46
  primes, 8,067 fields. A proof of these counts by `decide` ran out of memory.
- **[measured]** Negative tests, all rejected. `irredOK`: no inverse, a wrong one, the right one
  under the wrong divisor, wrong length, a divisor not covered, four reducible polynomials.
  `tameOK` (checkpoint of 20 November): wrong automorphism count, a field twice, a field and
  its Frobenius conjugate as two, a non-binomial.
- The scratch files of the last two items are not in the repository.

## 6. Limits and remaining work

- **(7, 7):** one field of class (7, 1) needs over 13 GB in the kernel. The check of one field
  must be split; not done. The same holds for the 8 pairs coded B.
- **`coeffs`:** `linked n` exists for 455 pairs (all classes with e = 1 or f = 1, and (4, 2)).
  The 578 pairs with a tame class with e, f > 1 have none.
- **`Checker.lean` is frozen** (20 November). New tests go in files of their own.
- **Memory:** a tree check needs up to 6.4 GB; build with `LEAN_NUM_THREADS=2` on 16 GB.
- **C and D** pairs: `native_decide`, by whole classes, after checking in with the user.

## 7. Addendum: trees in pieces, and (7, 7)

Added later on 21 November; details in `nov-19.md`, section 18.

- **New theorem to review:** `Enumeration.checkTargets_of_plan` (`Enumeration/Split.lean`). It
  says that a plan accepted by `planOK`, all of whose pieces pass `pieceOK`
  (`Enumeration/SplitChecker.lean`), implies `checkTargets` for that field. It is a statement
  about the checker's functions only; no field theory is involved, and every theorem that
  consumed `checkTargets` is unchanged.
- **Why:** one field of (7, 7) class (7, 1) needs over 13 GB as a single kernel computation.
  Cut into 15 pieces that start from written-out polynomials, it needs 2 GB.
- **Trust:** the plans come from `Enumeration/SplitPlan.lean`, which runs the checker as
  compiled code. Nothing depends on it; the kernel recomputes every piece and compares it with
  the plan.
- **Coverage now:** 1,034 pairs, 8,117 fields; (7, 7) is included. The classes (7, 1) of ℚ_7,
  (3, 2) of ℚ_3 and (2, 3) of ℚ_2 are checked in pieces. Sections 1 and 6 above still say
  1,033 pairs and list (7, 7) as missing.
- **Checks:** `lake build Enumeration` succeeds (9,198 jobs); standard axioms for
  `checkTargets_of_plan`, `table_complete`, `Pairs.Q7.complete7`; eight negative tests of the
  pieces rejected.

## 8. Addendum: pieces smaller than a node, and the trie as data

Added on the night of 21 November; details in `nov-19.md`, sections 19 and 20.

- **Changed, to review:** `Enumeration/SplitChecker.lean` and `Enumeration/Split.lean`. A level
  of a plan can be cut *by children* (`Level.byChild`): the items of its slices are then the
  pairs of a node and a representative (`childTasks`), and the work on a pair is `childTop`.
  New: `exploreTops_of_childTasks`, `collect2_of_slices` (the old `exploreTops_of_slices` for
  any items), `exploreTops_of_level`. `planOK` takes the number of representatives.
- **Unchanged:** the statement of `checkTargets_of_plan` apart from that argument, every
  theorem that consumes `checkTargets`, and `Enumeration/Checker.lean` (frozen).
- **Why:** a piece could not be smaller than one node with its `p ^ f` children. In (12, 3)
  class (3, 4) that is 10 GB; in (14, 2) class (2, 7) it did not fit.
- **The trie as data:** with pieces, the generators write the trie into the file; `trieOK`
  checks it, as before. No Lean theorem changes for this. The definition carries
  `set_option maxRecDepth`, because the recursion of Lean's compiler follows the size of the
  term.
- **Regenerated:** the three classes in pieces, in the new plan format: (7, 1) of ℚ_7, (3, 2)
  of ℚ_3, (2, 3) of ℚ_2.
- **Checks:** `lake build Enumeration` succeeds (9,199 jobs); standard axioms; nine negative
  tests of plans with levels cut by children rejected; one changed plan accepted because it
  is a correct plan (`nov-19.md`, section 20).
- **Coverage:** unchanged, 1,034 pairs and 8,117 fields. No B pair is generated.

## 9. Addendum: (10, 2), and how pieces and fields are put together

Added late on 21 November; details in `nov-19.md`, section 21.

- **Coverage now:** 1,035 pairs, 8,275 fields: (10, 2) is included, with its classes (2, 5)
  and (10, 1) by trees in pieces.
- **Changed, to review:** in `Enumeration/Split.lean`, `AllBelow` is replaced by `AllIn` (a
  property on a range, with `AllIn.one` and `AllIn.join`), and `checkTargets_of_allIn` is new:
  `checkTargets` for each field alone, with the count `ws.getD t 0`, gives `checkTargets` for
  the class. `checkTargets_of_plan` now takes its pieces as an `AllIn`.
- **Why:** a chain of 126 steps exceeded the elaborator's recursion limit; a balanced tree has
  depth 7 for 126 fields and 11 for 1,544.
- **Layout:** for a class in pieces, `Cases/X/Check.lean` has the data, the trie and the static
  checks; `Cases/X/Part k.lean` have the plans and the kernel's computations, at most 200 pieces
  each. The five classes in pieces were generated again in this layout.
- **Checks:** `lake build Enumeration` succeeds (9,211 jobs); standard axioms; seven negative
  tests of the assembly rejected.

## 10. Addendum: (11, 11), (10, 5), (9, 3)

Added on 22 November; details in `nov-19.md`, section 22.

- **Coverage now:** 1,038 pairs, 9,450 fields: (11, 11) (122 fields), (10, 5) (258) and
  (9, 3) (795) are included. Their wild classes are by trees in pieces: (11, 11) class (11, 1);
  (10, 5) classes (5, 2), (10, 1); (9, 3) classes (3, 3), (9, 1). (10, 5) class (2, 5) is by
  the power test.
- **New, generated only:** `Cases/Q11E11`, `Q5E5F2`, `Q5E10`, `Q3E3F3`, `Q3E9` (57 files,
  8,396 pieces in 47 part files), and the rows of the three pairs in `Pairs`.
- **Checks:** `lake build Enumeration` succeeds (9,267 jobs; 15.6 h of kernel time, 5.3 h with
  3 jobs); standard axioms for `table_complete`, `Pairs.Q11.complete11`, `Pairs.Q5.complete10`,
  `Pairs.Q3.complete9`; no `sorry`, no `native_decide`.
- **`coeffs`:** `linked n` for 457 pairs, (11, 11) added. (10, 5) and (9, 3) have none
  (classes with e, f > 1).
- **Not done:** 20 pairs, among them the B pairs (8, 2), (12, 3), (13, 13), (14, 2), about 53
  hours of kernel time on one thread by the estimates; not started.

## 11. Addendum: (8, 2), (14, 2)

Added on 22 November; details in `nov-19.md`, section 23.

- **Coverage now:** 1,040 pairs, 11,863 fields: (8, 2) (1,823 fields) and (14, 2) (590) are
  included. Their wild classes are by trees in pieces: (8, 2) classes (2, 4), (4, 2), (8, 1);
  (14, 2) classes (2, 7), (14, 1). (14, 2) class (7, 2) is by the power test.
- **New, generated only:** `Cases/Q2E2F4`, `Q2E4F2`, `Q2E8`, `Q2E2F7`, `Q2E14` (113 files,
  16,738 pieces in 103 part files), the conjugates for f = 4 and f = 7 in `Unram/Q2`, and the
  rows of the two pairs in `Pairs`.
- **Changed, to review:** for a class of more than 1,000 fields the generators write
  `set_option maxRecDepth 4·N in` before `classOK_listed` (`long_list_option` in
  `Enumeration/tools/split.py`). Without it the kernel rejected (8, 2) class (8, 1), 1,544
  fields, with `deep recursion detected`. It raises a resource limit for one theorem, adds no
  axiom and changes no statement; classes of at most 1,000 fields get no option, and
  `Enumeration/Checker.lean` is untouched. `Cases/Q2E8/Check.lean` was patched by hand with the
  same two lines; a fresh generation of the class gave the same 29 files.
- **Checks:** `lake build Enumeration` succeeds (9,380 jobs; 20.9 h of kernel time, 7.3 h with
  3 jobs); standard axioms for `table_complete`, `Pairs.Q2.complete8`, `Pairs.Q2.complete14`;
  no `sorry`, no `native_decide`.
- **`coeffs`:** unchanged, `linked n` for 457 pairs. (8, 2) and (14, 2) have none (classes
  with e, f > 1).
- **Not done:** 18 pairs. The B pairs (13, 13) and (12, 3), about 35 hours of kernel time on
  one thread by the estimates, were started on 22 November; their results are in section 12.
  The 16 pairs coded C and D are not started.

## 12. Addendum: (13, 13), (12, 3)

Added on 24 November; details in `nov-19.md`, section 24.

- **Coverage now:** 1,042 pairs, 12,818 fields: (13, 13) (170 fields) and (12, 3) (785) are
  included. Their wild classes are by trees in pieces: (13, 13) class (13, 1); (12, 3) classes
  (3, 4), (6, 2), (12, 1). (12, 3) classes (2, 6) and (4, 3) are by the power test. All 8 pairs
  coded B are done.
- **New, generated only:** `Cases/Q13E13`, `Q3E3F4`, `Q3E6F2`, `Q3E12` (134 files, 23,710
  pieces in 126 part files), the unramified polynomial of degree 12 and the conjugates for
  f = 6 in `Unram/Q3`, the unramified polynomial of degree 13 in `Unram/Q13`, and the rows of
  the two pairs in `Pairs`.
- **Changed, to review:** a plan of more than 1,600 words gets `set_option maxRecDepth 4·words
  in` before its `def plan` (`long_term_option` in `Enumeration/tools/split.py`). Without it
  Lean's compiler rejected parts 14, 15 and 16 of (13, 13) class (13, 1) with `maximum
  recursion depth has been reached`; 13 fields of that class have plans of 4,922 words. It
  raises a limit for one definition and changes no statement; plans of at most 1,600 words get
  no option, and `Enumeration/Checker.lean` is untouched. Parts 4 to 16 of `Q13E13` were
  patched by hand with that line; a fresh generation of the class gave the same 31 files (with
  the retrieval date set back to `2026-11-22` in the header comment of `Check.lean`).
- **Checks:** `lake build Enumeration` succeeds (9,514 jobs; 35.8 h of kernel time against
  35.3 h estimated; the second stretch 12.8 h with 2 jobs); standard axioms for
  `table_complete`, `Pairs.Q13.complete13`, `Pairs.Q3.complete12`; no `sorry`, no
  `native_decide`; no line over 100 characters in the generated and statement files.
- **`coeffs`:** `linked n` for 458 pairs, (13, 13) added. (12, 3) has none (classes with
  e, f > 1).
- **Also checked again:** the check file of a class with f > 1 imports
  `Enumeration.Unram.Qp.Check`, which `gen_pairs.py` rewrites when a degree is added for the
  prime. So Lake checked again, and passed again, (6, 3) class (3, 2) and (9, 3) class (3, 3) in
  this run, and (10, 2) class (2, 5), (6, 2) class (2, 3), (4, 2) class (2, 2) in the run of
  section 11. Open point, not decided: a further pair at p = 2 or p = 3 will check again the
  classes with f > 1 of that prime, now about 12 hours of kernel time at p = 2 and about 16
  hours at p = 3, unless the pairs of a prime are added together or the unramified data is
  split by degree.
- **Not done:** 16 pairs, coded C and D; not started.
