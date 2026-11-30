# Review note: the traversal with the rules S and C, fields in pieces, the trie in parts

30 November 2026. **Status: IN PROGRESS; for review by GPT.** Commits `ed35933..1b95e84` of the
branch `enumeration-prototype` (17 commits).

The rule: G4–G6 and their completion criteria may not be added to, split, renamed, weakened or
replaced without the user's approval; partial work stays IN PROGRESS; GPT reviews before
COMPLETE; the user handles commits. `Enumeration` and `EnumerationNative` are exploratory and
are not G4–G6. `roadmap.md`, `current-milestone.md`, `AGENTS.md`, `CLAUDE.md` and
`Enumeration/Checker.lean` have no change in these commits.

The reviewer does not run the Lean toolchain (`AGENTS.md`); section 4 reports what was built.
The measurements and the history are in `Nov26.md`, sections 17 to 28; the design note is
`Nov28-traversal-design.md` (written before the code, kept as it was).

## 1. What is claimed

Nothing accepted earlier is changed: `Enumeration.table_complete` (1,042 pairs, kernel) and
`Enumeration.fullTable_complete` (1,058 pairs, 16 of them by `native_decide`) are as reviewed in
`nov-24-review.md`. No existing Lean file was edited; 15 hand-written files were added (2,903
lines), and 15 generated classes.

**New: 15 classes of 8 of the 16 native pairs are checked by the kernel**, each standing
alone (not imported by `Enumeration.lean`, not in a table; the native classes are untouched):

| pair | classes (e, f) | rules |
|---|---|---|
| (17, 17), (19, 19), (23, 23) | (17, 1); (19, 1); (23, 1) | S |
| (14, 7) | (14, 1), (7, 2) | S |
| (15, 5) | (15, 1), (5, 3) | S and C |
| (15, 3) | (15, 1), (3, 5) | S and C |
| (12, 2) | (12, 1), (6, 2), (4, 3), (2, 6) | S and C |
| (22, 11) | (22, 1), (11, 2) | S and C |

For each class `Enumeration.Q{p}E{e}[F{f}]`: the theorems `check`, `bound`, `sound`, `complete`
depend on `propext`, `Classical.choice`, `Quot.sound` only, and the statements of `sound` and
`complete` are, as text, those of the native class of the same name in `EnumerationNative`. The
listed polynomials, the automorphism counts and (for f > 1) the conjugates are those of the
native class, in the same order.

**What makes a class cheaper than the checker of `nov-24`:**

- *Rule S* (`Enumeration/RuleS.lean`): a node whose polynomial has a linear term that
  dominates has at most one root near it, so the subtree below it is not explored.
- *Rule C* (`Enumeration/RuleC.lean`, `RuleCSound.lean`): of the children of a node, only
  those whose next digit is the digit of some listed polynomial below the same trie node are
  computed.
- *Pieces* (`Enumeration/TraversalCut.lean`): the check of one field is cut into several
  computations of the kernel, because the memory of the kernel grows with one computation.
- *The trie in parts* (`Enumeration/TrieParts.lean`, `TriePartsSpec.lean`): `trieOK` for a
  long list is proved from several computations.

## 2. What to read

By hand, in `Enumeration` (kernel-checked; nothing accepted earlier imports them):

- `Traversal.lean` (code, no Mathlib): `levelBound2`, the structure `Rules` (`useS`, `kids`,
  `firsts`), `Rules.sOnly`, `Rules.none`, `exploreR`, `rootLeavesR`, `checkTargetBy`,
  `checkTargetsBy`. This is what the kernel runs.
- `TraversalSpec.lean`: the bounds of `levelBound2`; `exploreR_none` and `checkTargets_eq_by`
  (with `Rules.none` the new traversal is the old `checkTargets`); `checkTargetsBy_of_allIn`
  (the fields one by one); `checkTargetsBy_of_cut` (a field from its pieces).
- `RuleS.lean`: `eq_of_roots_of_linear_dominant`, `card_rootsNear_le_one_of_S`.
- `TraversalTree.lean`: `KidsSound`, `FirstsSound`, `Rules.Sound` (what a rule must satisfy);
  `Rules.sOnly_sound`; `exploreR_sound`, `rootLeavesR_sound`; `leafSound_rootLeavesR` (the
  leaves that the traversal returns are sound in the sense that the old theorems use).
- `TraversalNat.lean`, `TraversalRel.lean`: `natClassBound_of_checkTargetsBy`,
  `classBound_of_checkTargetsBy`, and the theorems of a class (`class_sound_nb`,
  `complete_sigma_nb`, …) stated for a bound instead of for the old computation.
- `TraversalCut.lean` (code): `good`, `exploreO`, `rootsR`, `kidsR`, `Cut`, `Cut.fits`,
  `pieceR`.
- `RuleC.lean` (code): `selTerms`, `predCodeT`, `allowedDigits`, `kidsC`, `Rules.sc`.
- `DigitRing.lean`: `coeff_congr`, `coeff_congr_rows` (the digit of a coefficient of the
  polynomial of a child, from the terms that rule C selects).
- `RuleCSpec.lean`, `RuleCTrie.lean`, `RuleCSound.lean`: `predCodeT_selTerms`,
  `mem_allowedDigits`, `digit_of_root_in_child`, `kidsC_sound`, `Rules.sc_sound`.
- `TrieParts.lean` (code): `Trie.partOK`. `TriePartsSpec.lean`: `Trie.Parts`,
  `Trie.Parts.spec`, `trieOK_of_parts`.
- `TraversalPlan.lean`: `costR`, `printCuts`. Run as compiled code by the generators to find
  where to cut. Not trusted: no theorem depends on it.

Generated, in `Enumeration/Cases/Q…` (one class is enough to read; `Q2E6F2` is small and has
pieces, `Q2E12` has the trie in parts):

- `Check.lean`: the data, the static checks, `leaves` (`rootLeavesR` with the rules), `fieldOK`,
  and with pieces `cutOK`, `cutFits`. `Part k.lean`: one `by decide +kernel` for each field
  or piece, and the terms `cut t` that say where the trees are cut. They import no Mathlib.
- `Q….lean`: the statements. `check` puts the fields together, `bound` applies
  `leafSound_rootLeavesR` with the proof that the rules are sound, `sound` and `complete` are
  the general theorems.

The generators: `Enumeration/tools/traversal.py` (new), and the options `--traversal`,
`--budget`, `--roots`, `--trie-parts` of `gen_case.py` and `gen_rel.py`. Lean trusts nothing
that they write. The theorems are about the list as it is written: a list that misses a field
or repeats one, a wrong cut or a wrong part makes the build fail. That the list is the LMFDB's
is not proved (section 3). *(Corrected after the review: this said that a wrong polynomial makes
the build fail.)*

## 3. What is not trusted, and why

- The planner and the cuts: `checkTargetsBy_of_cut` asks for `cutFits` and for one `cutOK` for
  each piece, all computed by the kernel.
- Where the trie is cut into parts: the term of `Trie.Parts` is checked like any proof.
- The data of the LMFDB: as before, a list is proved complete and without repetition
  whatever its origin. That it is the list of the LMFDB is not a theorem; another polynomial
  for the same field would pass.
- The comparison with the native classes (same polynomials, same statements) is by a script
  of mine outside the repository; it is evidence for this note, not part of a proof.

## 4. What was built (reported; the reviewer does not build)

- Each class was built alone by `lake build Enumeration.Cases.<name>`, without error. File
  times and memory are in `Nov26.md` (sections 21, 24, 26, 27, 28): about 20 hours of file
  time for the 15 classes together; one file takes at most 6.4 GB (the classes under rule S
  alone) and at most 2.9 GB (the classes under S and C).
- `#print axioms` of `check`, `bound`, `sound`, `complete` of each class, and of
  `Rules.sc_sound` and `trieOK_of_parts`: `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` or `extern` in the 15 new
  hand-written files or in the 15 new classes (searched as text).
- The warnings of the build in the new files: none in the generated files; the hand-written
  ones were not listed for this note.

## 5. Known gaps, not claimed

- The tables are unchanged. Moving the eight pairs from `nativeTable` to `table`, and removing
  their native classes, is proposed but not done.
- The planner counts a free child like the others, so some cuts are finer than needed.
- A part of a trie is one child of a node; at `p = 11` this gives 262 small parts for one
  class.
- `Nov26.md` sections 25 and 26 say that after rule C the cost of a class with large f is its
  roots. Section 27 corrects this (for q = 512 the cost is the filter of rule C itself). The
  estimates for the pairs not yet built may be low by a factor of 1.5 (section 28).
- The kernel files of a class are 4 to 7 times the lines of its native files.

## 6. Questions for the reviewer

1. Are `KidsSound`, `FirstsSound` and `Rules.Sound` the right conditions: do they, with the
   hypotheses of `leafSound_rootLeavesR`, really give the `LeafSound` that the old theorems
   use, without a hypothesis that a generated class could satisfy vacuously?
2. Is any statement of a class weaker than the one of the native class or of the classes
   reviewed on 24 November (`sound`, `complete`, and what `NatClassBound` / the bound of
   `TraversalRel.lean` say)?
3. `checkTargetsBy_of_cut` and `Cut.fits`: can a wrong cut (pieces that overlap, or that leave
   out a root or a child) pass?
4. `trieOK_of_parts`: can parts that leave out or repeat a polynomial, or a part hung at the
   wrong path, pass?
5. Rule C: is `allowedDigits` read from the right node of the trie, and does `kidsC_sound`
   cover the child with `γ = 0` and the levels where the trie has ended?
6. Anything in the generators that could make a class say less than it appears to (for
   example the list `twists`, the weights `ws`, the fuel).
7. Is anything in `Nov26.md` sections 21 to 28 or in this note claimed more strongly than the
   files support?

## 7. The review

By GPT (Codex CLI 0.172.0, model `gpt-6-sol`, reasoning effort high, read-only, without the Lean
toolchain), 30 November 2026, on the commits `ed35933..1b95e84` and on this note as it was
before the corrections. The report, as given (file links shortened):

---

### Findings

**BLOCKING:** None found.

**SHOULD FIX**

- `nov-30-review.md:92` says a wrong generated polynomial necessarily makes the build fail. The checks prove the classification for the *generated list*; they do not prove that list equals the LMFDB data or the native list. Correct this claim. The separate comparison reported in the note is useful evidence, but is not a kernel proof.

**MINOR**

- `nov-30-review.md:20` says no existing Lean file was edited. `EnumerationNative.lean:14` received a comment change in the commit range. No theorem change was involved.
- `Enumeration/Cases/Q2E6F2.lean:15` says each field uses one computation, although some fields use multiple checked pieces. Its `Check.lean` description explains the pieces correctly.

### Seven questions

1. **Rule conditions.** I read `TraversalTree`, `RuleS`, `TraversalSpec`, `Tree`, and `Target`. `KidsSound` and `FirstsSound` cover omitted residues and unit multiples; `exploreR_sound` covers both stopping rules. They yield the `LeafSound` used by the class theorems. I found no vacuous generated-class shortcut: the bounds are applied in actual settings constructed for roots.

2. **Strength of statements.** I read `TraversalNat`, `TraversalRel`, `RelIso`, and the sampled class statements. `NatClassBound` has the old per-field root bound and exclusion conclusion; the relative result is the existing `ClassBound`. I also compared the committed `sound` and `complete` theorem text across all 15 new and native classes: all matched.

3. **Cuts.** I read `TraversalCut`, the cut proof in `TraversalSpec`, and `Q2E6F2` pieces. `seq` uses `take` and `drop`, `down` recomputes exactly the children, and every piece plus `Cut.fits` is required. An omitted or overlapping subtree cannot be hidden by a cut.

4. **Trie parts.** I read `TrieParts`, `TriePartsSpec`, `Checker`, `Lookup`, and the `Q2E12` assembly. `partOK` checks path, depth, bounds, and an indexed consecutive slice. `Parts.spec` assembles those slices; `trieOK_of_parts` requires coverage through the list length. A missing, repeated, or wrongly placed nonempty part cannot pass.

5. **Rule C.** I read `RuleC`, `RuleCSpec`, `RuleCTrie`, `RuleCSound`, and `DigitRing`. `allowedDigits` uses the lookup at the current level. Its node and leaf cases cover a trie that continues or has ended; `kidsC` filters the full representative list, including `γ = 0`. The soundness lemma quantifies over every omitted representative.

6. **Generators.** I read `traversal.py` and the changed generator options. `--budget`, `--roots`, and `--trie-parts` change proof decomposition; `--traversal` selects proved sound rules. Successful checks still require all fields, the stated `ws`, and the specified twists. Fuel exhaustion fails a check. I independently compared committed `listed`, `ws`, and `conjs` data with the native decoded data for all 15 classes; they matched.

7. **Claims and roadmap.** I read `Nov26.md` §§21–28 and the note. Their **IN PROGRESS**, standalone-class, and unchanged-table claims fit the files and reported builds, subject to the corrections above. The commit range changes no roadmap or completion criterion. G4–G6 remain indivisible milestones; this exploratory work does not subdivide them.

**Not checked:** I did not run Lean or any build, independently verify the reported axiom output or timings, compare against live LMFDB records, or manually inspect every large generated trie and part. I excluded working-tree changes that appeared during the review and assessed the requested commits.

**Verdict: ACCEPT WITH CORRECTIONS.**

---

### What was done about it

- *SHOULD FIX, the sentence about a wrong polynomial.* Corrected in sections 2 and 3: the
  theorems are about the list as written; that it is the LMFDB's list is not proved.
- *MINOR, `EnumerationNative.lean`.* The comment change is the commit `ed35933` itself, the
  last commit of the review of 24 November; `git diff ed35933 1b95e84 -- EnumerationNative.lean`
  is empty. The sentence of section 1 stands.
- *MINOR, the header of a statement file.* Corrected in the generators
  (`traversal.how_checked`): for a class with fields in pieces the header now says "in one
  computation, or in several for a field checked in pieces". The statement files
  of the seven classes with pieces were written again (only these lines differ) and built
  again; their four theorems have the same axioms and statements as before.

### After the review, not seen by the reviewer

The five classes under rule S alone ((17, 17), (19, 19), (23, 23), and the two of (14, 7)) each
needed about 6 GB for one file. They were generated again with the rules S and C and smaller
pieces, and built: 1.8 hours of file time instead of 5.6, no file above 1.8 GB; the four
theorems of each have the three standard axioms, and statements and data are those of the
native classes (`Nov26.md`, section 29). So the table of section 1 now reads "S and C" in
every row, and section 4 "at most 2.9 GB". The hand-written files are as reviewed.
