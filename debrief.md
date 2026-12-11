# Debrief (2026-12-10)

For a reader new to this repository, and for a reader's agents.

## The result

`fullTable_complete` (`EnumerationNative/Pairs.lean`): for each of the 1,058 pairs `(n, p)`
with `n ≤ 23` and `p < 200`, a list taken from the LMFDB gives every extension of degree `n`
of `ℚ_p` exactly once. 1,393,286 fields. `tableKeys_fullTable` says the table has every pair
once. No `sorry`.

## What is trusted

- 1,050 pairs, 24,677 fields (`table_complete`): the Lean kernel alone, with `propext`,
  `Classical.choice`, `Quot.sound`.
- 8 pairs, 1,368,609 fields, `(n, p) = (16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3),
  (20, 5), (21, 7)`: their wild classes by `native_decide`, so the compiler is trusted too.
- That the lists are the LMFDB's is how they were generated. It is not a theorem.

## Read in this order

1. `Enumeration/Statement.lean` (168 lines): what "complete list" means.
2. The docstrings of `Enumeration.lean` and `EnumerationNative.lean`: the modules, what is
   proved, what is counted, what is left.
3. `scripts/EnumerationAudit.lean`: the statements, counts and axioms, as checks.
4. `nov-30-comparison.md`: the kernel against `native_decide` on eight pairs.
5. `kernel-lab/README.md`: the plan for the 8 pairs that still use `native_decide`.

## Reading needs no build

`lake build` alone builds the three default libraries. `lake build Enumeration` is about 90
hours of one core, with files that need up to 3.6 GB; opening a file of `Enumeration/Cases`
in an editor starts that file's checks.

## The optimizations

A wild class is checked by walking a tree for each field of the list. A node is a region
around a uniformizer, its children are the `p^f` residues, and a trie of the listed
polynomials says which branches can still hold a root. Three rules cut the tree: S, C and U.

| Rule | What it does | State |
| --- | --- | --- |
| S | makes a leaf as soon as the depth is above the largest slope of the ramification polygon, instead of going down to the different exponent | proved (`Enumeration/RuleS.lean`) |
| C | expands only the children whose deciding digit the trie allows, instead of all `p^f` residues | proved (`Rules.sc_sound` in `Enumeration/RuleCSound.lean`) |
| "C on a basis" | finds those children from the values on a basis over `𝔽_p`, by additivity, instead of testing every residue | prototype, not proved |
| U | at the first level, skips the unit multiples whose first digit the trie does not have | prototype, not proved |

- **Measured.** `(n, p) = (17, 17)`, class `(17, 1)`, 289 fields, compiled: 72.7 s with the
  first checker, 2.76 s with C, 0.29 s with S, 0.14 s with both (`Nov26.md`, section 18).
- **Where S and C are used.** The 15 wild classes of `(n, p) = (12, 2), (14, 7), (15, 3),
  (15, 5), (17, 17), (19, 19), (22, 11), (23, 23)`, in the kernel table: 16.5 hours of kernel
  time together. The 8 pairs with `native_decide` still run the first checker.

Three more changes made the kernel checks fit in time and memory:

- **Lookup by a trie.** One field of `(n, p) = (8, 2)`, class `(8, 1)`, took 59 s and 12 GB
  with a lookup that filtered the list, and about 1 s in an experiment with a trie.
- **A tree in pieces** (`checkTargets_of_plan`). One field of `(n, p) = (7, 7)`, class
  `(7, 1)`, takes more than 13 GB as one computation of the kernel, and 2 GB in 15 pieces.
- **The trie checked in parts** (`trieOK_of_parts`), for the classes with long lists.

## For a reader's agents

`AGENTS.md` has the rules for every agent. `roadmap.md` and `current-milestone.md` belong to
the earlier roadmap, paused since 2026-11-06, not to the enumeration. The dated notes in the
root are history; the two root files above are the current state.

## Open

- The review of the whole state (`nov-30-whole-review.md`).
- One build from a clean clone.
- Moving the 8 pairs above from `native_decide` to the kernel: the aim. Since 2026-12-11 the
  plan and its measurements are in `kernel-lab/README.md` (David Roe); no proofs yet.
- The LMFDB's defining polynomials are linked to the entries for 461 pairs only.
