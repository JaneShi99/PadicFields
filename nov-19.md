# Verifying the LMFDB p-adic field lists: notes of 19 November 2026

Shared notes between the user and Claude: methods, measurements and estimates as of this date.

**Status: IN PROGRESS.** Exploratory prototype in the `Enumeration/` library. The milestone
targets G4–G6 and their completion criteria are unchanged and may not be added to, split,
renamed, weakened or replaced without the user's approval. The roadmap files are untouched.

Every number carries a label:

- **[proved]**: a kernel-checked Lean theorem in the repository, standard axioms only.
- **[measured]**: timed or counted on this machine (20 cores, 14 GB) with throwaway scripts.
- **[estimated]**: from a cost model; may be off by 3–10× beyond n = 12.
- **[untested]**: an idea nobody has tried.

## 1. Goal and vocabulary

Prove in Lean 4 that the LMFDB's lists of p-adic fields are complete and without repeats. For
each of the 1,058 pairs (n, p), with n = 1..23 and the 46 primes p < 200, every extension of ℚ_p
of degree n must be isomorphic to exactly one listed field. There are 1,393,286 fields.

- **Pair (n, p)**: the extensions of ℚ_p of degree n. Cases are always named by their pair.
- **Class (e, f)**: the fields of a pair with ramification index e and residue degree f; n = e·f.
- **q = p^f**: the size of the residue field. **D**: the different exponent of a field.
- **Unramified**: e = 1. **Tame**: e > 1 and p does not divide e. **Wild**: p divides e.
- The LMFDB gives a field by a polynomial ν of degree f for its unramified part ℚ_p(ζ), an
  Eisenstein polynomial of degree e over ℚ_p(ζ), and its number of automorphisms.

| Kind of class | Classes | Fields | Note |
|---|---|---|---|
| Unramified | 1,058 | 1,058 | one field each |
| Tame | 2,373 | 6,855 | at most 23 fields per class |
| Wild, f = 1 | 31 | 1,156,312 | largest: 765,088 fields in (n, p) = (16, 2) |
| Wild, f > 1 | 34 | 229,061 | |

1,027 pairs have p not dividing n and so no wild class. The other 31 pairs have one.

## 2. The common frame

Two facts give completeness of a class:

1. **Root bounds.** For each listed field t and listed polynomial j, an upper bound on the number
   of roots of j in field t: zero for j ≠ t, so no two listed fields are isomorphic, and w_t for
   j = t, so field t has at most w_t automorphisms.
2. **Mass formula.** The sum of 1/(w_t · q^D_t) over the listed fields equals 1/(f · q^(e−1)).
   Serre's mass formula (in the repository's `GeneralMassFormula`) gives the same value for the
   sum over *all* fields of the class, so nothing is missing and every bound is exact.

Only upper bounds are needed, so no root is ever constructed. The methods below differ only in
how they get the root bounds.

## 3. Wild classes: one tree per field, candidates found in a trie

**The tree.** One run per listed field t, with π a root of its polynomial. Every root of a listed
polynomial in the field is a uniformizer, so the checker walks all uniformizers digit by digit.
A node at depth m is a uniformizer π′ known up to π^(m+1), held as its minimal polynomial χ. Its
children are π′ + γ·π′^(m+1), one per residue γ. At each node:

1. Compute V such that χ(β) has valuation at least V for every uniformizer β in the node's region.
2. A listed polynomial with a root there must agree with χ on its first V digits. This is the one
   mathematical input (Proposition 6.6 (1) of the ANTS XVII paper *Distinguished defining
   polynomials for extensions of p-adic fields*).
3. Look up the listed polynomials that agree: the *survivors*. If there are none, the node is
   dead. If the region can hold at most one root of each survivor and only t survives, it is a
   leaf. Otherwise descend.

The run succeeds if the number of leaves is the LMFDB's automorphism count. For f > 1 there are
f trees per field, one per automorphism of the base. No tree is stored: the kernel recomputes it.

**The trie.** The first checker filtered the whole list at every node, so a class cost quadratic
time. The trie is keyed by the p-adic digits of the coefficients, lowest digits first, so finding
the survivors is one walk down a prefix. The checker validates the trie, and its soundness is
**[proved]** (`Trie.lookup_spec`).

**[measured]** Kernel, (n, p) = (8, 2), class (8, 1), 1,544 fields:

| | List filter | Trie |
|---|---|---|
| Field 0 | 59 s, 12 GB | about 1 s |
| Field 700 | not finished in 600 s | 17 s, 5.5 GB |
| Sample of 16 fields | not run | about 10 s per field |

Both lookups give identical leaves on all 2,468 fields of nine classes with f = 1. Pairs coded A
in section 6 do not need the trie; B pairs do; for C and D it is essential.

**What a tree costs [measured].** Work per node grows with q, since every residue is tried.
Kernel memory grows with the work inside one theorem (about 0.25 GB per second), so each field
gets its own theorem. The kernel is 200–270× slower than Lean's interpreter.

Kernel, wild classes with f > 1, one theorem per field:

| (n, p) | Class (e, f) | Fields | Time | Peak memory |
|---|---|---|---|---|
| (4, 2) | (2, 2) | 10 | 5 s | 0.8 GB |
| (6, 2) | (2, 3) | 14 | 43 s | 1.8 GB |
| (6, 3) | (3, 2) | 21 | 177 s | 4.3 GB |
| (8, 2) | (2, 4) | 22 | 287 s | 6.5 GB |
| (8, 2) | (4, 2) | 256 | 5–36 s per field (8 sampled) | 1–8 GB; one field ran out at 12 GB |

For f = 1 the kernel takes 0.8 s per field in (n, p) = (4, 2) class (4, 1) and 2.3 s in (5, 5)
class (5, 1). Interpreter, whole class: (8, 2) class (4, 2) 28 s; (9, 3) class (3, 3) 13 s;
(10, 2) class (2, 5) 9 s; (12, 2) class (2, 6) 54 s; (12, 3) class (3, 4) 170 s.

**Twelve hard classes** are wild with q ≥ 100. All have e = p, they hold 6,589 fields, and none
was run. They are marked * in section 6.

## 4. The "." pairs: irreducibility test and power test

These 1,027 pairs have only unramified and tame classes. Trees are the wrong tool: 1,263 tame
classes have q > 1,000, up to 199^11. **[measured]** In the interpreter, the tree for (n, p) =
(22, 199) class (22, 1) did not finish in 300 s.

**Unramified class.** The only field is ℚ_p(ζ), so it suffices that ν is irreducible modulo p
(Rabin's test). **[proved]** `irreducible_of_irredOK`: the library's test implies
irreducibility. **[measured]** That test is too slow for large p: p = 199 with all f ≤ 23 was
killed after 208 s at 8.7 GB. On packed arithmetic (below) all 1,012 polynomials with f ≥ 2 take
185 s in total. The packed test is not proved.

**Tame class: the power test, once per field.** All 6,855 tame LMFDB polynomials are binomials
x^e + p·a with a a unit (checked by a query). Let g = gcd(e, q − 1) and χ(a) = a^((q−1)/g) in the
residue field.

- Fields j and t can be isomorphic only if χ(a_j) = χ(a_t)^(p^i) for some i.
- Field t has at most g × #{i < f : χ(a_t)^(p^i) = χ(a_t)} automorphisms.
- The mass condition becomes: the sum of 1/w_t is 1/f.

**[measured]** A Python check reproduces the LMFDB's automorphism counts, non-isomorphism and
mass on all 2,373 tame classes. **None of this is proved or in the library.**

Methods tried:

1. One power per pair of fields and per twist.
2. One power per field; conjugates by further p-th powers.
3. One power per field; then each χ(a) is written as z^r for one fixed root of unity z, and only
   the integers r modulo g are compared.
4. Method 3, with the power computed through a norm to a smaller field.
5. Method 3 on **packed arithmetic**: a residue-field element is one natural number (its
   coefficients in base B, a power of 2 above 2fp²), so a multiplication is one big-number
   multiplication plus a short reduction. The kernel is slow per list element and fast on big
   numbers.

**[measured]** Kernel, worst tame class, (n, p) = (22, 199), class (2, 11), q = 199^11:

| Method | Time (net of 0.9 s start-up) | Memory |
|---|---|---|
| Tree | not feasible | n/a |
| 1. Per pair and twist | over 87 s, killed | 13 GB |
| 2. Per field, conjugates by powers | 8.4 s | 3.1 GB |
| 3. Per field, integers mod g | 4.7 s | 1.8 GB |
| 4. Method 3 with norm shortcut | 1.5 s | 0.9 GB |
| 5. Method 3, packed | 0.2 s | no extra |

**[measured]** Kernel, all 2,373 tame classes, one file per prime, one theorem per class:

| Method | Total time | Peak memory |
|---|---|---|
| 2. Per field, conjugates by powers | 29 min | 3.6 GB |
| 3. Per field, integers mod g | 13 min | 2.0 GB |
| 5. Method 3, packed | 112 s (71 s net of start-up) | 0.8 GB |

The data is about 6 KB per prime, 280 KB in all. Of 84 test inputs, the 12 correct ones passed
and the 72 wrong ones failed (wrong automorphism count, duplicate field, missing field, non-unit
constant).

**Claude's recommendation:** method 5, and packed arithmetic for the irreducibility test too.
**[estimated]** shared proof work, done once: 900–1,350 lines.

## 5. How the methods combine

The final theorem of a class needs only the root bounds of section 2, wherever they come from.
The plan is to state the assembly once against that interface and plug in the irreducibility
test (unramified), the power test (tame) or the tree (wild). Classes that are partly tame and
partly wild, such as e = 6 for p = 2, already work with trees.

## 6. The (n, p) table

Rows are n, columns are p. All 1,058 pairs are covered.

```
 n \ p   2  3  5  7 11 13 17 19 23  29..199
  1      .  .  .  .  .  .  .  .  .     .
  2      A  .  .  .  .  .  .  .  .     .
  3      .  A  .  .  .  .  .  .  .     .
  4      A  .  .  .  .  .  .  .  .     .
  5      .  .  A  .  .  .  .  .  .     .
  6      A  A  .  .  .  .  .  .  .     .
  7      .  .  .  A  .  .  .  .  .     .
  8      B  .  .  .  .  .  .  .  .     .
  9      .  B  .  .  .  .  .  .  .     .
 10      B  .  B  .  .  .  .  .  .     .
 11      .  .  .  .  B  .  .  .  .     .
 12      C  B  .  .  .  .  .  .  .     .
 13      .  .  .  .  .  B  .  .  .     .
 14      B  .  .  C  .  .  .  .  .     .
 15      .  C  C  .  .  .  .  .  .     .
 16      D  .  .  .  .  .  .  .  .     .
 17      .  .  .  .  .  .  C  .  .     .
 18      C  D  .  .  .  .  .  .  .     .
 19      .  .  .  .  .  .  .  C  .     .
 20      D  .  C  .  .  .  .  .  .     .
 21      .  C  .  C  .  .  .  .  .     .
 22      C  .  .  .  C  .  .  .  .     .
 23      .  .  .  .  .  .  .  .  C     .
```

| Code | Pairs | Fields | Best way | Status |
|---|---|---|---|---|
| `.` | 1,027 | 7,843 | Irreducibility test for the unramified class, power test for the rest | Under 1 s and under 1 KB per pair, start-up memory only |
| A | 7 | 274 | Tree for the wild classes | Works with today's checker |
| B | 8 | 4,701 | Tree | Works once each field's check is split to cap memory; under a CPU-day each |
| C | 13 | 45,167 | Tree | Also needs the speed-ups of section 9 |
| D | 3 | 1,335,301 | None in the kernel | Years of CPU; needs the user's decision (section 7) |

In every A–D pair the unramified and tame classes still use the two cheap tests. Only the
classes listed below use trees.

**[estimated]** The 31 pairs with wild classes. Times are single-core kernel CPU. Classes marked
* are the twelve hard ones.

| (n, p) | Fields | Tree classes (e, f) | Source size | Kernel today | After speed-ups | Memory per field | Code |
|---|---|---|---|---|---|---|---|
| (2, 2) | 7 | (2,1) | 1 KB | 1 s | 1 s | 1 GB | A |
| (3, 3) | 10 | (3,1) | 1 KB | 2 s | 1 s | 1 GB | A |
| (4, 2) | 59 | (4,1) (2,2) | 9 KB | 39 s | 18 s | 1 GB | A |
| (5, 5) | 26 | (5,1) | 5 KB | 1 min | 14 s | 1 GB | A |
| (6, 2) | 47 | (6,1) (2,3) | 7 KB | 2 min | 34 s | 2 GB | A |
| (6, 3) | 75 | (6,1) (3,2) | 13 KB | 5 min | 1 min | 3 GB | A |
| (7, 7) | 50 | (7,1) | 11 KB | 8 min | 2 min | 3 GB | A |
| (8, 2) | 1,823 | (8,1) (4,2) (2,4) | 0.4 MB | 6 h | 3 h | 5 GB, one field over 12 | B |
| (9, 3) | 795 | (9,1) (3,3) | 0.2 MB | 4 h | 1.5 h | 16 GB | B |
| (10, 2) | 158 | (10,1) (2,5) | 31 KB | 45 min | 12 min | 12 GB | B |
| (10, 5) | 258 | (10,1) (5,2) | 66 KB | 5 h | 30 min | 42 GB | B |
| (11, 11) | 122 | (11,1) | 38 KB | 3 h | 19 min | 21 GB | B |
| (12, 2) | 5,493 | (12,1) (6,2) (4,3) (2,6) | 1 MB | 3 days | 22 h | 33 GB | C |
| (12, 3) | 785 | (12,1) (6,2) (3,4) | 0.2 MB | 20 h | 3 h | 84 GB | B |
| (13, 13) | 170 | (13,1) | 60 KB | 8 h | 47 min | 44 GB | B |
| (14, 2) | 590 | (14,1) (2,7)* | 0.1 MB | 13 h | 3 h | 89 GB | B |
| (14, 7) | 654 | (14,1) (7,2) | 0.2 MB | 3 days | 4 h | over 100 GB | C |
| (15, 3) | 1,172 | (15,1) (3,5)* | 0.3 MB | 4 days | 10 h | over 100 GB | C |
| (15, 5) | 1,012 | (15,1) (5,3)* | 0.3 MB | 7 days | 9 h | over 100 GB | C |
| (16, 2) | 890,111 | (16,1) (8,2) (4,4) (2,8)* | 277 MB | 5 years | 2 years | over 100 GB | D |
| (17, 17) | 290 | (17,1) | 0.1 MB | 2 days | 3 h | over 100 GB | C |
| (18, 2) | 2,991 | (18,1) (6,3) (2,9)* | 0.8 MB | 10 days | 35 h | over 100 GB | C |
| (18, 3) | 130,647 | (18,1) (9,2) (6,3) (3,6)* | 44 MB | 2 years | 4 months | over 100 GB | D |
| (19, 19) | 362 | (19,1) | 0.2 MB | 4 days | 6 h | over 100 GB | C |
| (20, 2) | 314,543 | (20,1) (10,2) (4,5) (2,10)* | 101 MB | 3 years | 10 months | over 100 GB | D |
| (20, 5) | 7,587 | (20,1) (10,2) (5,4)* | 3 MB | 8 months | 11 days | over 100 GB | C |
| (21, 3) | 10,004 | (21,1) (3,7)* | 3 MB | 1 year | 19 days | over 100 GB | C |
| (21, 7) | 3,784 | (21,1) (7,3)* | 2 MB | 7 months | 8 days | over 100 GB | C |
| (22, 2) | 8,942 | (22,1) (2,11)* | 3 MB | 4 months | 11 days | over 100 GB | C |
| (22, 11) | 2,346 | (22,1) (11,2)* | 1 MB | 5 months | 5 days | over 100 GB | C |
| (23, 23) | 530 | (23,1) | 0.3 MB | 14 days | 18 h | over 100 GB | C |

How to read it:

- **Kernel today**: a cost model fitted to the classes actually timed (n ≤ 9). Seconds per field
  ≈ 0.00088 × q × e^2.5 × (largest D), times 3.75 × f² when f > 1. Nothing with n ≥ 10 was run
  in the kernel.
- **After speed-ups**: divided by a guessed factor of 2 to 40, larger for larger q. The speed-ups
  are untested (section 9).
- **Memory per field**: for an unsplit check, about 0.8 GB + 0.25 GB per second. "Over 100 GB"
  means the check must be split, not that the pair is impossible.
- **Source size**: the Lean data. All trees: about 440 MB, of which 422 MB in the D pairs.
  Everything tame and unramified: under 1 MB.
- **Compiled size [measured]**: about 14 KB per field in today's list format; about the source
  size if the data is stored as packed strings.

## 7. `native_decide` for C and D

`native_decide` runs the checker as a program instead of inside the kernel.

- **Trust.** Two extra axioms, `Lean.ofReduceBool` and `Lean.trustCompiler`: one trusts Lean's
  compiler to run the checker correctly. The proof that the checker is sound stays kernel-checked.
- **Speed.** By default the checker would run in Lean's interpreter. Precompiling the library
  should be faster; the factor 10 below is a guess. *Both points need confirming on a real run.*
- It needs neither memory splitting nor the speed-ups. It does not shrink the data.

**[estimated]** C pairs, CPU time interpreted (kernel estimate ÷ 235):

| (n, p) | Fields | CPU time | | (n, p) | Fields | CPU time |
|---|---|---|---|---|---|---|
| (12, 2) | 5,493 | 20 min | | (23, 23) | 530 | 1.5 h |
| (14, 7) | 654 | 20 min | | (20, 5) | 7,587 | 1 day |
| (15, 3) | 1,172 | 25 min | | (21, 3) | 10,004 | 1.5 days |
| (15, 5) | 1,012 | 45 min | | (21, 7) | 3,784 | 21 h |
| (17, 17) | 290 | 10 min | | (22, 2) | 8,942 | 12 h |
| (18, 2) | 2,991 | 1 h | | (22, 11) | 2,346 | 15 h |
| (19, 19) | 362 | 25 min | | **All of C** | 45,167 | **about 5 days** |

Precompiled, all of C would take about 12 CPU-hours.

**[estimated]** D pairs on this machine:

| (n, p) | Fields | CPU, interpreted | Parallel jobs that fit | Wall-clock, interpreted | Wall-clock, precompiled |
|---|---|---|---|---|---|
| (16, 2) | 890,111 | 8 days | about 6 | 1.3 days | 3 h |
| (20, 2) | 314,543 | 5 days | about 10 | 12 h | 1.2 h |
| (18, 3) | 130,647 | 3 days | about 14 | 5 h | 0.5 h |

- Memory limits the parallelism: each job loads its whole class.
- The data must be packed strings: in list format (16, 2) alone would compile to about 12 GB.
- Downloading and compiling the 422 MB of data is not included.
- Worst case of the model (10×): three weeks interpreted, two days precompiled.

**Claude's recommendation.** The user's decision is item 5 of section 10: `native_decide` for C
and D for now.

- D: `native_decide` is the only route found that finishes.
- C: start on `native_decide`, then move pairs to the kernel, cheapest first. The theorem
  statement is the same either way, so the choice is per pair and reversible. The eight pairs
  under 2 h above are realistic kernel targets (about 4.5 kernel CPU-days after speed-ups). The
  other five (about 54 kernel CPU-days) probably stay on `native_decide`.
- Moving C to the kernel raises the kernel-checked share from 0.9 % to 4.2 % of the fields, and
  from 1,042 to 1,055 of the 1,058 pairs.

## 8. State of the Lean library

- **[proved]** `complete_sigma`: a list of Eisenstein polynomials of degree e over ℚ_p that passes
  the checker represents every totally ramified extension of degree e exactly once. Seven
  instances, all with f = 1: (n, p) = (2, 2), (4, 2), (6, 2), (2, 3), (3, 3), (6, 3), (5, 5).
- **[proved]** (added after 19 November) The unramified class: if ν passes the irreducibility
  test, every extension of degree f and residue degree f is ℚ_p(ζ). And four whole pairs with
  prime n: (n, p) = (2, 2), (2, 3), (3, 3), (5, 5). Their theorem `complete` says: every extension
  of ℚ_p of degree n is generated by a root of exactly one of the listed polynomials, which are
  the LMFDB's defining polynomials.
- **Layout (added 20 November).** A pair now costs two declarations plus one row of a table,
  with one theorem `table_complete` for all rows; unramified polynomials are stored once per
  prime; the lookup structure is computed from the list instead of written out. **[measured]**
  The seven class data files went from 1,477 to 600 lines and from 50 KB to 27 KB, for 2–5 %
  more kernel time. Still to do for long lists: polynomials packed into strings.
- **[proved]** (20 November) Classes with f > 1 and the first composite pair. `relComplete`: a
  list of Eisenstein polynomials over ℤ_p[ζ] that passes the checker, with the tree walked once
  per conjugate of ζ, represents every extension with ramification index e and residue degree f
  exactly once. And **(n, p) = (4, 2) is complete**: 59 fields in the classes (e, f) = (1, 4)
  [1 field], (2, 2) [10], (4, 1) [48]; theorem `Pairs.Q2.complete4`. Kernel-checked, standard
  axioms only. Details in section 13.
- **[proved]** (20 November, later) One table and signed coefficients: all five pairs are rows
  of `table_complete`, with the LMFDB's integers, among them x − p for the unramified fields.
  And the link to the LMFDB's single defining polynomial for all 59 rows of (4, 2):
  `Pairs.Q2.linked4`. Details in section 14.
- Not done: tame classes with f > 1 (the power test), so no other composite pair yet.
- Git: branch `enumeration-prototype`. The step for (4, 2) was committed on 20 November as
  `250200c`. The work of section 14 is uncommitted and builds.
- The experiment scripts are in a temporary folder that a reboot clears. By the user's choice
  they are not committed.

## 9. Untested ideas

1. **Split one field's check** into several theorems to cap kernel memory. Needed from B up.
2. **Skip dead children** (second half of Proposition 6.6). Counted, not implemented: child
   polynomials computed would drop from 83,000 to 25,226 in (n, p) = (8, 2) class (8, 1), and
   from 51,914 to 8,055 in (9, 3) class (9, 1).
3. **Linear solve for the hard classes.** At a node the surviving residues satisfy a linear
   equation over 𝔽_p in f unknowns; solve it instead of trying all p^f residues.
4. **Packed arithmetic for trees**, and **packed strings for the data** with a verified decoder.

## 10. Decisions

Made by the user:

1. Per-field trees with a verified checker, closed by the mass formula.
2. Prototype in a separate library; roadmap files untouched until (n, p) = (4, 2) works end to end.
3. Tame classes do not use trees.
4. No generated per-case proofs; ask before very large Lean files or long computations.

Made by the user late on 19 November, after these notes were first written:

5. **Trust base.** `native_decide` for both the C and the D pairs for now. Everything else stays
   kernel-checked. Moving C to the kernel is a future goal, not to be started unless the user
   says so explicitly.
6. **Done** means all 1,058 pairs in the LMFDB's own presentation (unramified polynomial plus
   Eisenstein polynomial), in stages: (n, p) = (4, 2) end to end; then the 1,034 pairs coded `.`
   and A in the kernel; then B in the kernel and C, D by `native_decide`. The link to absolute
   polynomials is a separate later target, to be costed first.
7. **Order.** The unramified class and the step from classes to a whole pair come first, which
   completes (n, p) = (2, 2), (3, 3), (5, 5), (2, 3). Then the remaining items for f > 1 up to
   (4, 2). Then the power test.
8. **Engineering.** Memory splitting, and packed arithmetic for the irreducibility and power
   tests. Dead-child skipping, the linear solve and packed trees are postponed.
9. **Process.** Prototype until (n, p) = (4, 2) is complete; then review; the checker is frozen
   before any long run. Claude tells the user before scaling up.

The pause of 19 November (no coding, estimates only) ended with these decisions.

Made by the user on 20 November:

10. Do (n, p) = (4, 2) now with each field given by the LMFDB's pair (unramified polynomial,
    Eisenstein polynomial); adapt the statement later. The link to absolute polynomials stays
    out of this step.

Made by the user on 20 November, in `nov-20.md` (the reply at its end):

11. One table of `IsCompletePair` rows with the LMFDB's integer coefficients; the one-polynomial
    theorems for prime degree stay as additional results.
12. Completeness is proved in the (unramified, Eisenstein) form first. The link to `coeffs` is
    piloted on (n, p) = (4, 2); extending it is a future goal.
13. The roadmap files stay untouched while the refactor milestone awaits review. The stages of
    decision 6 are review checkpoints inside one target of 1,058 pairs.
14. The D pairs: full coverage by `native_decide` has priority. Whole classes (e, f) are the
    units of proof, and a complete class may be reported as a partial result.

Open:

1. The cost of the link to absolute polynomials beyond (4, 2) (section 14 has the pilot's cost).
2. Whether any C pair moves to the kernel later.

## 11. Corrections to earlier claims

- "Pairs with short lists are easy" was wrong: tree cost grows with q.
- The first tame test was per pair of fields; the per-field test replaced it.
- "About a CPU-week" for the D pairs under `native_decide` is now 16 CPU-days interpreted, or
  1–2 precompiled.
- "Nine of the 13 C pairs contain a hard class" should read eight; the ninth is the B pair
  (n, p) = (14, 2).

## 12. The p^f branching: findings of 20 November

A second agent studied the cost of trying all q = p^f residues at each node (section 3). Python
experiments only; nothing here is proved in Lean or in the library.

- **Method: solve for the residues.** At a node, the first digit in which a child can differ is
  the parent's digit minus P(γ), where P is an additive polynomial read off the parent
  (Proposition 6.6 (2) of the ANTS XVII paper, arXiv:2606.01453). So the residues γ that can
  survive for a listed polynomial solve one equation P(γ) = c. In the twelve hard classes P has
  one or two terms and the equation has 0, 1 or p solutions, found with about f·log p
  multiplications. No hints and no extra data.
- **A sharper leaf test**, found on the way, cuts the depth of the trees. It helps every wild
  class, not only the hard ones.
- **[measured]** All twelve hard classes (6,589 fields) pass in Python in 26 CPU-seconds. Child
  polynomials computed: 52.5 million by brute force, 6,714 with both changes. The brute and the
  pruned tree give identical leaves on eight hard classes in full and on samples of the other
  four. In (n, p) = (8, 2) class (8, 1) the children drop from 83,000 to 6,724.
- **[estimated]** Kernel time for the twelve hard classes: about 1,180 CPU-days today, about 1.8
  with both changes. Proof work: 900 to 1,500 lines; the digit identity is the hard part.
- **Consequence, not a decision:** the C pairs might become feasible in the kernel. The user's
  decision of 19 November (C and D by `native_decide` for now) stands until changed.

## 13. (n, p) = (4, 2) end to end: what was added on 20 November

**The statement.** For composite n each field is an *entry*: an unramified polynomial ν and an
Eisenstein polynomial φ over ℤ_p[t]/(ν), as in the LMFDB's columns `unram` and `eisen`.
`IsCompletePair p n classes` says: every entry gives fields of degree n, and every extension of
degree n of ℚ_p is ℚ_p(ζ, x), with ν(ζ) = 0 and φ(x) = 0, for exactly one entry. Three things
differed from the LMFDB's text when this section was written. All three were settled later the
same day (section 14):

- coefficients are natural numbers, so the unramified field's entry has x + 2 where the LMFDB
  has x − 2 (both roots lie in ℚ_2);
- pairs of prime degree still use the earlier statement (one polynomial per field) and are the
  rows of the table; (4, 2) is stated on its own;
- nothing links an entry to the LMFDB's single absolute polynomial.

**The proof for f > 1**, in the order of the files:

| File | Lines | What it proves |
|---|---|---|
| `Conjugates.lean` | 269 | Every root of ν in the base is, modulo p^c, one of the f checked conjugates; roots congruent modulo p are equal. |
| `RelIso.lean` | 624 | An isomorphism onto ℚ_p(ζ, x) moves ζ to a conjugate; the tree started from the polynomial twisted by that conjugate counts the image of the other root. So: fields of a checked class lie in the class, are pairwise non-isomorphic, and have at most the claimed automorphisms. |
| `RelDiscriminant.lean` | 273 | The discriminant exponent is at most f times the checker's bound. |
| `RelComplete.lean` | 210 | With the mass formula: the class is complete. |
| `CompositeDegree.lean` | 298 | The three kinds of class in one form, and all classes of a degree together. |

1,674 lines of proofs. The library is now about 8,460 lines of Lean.

**[measured]** Kernel time for class (2, 2) of (4, 2): about 5 s for 10 fields, two trees per
field. The five new proof files take about 1.6 minutes to compile, once.

**Negative tests [measured]**, all rejected by the checker: only one conjugate given; a wrong
conjugate; one field removed (the mass fails); a wrong automorphism count; a duplicated
polynomial. With the list {x² + 4t·x + 2, its Frobenius conjugate} the tree of the twist finds
the second polynomial, and the tree without twist does not: the twists do real work.

**Per pair, from now on.** A composite pair costs one list `deg n` (one line per class) and one
theorem of about eight lines; a class with f > 1 costs a data file (one line per field) and a
statement file of about 50 lines, both generated by `gen_rel.py`.

## 14. The statement adapted, and the link to `coeffs`: 20 November, later

Asked for by the user in `nov-20.md`. A note for the reviewer is in `nov-20-review.md`.

**One table, signed coefficients [proved].** `table_complete` has five rows, (n, p) = (2, 2),
(2, 3), (3, 3), (4, 2), (5, 5), with 105 fields. Entries have integer coefficients. The checker
keeps natural numbers; its lists are read as integers, and a lemma says this changes nothing.

**Signs in the LMFDB [measured].** Over all 1,393,286 rows: no `unram` and no `eisen` with e > 1
has a negative coefficient, and every `eisen` with e = 1 is x − p. So the only negative numbers
are the 1,058 unramified entries, and the generators refuse no row.

**The link to `coeffs` [proved]** for all 59 rows of (4, 2): the LMFDB's single polynomial over ℤ
generates exactly the fields of the same row's (unramified, Eisenstein) pair. With completeness:
every extension of degree 4 of ℚ_2 is generated by a root of exactly one of the 59 polynomials.

- For e = 1 and for f = 1 the polynomial is ν, respectively φ, and nothing is computed.
- For the 10 rows with (e, f) = (2, 2) it is not a formal identity. For 8 rows `coeffs` is φ with
  t replaced by x and x by ν(x); for rows `2.2.2.4a2.1` and `2.2.2.4a2.2` that formula gives the
  other row's `coeffs`. The LMFDB's data are right; the formula is not a definition.
- **Method.** One approximate root per row (four numbers). The kernel checks Newton's condition
  on it. One proof, written once, turns this into a root that generates the field.

| | |
|---|---|
| New proofs | 794 lines (`Link.lean`), 73 lines of checker |
| Data | one line of `coeffs` and one line of approximate root per field |
| Kernel time, 10 rows | 1.3 s including 0.9 s of start-up **[measured]** |
| Negative tests | exchanged polynomials, wrong root, wrong coefficient, wrong degree: all rejected |

**Limits.** The search for the approximate root tries all p^f residues at each digit, and the
test uses the precision of the class. Both are fine for (4, 2) and need work for large classes.

## 15. One assembly for all classes, and the power test: 20 November, evening

Asked for by the user: continue with the two cheap tests, and combine the methods by a plan, not
case by case. The plan is in `notes.md`.

**One assembly [proved].** A class (e, f) is complete if its list passes the static check
`classOK` and has *root bounds* (`ClassBound`): for each field and each conjugate of ζ, a bound
on the roots of every listed polynomial. Trees and the power test both produce root bounds;
isomorphisms, automorphisms, discriminants and the mass formula are derived once from them.

**The power test [proved]** for tame classes (p ∤ e, binomials x^e + p·a), for every f including
f = 1. One power χ(a) = a^((q−1)/g) per field in the residue field, g = gcd(e, q − 1); a root of
polynomial j in field t forces χ(a_j) to be a conjugate of χ(a_t), and then there are at most g
roots.

**(n, p) = (4, 3) is complete [proved]**, the first pair by the power test: 5 fields, classes
(1, 4), (2, 2), (4, 1). `table_complete` now has six rows and 110 fields.

| | |
|---|---|
| New proofs | 535 lines (`Tame.lean`), 69 lines of checker; `RelIso.lean` reorganised |
| Kernel, (4, 3) | under 0.1 s per class beyond start-up **[measured]** |
| Kernel, the three hardest tame classes, list arithmetic | 16.8 s and 3.2 GB in one file **[measured]** |
| Irreducibility test in the library, p = 199 | f = 12: 23 s, 6.4 GB; f = 23: 59 s, 13.3 GB; f = 20: out of memory **[measured]** |

**Consequences.** The power test does not need packed arithmetic. The irreducibility test is
the bottleneck for large p^f: it computes an inverse by a power for every proper divisor of f.
Not done: that test with the inverses as hints, the packed arithmetic, and the report of sizes
and times before many pairs are generated. No link to `coeffs` for (4, 3) yet: its class (2, 2)
has no `Link.lean`.


## 16. The irreducibility test with given inverses, and packed numbers: 20 November, night

Asked for by the user ("continue as you'd like", after section 15): the remaining items of the
plan in `notes.md`.

**Rabin's test with given inverses [proved].** `irredOK` now takes, for each maximal proper
divisor d of f, the inverse of t^(p^d) − t as data and multiplies once, instead of computing a
power for every proper divisor. It runs on any implementation of the residue field
(`ResImpl`), and `irreducible_of_irredOK` needs only the specification `ResImpl.Sound`.

**Packed numbers [proved].** `packedRes`: an element of 𝔽_p[t]/(ν) is one natural number, its
coefficients in a base B > 2fp²; a product is one product of natural numbers and a short
reduction. `packedRes_sound` (`Enumeration/Packed.lean`, 479 lines): it meets the
specification. The generated files use it for Rabin's test and for the power of the power
test.

**One hypothesis for all classes.** The class theorems take "ν is irreducible modulo p", not a
particular test. The unramified data of a prime is `Unram/Qp/Check.lean` (data and kernel
tests) and `Unram/Qp.lean` (`irred f`). `Enumeration/Primes.lean` holds the instances for the
primes below 200.

**[measured]** Kernel, the largest unramified polynomial, p = 199 and f = 23 (times include
0.9 s and 0.8 GB for the start of Lean):

| Test | Time | Memory |
|---|---|---|
| Power for every proper divisor, lists (section 15) | 59 s | 13.3 GB |
| Given inverses, lists | 25 s | 7.2 GB |
| Given inverses, packed numbers | 1.2 s | 0.8 GB |

With lists and given inverses, f = 20 takes 16 s and 5.0 GB and f = 12 takes 4 s and 1.5 GB.

**[measured]** Kernel, the three hardest tame classes in one file ((22, 199) classes (2, 11)
and (11, 2), (22, 197) class (22, 1)): the conjugates (`conjOK`) 3.1 s and 1.2 GB; the power
test 9.5 s and 3.2 GB on lists, 5.4 s and 1.9 GB on packed numbers. What remains is list
arithmetic modulo p² for the conjugates, not the power.

**[measured]** Samples for the report of sizes and times, in a scratch folder, one file per
prime with all its classes, in the library's format:

| | p = 3 | p = 199 |
|---|---|---|
| Unramified, f = 1, …, 23 | 1.7 s, 0.8 GB, 153 lines, 7 KB | 3.8 s, 0.8 GB, 161 lines, 7 KB |
| Tame classes | 37 classes, 67 fields: 19.5 s, 1.9 GB, 749 lines, 26 KB | 53 classes, 201 fields: 25.5 s, 2.1 GB, 1,328 lines, 52 KB |

The time of a tame file is mostly `conjOK` and the twists, on lists modulo p², repeated for
every class with the same f. The other 44 primes were not run.

**Checks.** `lake build Enumeration`: 9,019 jobs. Axioms of `table_complete`,
`Pairs.Q3.complete4`, `Pairs.Q2.linked4`, `packedRes_sound`: the three standard ones. Negative
tests of `irredOK`, on lists and on packed numbers, all rejected: no inverse, a wrong inverse,
the right inverse under the wrong divisor, an inverse of the wrong length, an inverse for a
divisor that does not cover f, and four reducible polynomials.

**Not done.** The bulk generation and its layout (to be decided with the user), the pairs
(6, 2), (6, 3), (7, 7), and the link to `coeffs` for (4, 3).

## 17. The bulk run: 1,033 pairs, 21 November

Decided by the user on 21 November: one check file per prime for the tame classes, the
conjugates once per (p, f), go-ahead for the 1,027 `.` pairs and (6, 2), (6, 3), (7, 7), and
`Enumeration/Checker.lean` frozen (commit `0ebbbad`).

**[proved]** `table_complete`: 1,033 of the 1,058 pairs, 8,067 fields. They are the 1,027 pairs
without wild class and (n, p) = (2, 2), (3, 3), (4, 2), (5, 5), (6, 2), (6, 3).

| Kind of class | Classes | Fields | Method |
|---|---|---|---|
| Unramified | 1,033 | 1,033 | Rabin's test with given inverses, packed numbers |
| Tame, power test | 2,353 | 6,818 | `tameOK`, packed numbers; conjugates once per (p, f) |
| Trees | 10 | 216 | as before; new: (6, 2) class (2, 3), 14 fields; (6, 3) class (3, 2), 21 fields |

**Layout.** Per prime: `Unram/Qp/Check.lean` (ν, inverses, conjugates modulo p², kernel tests),
`Unram/Qp.lean` (irreducibility), `TameCases/Qp.lean` (all tame classes: data and kernel
tests), `Pairs/Qp.lean` (lists, theorems, the prime's rows of the table). `Pairs.lean` joins
the 46 tables. One generator: `gen_pairs.py --all`; `gen_tame.py` is gone.

**[measured]**

| | |
|---|---|
| Generated files of the 46 primes | 184 files, 90,018 lines, 3.8 MB; compiled library 206 MB |
| Build of these files, 4 jobs | 407 s |
| Kernel per prime | unramified 5–12 s at 1.0 GB; tame classes 12–18 s at 1.8–2.1 GB |
| (6, 2) class (2, 3) | 43 s; (6, 3) class (3, 2): 139–163 s, one field at a time, peak 6.4 GB |
| Count by evaluation (`#eval`) | 1,033 rows, 1,033 distinct pairs, 8,067 fields, 46 primes |
| Link to `coeffs` (`linked n`) | 455 pairs: all classes with e = 1 or f = 1, and (4, 2) |

**(7, 7) failed.** Its class (7, 1) has 49 fields. With one field per check, the kernel reached
13 GB after 10 minutes and was stopped. Memory is released between checks **[measured]**, so
one field alone needs that much: cutting the file into more pieces does not help, the check of
a single field must be split. This is not done. The files of (7, 7) were removed
(`gen_case.py 7 7 --chunk 1` rewrites them).

**Corrections to section 6.** (7, 7) is not code A. The memory model there ("0.8 GB + 0.25 GB
per second") is too low: 6.4 GB for one field of (6, 3) class (3, 2) and over 13 GB for one
field of (7, 7). The tame data is 1.5 MB, not "under 1 MB".

**Other findings.**

- A proof term of 1,033 nested steps exceeds the elaborator's recursion depth; hence one table
  per prime, joined by `IsCompleteTable.append`.
- Lake starts one job per processor. `LEAN_NUM_THREADS=k lake build` limits it; a build from
  nothing on 16 GB should use k = 2.
- A kernel `decide` over the whole table (counting the fields) took over 13 GB and was killed;
  the counts above are by evaluation, not by proof.

**Not done.** (7, 7) and the 24 pairs coded B, C, D. The link to `coeffs` for the 578 pairs
with a tame class with e, f > 1.

## 18. Trees in pieces, and (7, 7): 21 November, later

Decided by the user on 21 November: build the split of a single field's check.

**Why one field was too much [measured].** The trees are small: by running the checker as
compiled code, the 49 fields of (7, 7) class (7, 1) have 48 to 503 nodes each, and all 49 are
evaluated in 4 seconds. The kernel's cost per node grows with the depth, because a node's
polynomial is a pending computation on its parent's. Started from a written-out polynomial, a
piece of 36 nodes takes 5 s and 1.7 GB.

**The method [proved].** The trees of a field are cut into levels. The nodes at each cut are
data in the file, and every piece starts from them.

- `Enumeration/SplitChecker.lean` (130 lines): `exploreTop`, the tree cut at a depth; `pieceOK`,
  one piece; `planOK`, the bookkeeping.
- `Enumeration/Split.lean` (431 lines): `checkTargets_of_plan`. A plan whose bookkeeping is
  right and whose pieces all hold gives the checker's own verdict (`checkTargets`) on the
  field. So nothing downstream changes, and `Enumeration/Checker.lean` stays frozen.
- `Enumeration/SplitPlan.lean`: finds the plans by running the checker as compiled code.
  Untrusted: a wrong plan fails in the kernel. Not imported by the library.
- Generators: `gen_case.py` and `gen_rel.py`, option `--budget N` (nodes per piece).

**[measured]** Kernel, budget 40:

| Class | Fields | Pieces | Time | Peak memory | Before |
|---|---|---|---|---|---|
| (7, 7) class (7, 1) | 49 | 243 | 626 s | 2.1 GB | over 13 GB for one field, stopped |
| (6, 3) class (3, 2) | 21 | 65 | 139 s | 1.8 GB | 139–163 s, 6.4 GB |
| (6, 2) class (2, 3) | 14 | 24 | 40 s | 1.4 GB | 43 s, 5.8 GB |

Planning takes 34 s for (7, 7), 9 s for (6, 3) class (3, 2), 3 s for (6, 2) class (2, 3).
Memory falls by a factor of 3.5 to 4 or more; time is unchanged where the old check finished.

**[proved]** (n, p) = (7, 7) is complete. `table_complete`: 1,034 pairs, 8,117 fields.
`listTable_complete`: 5 pairs of prime degree, 96 fields.

**Checks.** `lake build Enumeration`: 9,198 jobs. Standard axioms for `checkTargets_of_plan`,
`table_complete`, `Pairs.Q7.complete7`. Counts by evaluation: 1,034 rows, 1,034 distinct pairs,
8,117 fields. Negative tests of the pieces, all rejected: wrong automorphism count, wrong number
of pieces, last level dropped, a node at a cut left out, a wrong coefficient in a node, a slice
that does not take all the roots, the plan of another field, a leaf count moved between
pieces.

**What this changes for the 24 pairs left.** Memory per field is no longer the obstacle. Not
known: the kernel time of the B classes when cut (about 0.1 s per node here, for e = 7), and
the planner's time on classes with thousands of fields. The node counts can be had quickly by
the compiled checker, so the estimates of section 6 can be replaced by counts.

## 19. The 8 B pairs counted: 21 November, night

Decided by the user on 21 November: count the nodes of the 8 B pairs with the compiled checker
and report time and size before generating any of them. Nothing was generated.

**The tool.** `Enumeration/tools/tree_size.py P E F [--sample K]` counts the nodes of the trees
of a class as compiled code (`printSizes` in `Enumeration/SplitPlan.lean`). With `--sample` the
kernel checks the pieces of K fields in a scratch file, under a memory guard. Checked against
the two classes whose kernel time is known: 616 s predicted for (7, 7) class (7, 1), 626 s
measured; 135 s against 139 s for (6, 3) class (3, 2).

**[measured]** All 4,685 fields of the 16 wild classes pass the compiled checker with the
LMFDB's automorphism counts. Sample of 4 fields per class, budget 40:

| (n, p) | Class | Fields | Nodes | Pieces (est.) | Kernel time (est.) | Peak memory (sample) |
|---|---|---|---|---|---|---|
| (8, 2) | (2, 4) | 22 | 2,792 | 84 | 4 min | 2.1 GB |
| (8, 2) | (4, 2) | 256 | 22,604 | 924 | 1.2 h | 2.6 GB |
| (8, 2) | (8, 1) | 1,544 | 167,544 | 5,475 | 11.0 h | 2.8 GB |
| (9, 3) | (3, 3) | 41 | 10,758 | 385 | 32 min | 2.5 GB |
| (9, 3) | (9, 1) | 753 | 79,377 | 2,439 | 4.8 h | 2.9 GB |
| (10, 2) | (2, 5) | 30 | 8,938 | 269 | 21 min | 3.1 GB |
| (10, 2) | (10, 1) | 126 | 6,346 | 231 | 16 min | 2.2 GB |
| (10, 5) | (5, 2) | 85 | 35,830 | 1,376 | 3.3 h | 3.4 GB |
| (10, 5) | (10, 1) | 170 | 30,860 | 977 | 1.9 h | 2.9 GB |
| (11, 11) | (11, 1) | 121 | 43,450 | 1,372 | 4.1 h | 3.8 GB |
| (12, 3) | (3, 4) | 93 | 84,840 | 1,346 | 8.4 h | 10.3 GB |
| (12, 3) | (6, 2) | 243 | 65,160 | 2,133 | 9.3 h | 6.0 GB |
| (12, 3) | (12, 1) | 444 | 66,216 | 2,029 | 6.5 h | 4.1 GB |
| (13, 13) | (13, 1) | 169 | 87,048 | 2,346 | 13.1 h | 6.4 GB |
| (14, 2) | (2, 7) | 78 | 119,774 | 2,096 | not measured | over 10 GB, stopped |
| (14, 2) | (14, 1) | 510 | 37,802 | 1,350 | 4.4 h | 5.0 GB |

Totals: 869,339 nodes, about 25,000 pieces. Kernel time for the 15 measured classes: about
69 hours on one thread. By pair: (10, 2) 0.6 h, (11, 11) 4.1 h, (10, 5) 5.2 h, (9, 3) 5.3 h,
(8, 2) 12.3 h, (13, 13) 13.1 h, (12, 3) 24.2 h, (14, 2) 4.4 h and one class not measured.
The count itself took 10 to 480 s per class.

**Size [measured on the samples].** The plans and the one-line theorems of the pieces come to
about 4 MB of Lean text for the 16 classes together (largest: (8, 2) class (8, 1), 0.9 MB).

**Where the kernel's time and memory go [measured].**

- *One node with all its children is the least a piece can hold.* In (12, 3) class (3, 4),
  field 28: a slice of 40 roots takes 3 s and 0.8 GB; one node with its 81 children takes 45
  to 56 s and 10 GB. (14, 2) class (2, 7) has 128 children per node; its sample was stopped by
  the memory guard.
- *The cost is the computation of the child, not the examination.* Same node: the 81 children
  computed and compared with written-out polynomials: 43 s, 9.9 GB. `stopAt` on the 81
  written-out children: under 1 s, no measurable memory.
- *In the child, the cost is the arithmetic of the base in list form.* 80 inverses in the base
  of (12, 3) class (3, 4): 2 s. A child there needs about 130 products of the base.
- *The trie is computed again in every piece.* (8, 2) class (8, 1), same 4 fields, 612 nodes:
  46 pieces 234 s and 2.2 GB; 20 pieces 140 s and 2.8 GB; 9 pieces 118 s and 4.6 GB. So 2 to
  3.6 s per piece, about half of that class's 11 hours. (9, 3) class (9, 1): 22 pieces 150 s,
  10 pieces 153 s and 5.2 GB.

**What follows [not done, to be decided by the user].** Three steps, none touching the frozen
checker:

1. The trie as data in the file, checked once by `trieOK` (the checker already takes a given
   trie). Generators only.
2. Pieces smaller than a node: a piece that computes a part of a node's children. An extension
   of `SplitChecker.lean` and `Split.lean`. Needed for (14, 2) class (2, 7).
3. A packed base for the classes with f > 1, as was done for the residue field in section 16.
   Needs a proof of `Base.Model` for it. Gain not measured.

For the classes with f = 1 the cost is the number of operations of `child` (about e³ per
pass); only a change of the checker's algorithm would lower it, and none is proposed.

## 20. The trie as data, and pieces smaller than a node: 21 November, night

Decided by the user on 21 November: do steps 1 and 2 of section 19, and keep step 3 (a packed
base for f > 1) as a possible test for later (`notes.md`). The frozen checker is unchanged.

**Step 1: the trie as data.** With `--budget`, `gen_case.py` and `gen_rel.py` write the trie
of the class into `Check.lean` (`trie_def` in `Enumeration/tools/split.py`), and `trieOK`
checks it once, as it checked the computed one. No Lean file changes for this: the checker
always took a given trie. Lean's compiler needs a recursion depth that follows the size of the
term, so the definition carries `set_option maxRecDepth`, computed from the size. **[measured]**
(8, 2) class (8, 1), 1,544 fields: the trie is 4,608 terms; Lean reads the data in 7 s; `trieOK`
takes 13 s and 3.9 GB, once.

**Step 2: a level cut by children [proved].** `Level` has a new field `byChild`. In such a
level the items of the slices are the pairs of a node and a representative (`childTasks`), and
the work on a pair is `childTop`: the node goes on, its child is computed and explored. So a
piece computes some of the children of a node.

- `Enumeration/SplitChecker.lean`: `childTop`, `childTasks`, `levelOK`; `sliceOK` now takes
  any items and any work on them; `levelsOK` and `planOK` take the number of representatives,
  and ask of a level cut by children that this number is positive and the depth at least 1.
- `Enumeration/Split.lean`: `exploreTops_of_childTasks` (the pairs, worked one by one, give
  `exploreTops` one level deeper), `collect2_of_slices`, `exploreTops_of_level`. The statement of
  `checkTargets_of_plan` is the same, with `planOK Bs.reps.length …`.
- `Enumeration/SplitPlan.lean`: the planner cuts a level by children when one node with its
  children costs more than the budget; a slice then computes at most `budget` children.

**Checks.** `lake build Enumeration`: 9,199 jobs. The three classes in pieces were generated
again in the new format: `Q7E7` 617 s (626 s before), `Q3E3F2` 147 s (139 s), `Q2E2F3` 43 s
(40 s); their tries are small, so no gain was expected there. Standard axioms for
`checkTargets_of_plan`, `table_complete`, `Pairs.Q7.complete7`, `Pairs.Q3.complete6`,
`Pairs.Q2.complete6`; `exploreTops_of_childTasks` uses `propext` and `Quot.sound` only.

Negative tests on field 3 of (8, 2) class (2, 4), budget 8 (24 pieces, two levels cut by
children), all rejected by the kernel: a level by children declared by nodes, and the
reverse; a child left out of the slices; a level by children with depth 0, and with depth one
more; a leaf moved between two slices; a node left moved between two slices; one automorphism
more; a node at the cut left out. One change is accepted, rightly: moving a child that gives
no leaf and no node from one slice to the next is another correct plan.

**[measured]** Kernel, on samples, before and after (same fields; nothing else running):

| Sample | Before | After |
|---|---|---|
| (8, 2) class (8, 1), 4 fields, 612 nodes, budget 40 | 20 pieces, 140 s, 2.8 GB | 20 pieces, 67 s, 2.0 GB |
| the same, budget 15 | 46 pieces, 234 s, 2.2 GB | 46 pieces, 64 s, 1.4 GB |
| (9, 3) class (9, 1), 4 fields, 716 nodes, budget 40 | 22 pieces, 150 s, 2.9 GB | 22 pieces, 110 s, 2.5 GB |
| (12, 3) class (3, 4), field 47, budget 16 | one node with its 81 children: 50 s, 10 GB | the field, 58 pieces: 237 s, 2.6 GB |
| (14, 2) class (2, 7), field 17, budget 16 | stopped by the memory guard | the field, 120 pieces: 577 s, 3.3 GB |

What this gives for the classes [estimates from these samples]:

- (8, 2) class (8, 1): 0.10 s per node, about 4.6 hours (11.0 before). Small pieces no longer
  cost time, so the budget can be chosen for memory.
- (9, 3) class (9, 1): 0.15 s per node, about 3.3 hours (4.8 before).
- (12, 3) class (3, 4): 0.42 s per child computed, 55,080 children, about 6.4 hours (8.4
  before), within 2.6 GB (10.3 GB before).
- (14, 2) class (2, 7): 0.56 s per child computed, 50,432 children, about 7.9 hours. Not
  measurable before.

So every one of the 16 wild classes now fits in memory, and the classes with long lists are
faster. The other classes were not measured again; their cost is the computation of the
children, which these steps do not change. With these four figures in place of those of
section 19, the 16 classes come to about 67 hours of kernel time on one thread (69 hours
before, for 15 classes).

**A correction.** One reading of 6.6 GB for (8, 2) class (8, 1) was wrong: the tool took the
largest of all Lean processes on the machine, and another one was running. Measured again
alone: 2.0 GB. `tree_size.py` now measures, and stops, only its own run; before, its memory
guard would have stopped every Lean process of the user.

**Not done.** No B pair is generated. The table of section 19 was not measured again as a
whole.

## 21. (n, p) = (10, 2), the first B pair: 21 November, late

Decided by the user on 21 November: commit sections 19 and 20 (commit `f871940`) and generate
(10, 2) first, reporting before any long run.

**[proved]** (10, 2) is complete: `Pairs.Q2.complete10`, 158 fields in the classes (1, 10),
(2, 5), (5, 2), (10, 1). `table_complete`: 1,035 pairs, 8,275 fields.

**[measured]** The two wild classes in the kernel, budget 40, against the estimates of section 19:

| Class | Fields | Pieces | Kernel time | Estimate | Planning |
|---|---|---|---|---|---|
| (10, 2) class (2, 5) | 30 | 272 | 1,349 s | 21 min | 53 s |
| (10, 2) class (10, 1) | 126 | 246 | 987 s | 16 min | 80 s |

**What the pilot showed, and what was changed.**

1. *Putting 126 fields together failed.* The proof of `check` for class (10, 1) was a chain of
   126 steps, one inside the other, and Lean's elaborator stopped at its recursion limit. (49
   steps had worked for (7, 7).) The largest class has 1,544 fields.
   **[proved]** Now pieces and fields are listed as balanced trees of ranges: `AllIn`,
   `AllIn.one`, `AllIn.join` in `Enumeration/Split.lean`, and `checkTargets_of_allIn` (the
   fields of a class, checked one by one, give `checkTargets` for the class). The theorem of a
   field now names its automorphism count as `ws.getD t 0`, the entry of the class's list,
   because Lean's elaborator cannot look up entry 800 of a list by itself. **[measured]** A
   mock tree with 1,544 leaves elaborates in 5 s.
2. *One file per class is one job.* A class would run for hours in one process, with nothing
   kept if it stops. Now `Check.lean` holds the data, the trie and the static checks, and the
   plans with their pieces are in files `Part1.lean`, `Part2.lean`, … of at most 200 pieces
   (option `--part`). Lake checks the parts in parallel and keeps the finished ones.
3. *Wording.* The pair files said "the 1 fields"; now "the field". 46 files changed, in
   comments only.

Because of 1 and 2 the five classes in pieces were generated and checked again. **[measured]**
With 3 jobs: 23 minutes in all, 10.5 GB at the peak for the three jobs together. By class, the
sum over its parts: `Q7E7` 701 s, `Q3E3F2` 150 s, `Q2E2F3` 36 s, `Q2E2F5` 1,357 s, `Q2E10` 933 s.

**Checks.** `lake build Enumeration`: 9,211 jobs. Counts by evaluation: 1,035 rows, 1,035
distinct pairs, 8,275 fields; (10, 2) has 1 + 30 + 1 + 126. Standard axioms for
`table_complete`, `Pairs.Q2.complete10`, `checkTargets_of_allIn`, `Q2E10.complete`,
`Q2E2F5.complete`. No `sorry`, no `native_decide`. Negative tests of the assembly on
`Q2E2F3`, all rejected: one field fewer and one more claimed, a field left out of the tree, a
field used twice, a piece of another field, the last piece left out, the plan of another
field.

**For the 7 B pairs left [estimates].**

- Kernel: about 66 hours on one thread (section 20), so about 22 hours with 3 jobs.
- Budget: 40 where the sample stayed under 3.5 GB; 16 for (12, 3) classes (3, 4), (6, 2),
  (12, 1), (13, 13) class (13, 1), (14, 2) classes (2, 7), (14, 1). That makes about 40,000
  pieces in about 200 part files.
- Planning: about 4.5 hours in all if the classes are planned one after the other (from the
  samples: (8, 2) class (8, 1) about 50 minutes); they can be planned side by side.
- `(10, 2)` has no `linked10`: its classes (2, 5) and (5, 2) have e, f > 1 (section 17).

## 22. (n, p) = (11, 11), (10, 5), (9, 3): 22 November

Run from 01:41 to 07:18 on 22 November: the plans of the five wild classes found side by side
(1,193 s), then `lake build Enumeration` with 3 jobs (`LEAN_NUM_THREADS=3`) under a memory guard.

**[proved]** The three pairs are complete: `Pairs.Q11.complete11` (122 fields: classes (1, 11)
1, (11, 1) 121), `Pairs.Q5.complete10` (258 fields: (1, 10) 1, (2, 5) 2 by the power test,
(5, 2) 85 and (10, 1) 170 by trees), `Pairs.Q3.complete9` (795 fields: (1, 9) 1, (3, 3) 41,
(9, 1) 753). `table_complete`: 1,038 pairs, 9,450 fields.

**[measured]** The five classes in the kernel; kernel time is the sum over the part files,
estimates from sections 19 and 20:

| Class | Files | Fields | Budget | Pieces | Part files | Kernel time | Estimate |
|---|---|---|---|---|---|---|---|
| (11, 11) class (11, 1) | `Q11E11` | 121 | 24 | 2,060 | 11 | 16,537 s = 4.6 h | 4.1 h |
| (10, 5) class (5, 2) | `Q5E5F2` | 85 | 24 | 1,966 | 12 | 14,299 s = 4.0 h | 3.3 h |
| (10, 5) class (10, 1) | `Q5E10` | 170 | 40 | 1,052 | 6 | 8,336 s = 2.3 h | 1.9 h |
| (9, 3) class (3, 3) | `Q3E3F3` | 41 | 40 | 379 | 3 | 2,146 s = 0.6 h | 32 min |
| (9, 3) class (9, 1) | `Q3E9` | 753 | 40 | 2,939 | 15 | 14,769 s = 4.1 h | 3.3 h |

The budget departs from the rule of section 21 in two classes, so that three jobs fit in 15 GB
together: 24 for (11, 11) class (11, 1) (its sample took 3.8 GB at budget 40; the rule gave 16)
and for (10, 5) class (5, 2) (3.4 GB at budget 40; the rule gave 40).

Totals: 1,170 fields, 8,396 pieces in 47 part files, 56,087 s = 15.6 h of kernel time against
13.1 h estimated (19 % more; the estimates were made with one job alone, the run had three at
once). A part file took 16 to 1,812 s. On the clock the build took 19,029 s (5.3 h), was not
stopped, and ended `Build completed successfully (9267 jobs)`. The least memory available
during the build was 4.2 GB, of 15 GB. The new files: 57 Lean files, 1.82 MB, 25,923 lines, no
line over 100 characters.

**A caution about the memory guard.** It reported 6.5 GB resident for the largest single Lean
process. That is not working memory: every file that imports Mathlib shows about 6.6 GB
resident, because the compiled library is mapped from disk (measured afterwards:
`Cases/Q11E11.lean` 3.6 s and 6.6 GB resident; `Cases/Q3E9/Check.lean`, which imports only the
checker, 9 s and 2.0 GB). The figure that counts for this run is the least available memory,
4.2 GB. The memory of the part files alone was not recorded; the guard records memory that is
not file-backed from now on.

**Checks.** Counts by evaluation: 1,038 rows, 1,038 distinct pairs, 9,450 fields (8,275 + 122
+ 258 + 795); the three new rows have classes [1, 121], [1, 2, 85, 170], [1, 41, 753]. Standard
axioms for `table_complete`, `Pairs.Q11.complete11`, `Pairs.Q5.complete10`,
`Pairs.Q3.complete9`. No `sorry`, no `native_decide`. Fields by trees: 1,591 (421 before); by
the power test: 2,355 classes, 6,821 fields (the new class is (10, 5) class (2, 5)); unramified:
1,038.

**`coeffs`.** (11, 11) has `Pairs.Q11.linked11`, since its classes have e = 1 or f = 1: 457
pairs have `linked n` (456 before). (10, 5) and (9, 3) have none: each has a class with
e, f > 1 (section 17).

**What is left [not started; the user is asked before any run].** 20 pairs, among them 4 coded
B, estimated in sections 19 and 20:

- (8, 2): about 5.9 h (class (2, 4) 4 min, (4, 2) 1.2 h, (8, 1) 4.6 h);
- (12, 3): about 22 h (class (3, 4) 6.4 h, (6, 2) 9.3 h, (12, 1) 6.5 h);
- (13, 13): 13.1 h (class (13, 1));
- (14, 2): about 12.3 h (class (2, 7) 7.9 h, (14, 1) 4.4 h).

Together about 53 hours on one thread. If they also run 19 % over: about 64 hours of kernel
time, about 21 hours on the clock with 3 jobs.

## 23. (n, p) = (8, 2), (14, 2): 22 November, later

Run from 10:24 to 18:21 on 22 November: the plans of the five wild classes found side by side
(2,014 s, 34 min; by class in the order of the table: 19 s, 335 s, 2,014 s, 927 s, 850 s), then
`lake build Enumeration` with 3 jobs (`LEAN_NUM_THREADS=3`) under the memory guard.

**[proved]** The two pairs are complete: `Pairs.Q2.complete8` (1,823 fields: classes (1, 8) 1,
(2, 4) 22, (4, 2) 256, (8, 1) 1,544), `Pairs.Q2.complete14` (590 fields: (1, 14) 1, (2, 7) 78,
(7, 2) 1 by the power test, (14, 1) 510). `table_complete`: 1,040 pairs, 11,863 fields.

**[measured]** The five classes in the kernel; kernel time is the sum over the part files,
estimates from sections 19 and 20; working memory is memory that is not file-backed
(`RssAnon`), the largest value for a part file of the class:

| Class | Files | Fields | Budget | Pieces | Part files | Kernel time | Estimate | Working memory |
|---|---|---|---|---|---|---|---|---|
| (8, 2) class (2, 4) | `Q2E2F4` | 22 | 40 | 82 | 1 | 291 s | 4 min | 1.8 GB |
| (8, 2) class (4, 2) | `Q2E4F2` | 256 | 40 | 894 | 5 | 4,686 s = 1.3 h | 1.2 h | 2.5 GB |
| (8, 2) class (8, 1) | `Q2E8` | 1,544 | 40 | 5,250 | 27 | 19,944 s = 5.5 h | 4.6 h | 1.8 GB |
| (14, 2) class (2, 7) | `Q2E2F7` | 78 | 16 | 7,520 | 54 | 36,601 s = 10.2 h | 7.9 h | 2.9 GB |
| (14, 2) class (14, 1) | `Q2E14` | 510 | 16 | 2,992 | 16 | 13,714 s = 3.8 h | 4.4 h | 1.9 GB |

Totals: 2,410 fields, 16,738 pieces in 103 part files, 75,236 s = 20.9 h of kernel time against
18.2 h estimated (15 % more). The largest single file was `Cases/Q2E8/Check.lean`, 3.6 GB (the
check of the trie of 1,544 polynomials). The new files: 113 Lean files, 3.36 MB, 50,428 lines,
no line over 100 characters.

Also checked again, because `Unram/Q2` gained the conjugates for f = 4 and f = 7: `Q2E2F2`,
`Q2E2F3` (1 part, 43 s) and `Q2E2F5` (2 parts, 1,443 s; 3.2 GB of working memory, at budget
40). These are not new results.

**The build, in two stretches.** The first, 19,421 s, built everything except (8, 2) class
(8, 1), and ended with a failure. After the fix below, the second, 6,874 s, built that class and
the rest, and ended `Build completed successfully (9380 jobs)`. Together 26,295 s = 7.3 h on the
clock. The guard never stopped a build. The least memory available was 3.4 GB in the first
stretch and 6.0 GB in the second, of 15 GB.

**The failure, and the fix.**

1. In `Cases/Q2E8/Check.lean` the theorem `classOK_listed` (the static check of the class,
   `classOK … listed ws = true := by decide +kernel`, 1,544 fields) was rejected:
   `(kernel) deep recursion detected, use set_option maxRecDepth <num> to increase the limit`.
   All 27 part files import the check file, so none of them ran in the first stretch. The
   largest class before it, (9, 3) class (9, 1) with 753 fields, passes at the default limit.
2. **[measured]** On a scratch copy, with `set_option maxRecDepth N in` before the theorem it
   passes in 9 s with 1.4 GB, for N = 1,024, 2,048, 4,096, 8,192 and 1,000,000. A larger thread
   stack (`lean -s 65536`, `-s 262144`) and `ulimit -s unlimited` do not help.
3. The fix is in the generators only: `long_list_option` in `Enumeration/tools/split.py`, used
   by `gen_case.py` and `gen_rel.py`. For a class of more than 1,000 fields the generator writes
   `set_option maxRecDepth 4·N in` before `classOK_listed` (6,176 here). Classes of at most
   1,000 fields get no option, so every file already checked stays as it was. The option raises
   a resource limit of the kernel for one theorem; it adds no axiom and changes no statement.
   `Enumeration/Checker.lean` (frozen) is untouched.
4. `Cases/Q2E8/Check.lean` was patched by hand with exactly the two lines the generator now
   writes, to avoid 34 minutes of planning again. The second run (section 24) generated the
   class again and compared the checksums of its 29 files: all the same.

A slip in the tooling: the run script was edited while it was running; the build had already
finished with status 0, but the script then stopped before the counts, which were run by hand.

**Checks.** Counts by evaluation: 1,040 rows, 11,863 fields (9,450 + 1,823 + 590); the two new
rows have classes [1, 22, 256, 1544] and [1, 78, 1, 510]. Standard axioms for
`table_complete`, `Pairs.Q2.complete8`, `Pairs.Q2.complete14`. No `sorry`, no `native_decide`.
Fields by trees: 4,001 (1,591 before); by the power test: 2,356 classes, 6,822 fields (the new
class is (14, 2) class (7, 2)); unramified: 1,040.

**`coeffs`.** Still 457 pairs with `linked n`. (8, 2) and (14, 2) have none: each has a class
with e, f > 1 (section 17).

**What is left.** 18 pairs. Among those coded B, two: (13, 13) (13.1 h, class (13, 1)) and
(12, 3) (about 22 h: class (3, 4) 6.4 h, (6, 2) 9.3 h, (12, 1) 6.5 h), together about 35 hours
on one thread by the estimates; the runs of 22 November took 15 % to 19 % more than theirs.
They were started at 18:22 on 22 November (budget 16 for all four classes, 3 jobs); their
results are in section 24. The other 16 pairs, coded C and D, are not started.

## 24. (n, p) = (13, 13), (12, 3): 22 to 24 November

Run from 18:22 on 22 November to 00:08 on 24 November, in two stretches of `lake build
Enumeration`, with a stop and a fix between them (below).

**[proved]** The two pairs are complete: `Pairs.Q13.complete13` (170 fields: classes (1, 13) 1,
(13, 1) 169), `Pairs.Q3.complete12` (785 fields: (1, 12) 1, (2, 6) 2, (3, 4) 93, (4, 3) 2,
(6, 2) 243, (12, 1) 444). `table_complete`: 1,042 pairs, 12,818 fields.

Plans, side by side, 2,123 s (by class: 1,151 s, 787 s, 1,239 s, 1,192 s; (8, 2) class (8, 1)
again, 2,123 s). Budget 16 for the four classes.

**[measured]** The four classes in the kernel; kernel time is the sum of Lake's times over the
part files and the check file, estimates from sections 19 and 20:

| Class | Files | Fields | Pieces | Part files | Kernel time | Estimate |
|---|---|---|---|---|---|---|
| (13, 13) class (13, 1) | `Q13E13` | 169 | 6,709 | 29 | 49,386 s = 13.7 h | 13.1 h |
| (12, 3) class (3, 4) | `Q3E3F4` | 93 | 5,540 | 34 | 25,986 s = 7.2 h | 6.4 h |
| (12, 3) class (6, 2) | `Q3E6F2` | 243 | 6,822 | 39 | 31,047 s = 8.6 h | 9.3 h |
| (12, 3) class (12, 1) | `Q3E12` | 444 | 4,639 | 24 | 22,465 s = 6.2 h | 6.5 h |

Totals: 949 fields, 23,710 pieces in 126 part files, 128,884 s = 35.8 h of kernel time against
35.3 h estimated (1 % more). The 13 large part files of (13, 13) class (13, 1) (parts 4 to 16,
288 pieces each, each with the `maxRecDepth` option) took 2,061 to 2,272 s each and all passed.
The new files: 134 Lean files (126 part files, 4 check files, 4 statement files), 4.37 MB,
57,563 lines, no line over 100 characters.

**The stop.** The first stretch ran with 3 jobs from 18:58 on 22 November. It was stopped at
about 23:25 by the program that runs this session, because the machine was critically short of
memory; the build's own guard had not fired. Another project on the machine was running Lean
builds at the time, and the 4 GB of swap were full. Lake kept the 37 part files that were
finished.

**A second failure, and the fix.** Parts 14, 15 and 16 of `Q13E13` failed, each after 39
minutes, with `maximum recursion depth has been reached` at their `def plan`. The error comes
from Lean's compiler, whose recursion follows the size of the term, and is reported only when
the file ends, after all its pieces have run.

1. 13 fields of (13, 13) class (13, 1), numbers 24 to 36, have plans of 4,922 words; each is a
   part file of its own with 288 pieces (parts 4 to 16). The largest plan checked before had
   1,516 words ((11, 11) class (11, 1)). No other plan of the four classes has more.
2. **[measured]** The plan of field 36 alone: rejected in 6 s at the default limit; accepted in
   2 s with `set_option maxRecDepth 19688 in` before it.
3. The fix is in the generator (`long_term_option` in `Enumeration/tools/split.py`): a plan of
   more than 1,600 words gets `set_option maxRecDepth 4·words in`. Plans of at most 1,600 words
   get no option, so every part file already checked stays as it was. Like the option of
   section 23, it raises a limit for one definition and changes no statement.
4. Parts 4 to 16 of `Q13E13` were patched with the line the generator now writes (13 files,
   one line each).
5. **[checked, 23 November]** A fresh generation of the class (1,002 s) gave the same 29 part
   files and the same statement file. `Check.lean` differed in one place, the retrieval date
   in its header comment, because the generator was run without `--date`; with the date set
   back to `2026-11-22` its checksum is the one from before. So all 31 files are what
   `gen_case.py 13 13 --budget 16 --date 2026-11-22` writes.
6. **[measured]** The largest plans of the two classes not yet run at the stop, 870 words
   ((12, 3) class (3, 4)) and 1,513 words ((12, 3) class (6, 2)), were accepted alone at the
   default limit.

**The second stretch.** With 2 jobs, as the user chose, from 11:22 on 23 November to 00:08 on
24 November: 46,009 s = 12.8 h on the clock for the other 89 part files, status 0, not stopped.
It ended `Build completed successfully (9514 jobs)`. At most 2 Lean processes ran at a time;
their working memory (not file-backed) was together at most 4.7 GB; the largest for a single
file was 2,537 MB (`Q3E3F4/Part21`). At least 6.5 GB of memory stayed available.

**Also checked again.** The check file of a class with f > 1 imports
`Enumeration.Unram.Qp.Check`, the file with the unramified polynomials of the prime, and
`gen_pairs.py` rewrites that file when a degree is added for the prime. So Lake checked the
earlier classes of the same prime with f > 1 again, and they passed again: in this run (6, 3)
class (3, 2) `Q3E3F2` (144 s) and (9, 3) class (3, 3) `Q3E3F3` (1,970 s for its 3 part files);
in the run of section 23, as noted there, (4, 2) class (2, 2), (6, 2) class (2, 3) (43 s) and
(10, 2) class (2, 5) (1,443 s). These times are not in the totals of either section. These are
not new results. In this run `Unram/Q3` gained the unramified polynomial of degree 12 and the
conjugates for f = 6, and `Unram/Q13` the unramified polynomial of degree 13.

**Checks.** Counts by evaluation: 1,042 rows, 1,042 distinct pairs, 12,818 fields (11,863 +
170 + 785); the two new rows have classes [1, 169] and [1, 2, 93, 2, 243, 444]. Standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) for `table_complete`, `Pairs.Q13.complete13`,
`Pairs.Q3.complete12`. No `sorry`, no `native_decide`. Fields by trees: 4,950 (4,001 before);
by the power test: 2,358 classes, 6,826 fields (the new classes are (12, 3) classes (2, 6) and
(4, 3)); unramified: 1,042.

**`coeffs`.** (13, 13) has `Pairs.Q13.linked13`, since its classes have e = 1 or f = 1: 458
pairs have `linked n` (457 before). (12, 3) has none: it has classes with e, f > 1 (section 17).

**What is left.** 16 pairs, coded C and D; not started. All 8 pairs coded B are done (sections
21 to 24). An open point, not decided: adding a further pair at p = 2 or p = 3 will check again
the classes with f > 1 of that prime, which is now about 12 hours of kernel time at p = 2 and
about 16 hours at p = 3, unless the pairs of a prime are added together or the unramified data
is split by degree.

## 25. `native_decide`, interpreted and precompiled: measured on 24 November

Asked by the user on 24 November: how long the pairs coded C and D would take with
`native_decide`, and what precompiling the checker gives. Nothing was written to the library.
The test is a scratch Lake project with copies of `Checker`, `SplitChecker` and `SplitPlan`
(they import nothing else), built once as it is and once with `precompileModules = true`.

**[measured]** One run at a time on an idle machine. The check is `checkTargets` on the whole
class, which is what a `native_decide` would run; the count is `printSizes` of section 19.

| Class | Fields | Kernel, in pieces | Interpreted: check | Interpreted: count | Precompiled: check | Precompiled: count |
|---|---|---|---|---|---|---|
| (8, 2) class (8, 1) | 1,544 | 19,944 s | 82.6 s | 165.4 s | 4.9 s | 9.8 s |
| (14, 2) class (2, 7) | 78 | 36,601 s | 221.9 s | 470.7 s | 13.7 s | 29.0 s |

- Precompiled is 16.8 and 16.2 times faster than interpreted.
- The count takes twice the time of the check: it walks every tree twice.
- The kernel is 241 and 165 times slower than the interpreted check, and about 4,050 and 2,670
  times slower than the precompiled one.
- `theorem all : checkTargets … = true := by native_decide` for the whole class: 81.9 s
  interpreted and 5.3 s precompiled for (8, 2) class (8, 1); 13.9 s precompiled for (14, 2)
  class (2, 7); about 0.5 GB of memory. Both modes print the same node counts for every field.
- `#print axioms all` gives `propext` and `all._native.native_decide.ax_1_1`: in Lean 4.34 each
  use of `native_decide` adds an axiom of its own. With precompiling, the C compiler is trusted
  as well as Lean's.
- The data file of (8, 2) class (8, 1), 150 KB, is elaborated in 7.4 s.

**[estimated]** C and D. The kernel model of section 6 divided by the count times of the B
pairs gives 96 for (8, 2), falling to 71 for (13, 13); the check is half the count. So the
check, interpreted, is taken as the model divided by 143, and precompiled as that divided by
16.5. Section 7 divided by 235, which is 1.6 times less.

| Pairs | Fields | CPU time, interpreted | CPU time, precompiled |
|---|---|---|---|
| C: (12, 2), (14, 7), (15, 3), (15, 5), (17, 17), (18, 2), (19, 19), (23, 23) | 12,504 | 8 hours | 30 minutes |
| C: (20, 5), (21, 3), (21, 7), (22, 2), (22, 11) | 32,663 | 7.5 days | 11 hours |
| D: (16, 2) | 890,111 | 12.8 days | 19 hours |
| D: (20, 2) | 314,543 | 7.6 days | 11 hours |
| D: (18, 3) | 130,647 | 5.1 days | 7 hours |
| All 16 pairs | 1,380,468 | about 33 days | about 2 days |

No class with n ≥ 15 has been run in any mode, and the model was right or up to 1.7 times too
low on the B pairs, never too high.

**Not in these numbers.** The data of the D pairs (about 420 MB of Lean text; at the rate
above, about 6 CPU-hours to elaborate if it grows in proportion, which is not tested), the
download of about 1.38 million rows, and the design. Precompiling must be set up so that Lake
does not build the kernel-checked files again; that is not tested in the library.

**A correction.** The summary table of section 6 and the table of section 7 had 4,261 fields
for B and 45,607 for C. By the rows of the pairs they are 4,701 and 45,167 (440 fields were
counted with C instead of B); corrected there. The totals are unchanged: 12,818 fields in the
1,042 pairs done, 1,380,468 in the 16 pairs left.

**Status.** C and D are not started; they wait for the user.

## 26. Where things stand, and what is open before C and D: 24 November

Recorded for the user's discussion with Codex. Nothing was run for this section.

**State.** Commit `ccf2c7c` holds everything that is built: `table_complete` covers 1,042 of
the 1,058 pairs, 12,818 fields, all checked by the kernel (axioms `propext`,
`Classical.choice`, `Quot.sound`). Not committed: sections 25 and 26 of this log and the two
corrected totals in sections 6 and 7. The 16 pairs left, 1,380,468 fields, are coded C and D.
By the user's earlier decision they are to be done with `native_decide`. They are not started,
and no design for them is written.

**[estimated]** The cost of precompiling. Precompiling compiles the checker to machine code
once: `Checker`, `SplitChecker` and `SplitPlan`, 924 lines of Lean, which gave a library of
281 KB in the test of section 25. That is about a minute; it was not timed on its own
(measured later the same day: about 1.5 s, section 27). It does not grow with the number of
fields, because the data of a class is not compiled, only elaborated. So the costs of C and
D are those of section 25: about 2 CPU-days for the checks and, for the D pairs, about 6
CPU-hours for the data if that grows in proportion.

**On the clock.** A `native_decide` runs on one thread. Classes can run side by side, but one
class does not go faster on more cores unless it is divided, and dividing a class is not
designed. If the classes can be divided, 2 CPU-days is roughly half a day on this machine;
if not, the largest class of (16, 2) sets the time. Not measured.

**A correction: 130 hours.** On 24 November I told the user that turning precompiling on in
the library might make Lake check the kernel-checked files again, "about 130 hours". That
figure is not supported by this log. The measured kernel times of the classes in pieces add up
to 263,348 s = 73 hours:

| Pairs | Section | Kernel time |
|---|---|---|
| (7, 7), (6, 3), (6, 2) | 18 | 805 s |
| (10, 2) | 21 | 2,336 s |
| (11, 11), (10, 5), (9, 3) | 22 | 56,087 s |
| (8, 2), (14, 2) | 23 | 75,236 s |
| (13, 13), (12, 3) | 24 | 128,884 s |

The other files of `Enumeration` build in minutes (section 17). So a full rebuild is about 73
CPU-hours. Done the first time, with 2 to 3 jobs, that was about 31 hours on the clock.

**The risk, not tested.** Lake takes a file as up to date from a hash of the file, its
imports and the build settings. Every tree file imports the checker, and precompiling is a
setting of the library that holds the checker. If the setting changes that hash, Lake checks
again every file that imports the checker: the 73 hours above. Whether it does is not tested.
It can be tested without building anything: `lake build --no-build` stops at the first target
that is out of date. A layout that leaves the checked files alone is not designed.

**Open, for the user to decide.**

1. *Interpreted or precompiled.* Interpreted: about 33 CPU-days, trusting Lean's compiler and
   interpreter. Precompiled: about 2 CPU-days, trusting the C compiler as well. Either way
   each use of `native_decide` adds an axiom of its own, so the theorems for these 16 pairs
   will not rest on the three standard axioms only.
2. *How the 16 pairs enter the statement.* Either `table_complete` is extended to all 1,058
   pairs and then rests on the new axioms, or it stays as it is and a second theorem covers
   the 16 pairs. In both cases through one interface, the same for all 16 pairs.
3. *The data.* About 420 MB of Lean text for the D pairs if it is written as for the B pairs
   (section 6: 277 MB for (16, 2), 101 MB for (20, 2), 44 MB for (18, 3)). The user asked to
   be consulted before files of that size.
4. *The unramified data.* Adding a degree at a prime rewrites `Unram/Qp/Check.lean`, and Lake
   then checks again the classes with f > 1 of that prime (section 24): about 12 hours at
   p = 2 and 16 hours at p = 3. Either the pairs of a prime are added together, or that data
   is split by degree first.
5. *The rebuild risk above.* To be tested before any change of the build settings.
6. *What else needs `native_decide`.* For the B pairs the kernel also checks the list of the
   class (`classOK_listed`), the trie (`trieOK_listed`) and the unramified polynomials. Their
   cost for classes of 100,000 fields and more is not measured.

**Status.** IN PROGRESS. C and D are not started; they wait for the user.

## 27. The free checks before C and D, and a design note: 24 November, later

Asked by the user: "go ahead and do the free check, and the design note". The note is
`nov-24-native-design.md`. Nothing in the library is changed; C and D are not started.
Everything below ran in scratch projects, except one dry run in the repository, which built
nothing.

**[measured] The rebuild risk is real, and there is a layout without it.** A model project:
the three checker files, a file that imports the checker, and a file that imports that file.

- With `precompileModules = true` on the library, Lake rebuilt every file that imports the
  checker, directly or through another file; the checker's own files were not rebuilt.
  Lake's source agrees: the shared libraries of precompiled imports are mixed into a file's
  trace (`Lake/Build/Module.lean`).
- With a second library that has `dynlibs = ["+Enumeration.Checker:dynlib",
  "+Enumeration.SplitChecker:dynlib"]` and the first library as it was: the first stayed up
  to date, and a `native_decide` on the whole of (8, 2) class (8, 1) in the second took 4.0 s.
- In the repository, with that stanza added to `lakefile.toml`:
  `lake build --no-build Enumeration` reported all 9,514 jobs up to date, and the default
  targets all 8,974. The stanza was removed again; `git diff lakefile.toml` is empty.
- Compiling the checker to machine code: 1.0 s for `Checker`, 0.25 s for `SplitChecker`,
  0.03 s each to link. About 1.5 s, not the minute of section 26.

**[measured] The static checks, as machine code.**

| Class | Fields | `classOK` | `mkTrie` | `trieOK` |
|---|---|---|---|---|
| (8, 2) class (8, 1) | 1,544 | 2 ms | 7 ms | 6 ms |
| (20, 5) class (20, 1) | 4,565 | 10 ms | 64 ms | 20 ms |
| synthetic, degree 20 | 684,750 | 1.5 s | 34 s | 0.6 s |

True for the two real classes. (20, 5) class (20, 1) was fetched from the LMFDB for this (c =
6, fuel 176); its trees were not run. The synthetic list is that class 150 times over; it
fails the checks by construction and gives times only.

**[measured] The data, in three formats.** One literal as in the pairs done; literals of 256
rows joined by `List.flatten`; text, one row on a line, decoded by `decodeRows` (three lines
of Lean, compiled like the checker).

| Class | Fields | Format | Source | Elaboration | Compiled file | Peak memory |
|---|---|---|---|---|---|---|
| (8, 2) class (8, 1) | 1,544 | one literal | 51 KB | 3.0 s | 8.2 MB | 0.8 GB |
| | | literals of 256 rows | 51 KB | 3.5 s | 7.5 MB | 0.7 GB |
| | | text | 31 KB | 0.14 s | 60 KB | 0.5 GB |
| (20, 5) class (20, 1) | 4,565 | one literal | 322 KB | fails after 12 s | | 1.2 GB |
| | | literals of 256 rows | 323 KB | 22 s | 29 MB | 1.8 GB |
| | | text | 208 KB | 0.15 s | 246 KB | 0.5 GB |
| synthetic, degree 20 | 684,750 | text | 31 MB | 1.5 s | 33 MB | 0.7 GB |

- The one literal fails with the elaborator's limit of 200,000 heartbeats.
- Decoding the text: 1 ms, 7 ms and 1.5 s for the three lists. With the static checks, the
  synthetic list peaks at 1.7 GB.
- So the 6 CPU-hours for the data of the D pairs (sections 25 and 26) do not arise with
  text: a list of the size of the largest D class is read and decoded in 3 s. **[estimated]**
  The text of the D pairs is about 70 MB, at the 2.5 to 3 bytes for a number measured here.

**[measured] The proposed files on the model.** (8, 2) class (8, 1): the list as text, the
trie by `mkTrie`, the static checks as one `native_decide` (0.16 s), the trees as two ranges
of 772 fields in two files built side by side (2.3 s and 2.9 s; 3.1 s on the clock, 5.2 s of
CPU). Axioms of a range: `propext`, `Classical.choice`, `Quot.sound`,
`check0._native.native_decide.ax_1_1`.

**[proved, scratch file against the library]** `checkTargets_drop_of_take`: the check of the
fields `t, …, t + k - 1` and the check from `t + k` on give the check from `t` on, with no
fact about the length of the list. From the existing `checkTargets_append`; axioms
`propext`, `Quot.sound`. The text is in the design note, section 6.

**[checked]** Each of the 16 pairs needs exactly one unramified polynomial that the library
does not have, of degree n. So their unramified data can go into new files, and
`Unram/Qp/Check.lean` need not be written again (the open point of section 24).

**Not checked.** No tree of a class with n ≥ 15 was run. The text format for f > 1 and the
download of 1.38 million rows are not tested.

**Status.** IN PROGRESS. The design waits for the user's decisions (design note, section 4).

## 28. The native path built, and the pilot: 24 November, evening

The user's word: "please commit and write down important notes so far. as long as we don't
lose any past progress. then go ahead with your plans". Commit `5107b39` has the log and the
design note. Then, as planned: a test of the native path on the 8 B pairs in scratch, and the
pilot in the library, the eight small pairs coded C. Codex's review is section 7 of the design
note.

**What was built.**

- `Enumeration/Rows.lean` (the decoder of text), `Enumeration/Ranges.lean`
  (`checkTargets_drop_of_take`), `Enumeration/Coverage.lean` (which pairs the table covers).
  New files of `Enumeration`; nothing existing imports them.
- The library `EnumerationNative`, declared in `lakefile.toml` with
  `dynlibs = ["+Enumeration.Checker:dynlib", "+Enumeration.Rows:dynlib"]`.
- `Enumeration/tools/native.py`, and the option `--native` of `gen_case.py`, `gen_rel.py` and
  `gen_pairs.py`. The rows of a class are fetched in pages of 50,000, each label once, the
  number against `COUNT(*)` (Codex, point 1).
- For the tame classes of the pilot, the conjugates that were missing: (p, f) = (2, 4),
  (2, 6), (7, 7), in `EnumerationNative/Unram/Qp/Check.lean`, checked by the kernel (Codex,
  point 3).

**[checked] Nothing of the 1,042 pairs was touched.** `lake build --no-build Enumeration`
reported all 9,514 jobs up to date after every step. The three generators in their kernel mode
give the existing files byte for byte: `gen_case.py 7 7 --budget 40`, `gen_rel.py 3 3 2
--budget 40` and `gen_pairs.py --all`, each followed by `git status`. `Enumeration` is now
9,517 jobs (the three new files); the root file was built again, nothing else.

**[proved] Which pairs the table covers** (Codex, point 2). `tableKeys_table`: the rows of
`table` are those of the pairs (n, p) with 1 ≤ n ≤ 23 and p < 200 prime, each once, without
the 16 pairs of `nativePairs`; no axioms. `mem_allPairs`, `length_allPairs` (1,058),
`perm_allPairs`: the standard axioms. The file builds in 11 s.

**[measured] The 8 B pairs once more, natively, in scratch.** The 16 wild classes in the
native format (text, `mkTrie`, one static computation, ranges), on the model project. All
true. Nothing of this is in the library; the B pairs stay checked by the kernel.

| Class | Fields | Kernel, in pieces | Native |
|---|---|---|---|
| (8, 2) class (8, 1) | 1,544 | 19,944 s | 5.6 s |
| (14, 2) class (2, 7) | 78 | 36,601 s | 13.6 s |
| (13, 13) class (13, 1) | 169 | 49,386 s | 11.0 s |
| (12, 3) class (6, 2) | 243 | 31,047 s | 13.7 s |
| (12, 3) class (3, 4) | 93 | 25,986 s | 10.0 s |
| all 16 classes | 4,685 | 262,543 s = 72.9 h | 82.6 s |

With 4 jobs: 31 s on the clock, 105 s of CPU for everything. The static checks take 0.2 s for
a class.

**[measured] The pilot: (n, p) = (12, 2), (14, 7), (15, 3), (15, 5), (17, 17), (18, 2),
(19, 19), (23, 23).** `Build completed successfully (9629 jobs)`; 12.0 minutes on the clock
with 4 jobs, after the 65 s of (17, 17), which was built first as a trial. 16 wild classes,
12,486 fields, in 34 ranges. Trees, in seconds of CPU, against the estimate of section 7
divided by 143 and by 16.5:

| (n, p) | Fields | Classes: trees | Pair | Estimate |
|---|---|---|---|---|
| (12, 2) | 5,493 | (12, 1) 28; (6, 2) 4.1; (4, 3) 37; (2, 6) 3.8 | 73 | 120 |
| (14, 7) | 654 | (14, 1) 23; (7, 2) 91 | 114 | 120 |
| (15, 3) | 1,172 | (15, 1) 17.4; (3, 5) 86 | 103 | 150 |
| (15, 5) | 1,012 | (15, 1) 26.6; (5, 3) 149 | 176 | 270 |
| (17, 17) | 290 | (17, 1) 72 | 72 | 60 |
| (18, 2) | 2,991 | (18, 1) 36; (6, 3) 47; (2, 9) 314 | 397 | 360 |
| (19, 19) | 362 | (19, 1) 167 | 167 | 150 |
| (23, 23) | 530 | (23, 1) 625 | 625 | 540 |
| all 8 | 12,504 | | 1,727 | 1,770 |

- These are the first trees with n ≥ 15 run in any mode. The time taken was between 0.6 and
  1.2 times the estimate, pair by pair, and 2 % under it in all.
- Everything else of a class is under 1 s: the data 0.15 s, the static checks 0.2 to 0.5 s.
  The statement file of a class: 2 to 3 s. The files of a prime (`Unram`, `TameCases`,
  `Pairs`): under 5 s together.
- The native library: 108 files, 16,622 lines, 578 KB.

**[checked] Counts and axioms.** `nativeTable`: 8 rows, 12,504 fields; `table`: 1,042 rows,
12,818 fields. `table_complete`: `propext`, `Classical.choice`, `Quot.sound`, as before.
`fullTable_complete : IsCompleteTable (table ++ nativeTable)`: these three and 50 axioms of
`native_decide`, one for the static checks of each of the 16 classes and one for each of the
34 ranges. For (17, 17), (19, 19), (23, 23) also `linked n` and `completeList n`, as for the
pairs of prime degree done by the kernel.

**Two things to know.**

1. *Lake builds a shared library twice.* When several files ask for
   `+Enumeration.Rows:dynlib` at once, Lake starts its build twice, and one of the two fails
   ("no such file or directory"); the build then fails although the library is there. Built
   alone first (`lake build +Enumeration.Checker:dynlib +Enumeration.Rows:dynlib`), it does
   not happen again. Seen once, on the first build.
2. *The files of a prime are written again when a pair is added.* Codex proposed files by
   prime and residue degree for the conjugates (point 3). I kept the layout of `Enumeration`,
   one `Unram`, `TameCases` and `Pairs` file for a prime, because in the native library no
   class file imports them: the wild classes take their unramified polynomials from
   `Enumeration`, which has all the degrees below n. So adding the D pairs builds these small
   files again, seconds each, and no computation of `native_decide`. For review.

**The estimate for the 8 pairs left**, unchanged by the pilot: about 11 CPU-hours for
(20, 5), (21, 3), (21, 7), (22, 2), (22, 11) and about 37 CPU-hours for (16, 2), (20, 2),
(18, 3). Not measured: memory for a range of a real D class (Codex, point 4), and the
download of a class of more than 100,000 rows. **[checked]** The paging itself: (12, 2) class
(12, 1), 3,936 rows, fetched in four pages of 1,000 gives the same rows as in one page.

**Status.** IN PROGRESS. 1,050 of the 1,058 pairs: 1,042 by the kernel, 8 by `native_decide`.
Not started, and waiting for the user: the five large pairs coded C and the three coded D,
1,367,964 fields. Everything since `5107b39` is uncommitted.

## 29. The five large C pairs, and the D pairs prepared: 24 to 25 November

The user's word, after the estimate of the time for the 8 pairs left: "ok, please start as you
see fit, and commit now". Commit `040e840` has the native library and the pilot.

**[measured] (n, p) = (20, 5), (21, 3), (21, 7), (22, 2), (22, 11).** 11 wild classes, 32,645
fields, in 61 ranges. `Build completed successfully (9727 jobs)`, 22:51 to 01:42: 2.84 hours
on the clock with 4 jobs, 10.34 hours of CPU. Trees, in seconds of CPU:

| (n, p) | Fields | Classes: trees | Pair | Estimate |
|---|---|---|---|---|
| (20, 5) | 7,587 | (20, 1) 906; (10, 2) 1,711; (5, 4) 4,739 | 7,356 | 8,600 |
| (21, 3) | 10,004 | (21, 1) 611; (3, 7) 10,036 | 10,647 | 12,900 |
| (21, 7) | 3,784 | (21, 1) 761; (7, 3) 5,088 | 5,849 | 7,500 |
| (22, 2) | 8,942 | (22, 1) 334; (2, 11) 7,854 | 8,188 | 4,300 |
| (22, 11) | 2,346 | (22, 1) 845; (11, 2) 4,231 | 5,076 | 5,400 |
| all 5 | 32,663 | | 37,116 | 38,700 |

- 4 % under the estimate in all; (22, 2) took 1.9 times its estimate, the others 0.8 to 0.95.
- The class with the small ramification index and the large residue degree takes most of the
  time of its pair, as in the pilot: (2, 11) takes 10.5 s for a field, (22, 1) 0.04 s.
- The longest range took 2,370 s; the ranges were sized from the estimates of the pairs, not
  from the classes. For the D pairs they are sized from samples (below).
- All 13 pairs coded C are now in `nativeTable`: 45,167 fields.

**[measured] The download of the D classes.** All 12 wild classes of (16, 2), (20, 2),
(18, 3), in pages of 50,000 rows, each label once, the number against `COUNT(*)`: (16, 2)
class (16, 1), 765,088 rows in 16 pages, in 206 s with the writing of its files; 1.85 GB at
the peak of the generator. The lists were retrieved on 24 November; the rows that
`gen_pairs.py` fetches for its own checks of these classes, on 25 November.

**[measured] The D pairs sampled, before they are run.** On the scratch model, for each
class: the static part, then the trees of 48 fields, 6 at each of 8 places from the first
field to the last. Every sample is true.

| (n, p) | Class | Fields | Per field | Whole class | Memory of a job |
|---|---|---|---|---|---|
| (16, 2) | (16, 1) | 765,088 | 44 ms | 9.4 h | 2.0 GB |
| | (8, 2) | 116,692 | 0.1 s | 3.1 h | 0.7 GB |
| | (4, 4) | 8,188 | 0.1 s | 12 min | 0.5 GB |
| | (2, 8) | 142 | 0.6 s | 1.5 min | 0.5 GB |
| (20, 2) | (20, 1) | 259,968 | 55 ms | 3.9 h | 1.1 GB |
| | (4, 5) | 52,032 | 0.28 to 0.36 s | 4 to 5 h | 0.6 GB |
| | (10, 2) | 2,110 | 0.1 s | 3.5 min | 0.5 GB |
| | (2, 10) | 430 | 4.4 s | 32 min | 0.5 GB |
| (18, 3) | (18, 1) | 91,995 | 95 ms | 2.4 h | 0.65 GB |
| | (9, 2) | 36,849 | 0.21 s | 2.2 h | 0.55 GB |
| | (6, 3) | 1,283 | 0.5 s | 11 min | 0.5 GB |
| | (3, 6) | 517 | 2.4 s | 20 min | 0.5 GB |

- Together about 27 CPU-hours: 13 for (16, 2), 9 for (20, 2), 5 for (18, 3). The model of
  section 25 said 37. A sample of 48 fields is small; these are rough.
- A job of (16, 2) class (16, 1) reads the text and computes the trie in 16 s and needs 2.0
  GB; its static part takes 28 s. The 6 fields at the end of the list of 765,088 took 74 ms,
  the 6 at the start 363 ms: the lookup by index does not show (Codex, point 4).
- From these the classes are divided into 95 ranges of about 20 CPU-minutes: (16, 1) 28,
  (8, 2) 10, (4, 4) 2, (2, 8) 1; (20, 1) 12, (4, 5) 16, (10, 2) 1, (2, 10) 4; (18, 1) 8,
  (9, 2) 8, (6, 3) 2, (3, 6) 3.
- The text of the D pairs is 52 MB; the native library 55 MB on disk, 353 files.

**The D pairs generated.** `gen_pairs.py --native` with all 16 pairs: 1,380,468 fields. The
conjugates (3, 9), (5, 10), (11, 11) are written with the others. With all 16 pairs in, the
generator writes `tableKeys_nativeTable : tableKeys nativeTable = nativePairs` and
`tableKeys_fullTable : (tableKeys (table ++ nativeTable)).Perm allPairs`.

**Running.** The build of the D pairs, 4 jobs, started 01:50 on 25 November. Its result is
in section 30.

## 30. The D pairs, and the whole table: 25 November

**[measured] (n, p) = (16, 2), (20, 2), (18, 3).** 12 wild classes, 1,335,294 fields, in 95
ranges. `Build completed successfully (9874 jobs)`, 01:49 to 08:37: 6.79 hours on the clock
with 4 jobs, 26.6 hours of CPU. Trees, against the samples of section 29:

| (n, p) | Class | Fields | Ranges | Trees | From the sample | Longest range |
|---|---|---|---|---|---|---|
| (16, 2) | (16, 1) | 765,088 | 28 | 34,760 s = 9.7 h | 9.4 h | 1,414 s |
| | (8, 2) | 116,692 | 10 | 11,976 s = 3.3 h | 3.1 h | 1,394 s |
| | (4, 4) | 8,188 | 2 | 784 s | 12 min | 467 s |
| | (2, 8) | 142 | 1 | 69 s | 1.5 min | 69 s |
| (20, 2) | (20, 1) | 259,968 | 12 | 13,870 s = 3.9 h | 3.9 h | 1,233 s |
| | (4, 5) | 52,032 | 16 | 14,890 s = 4.1 h | 4 to 5 h | 1,248 s |
| | (10, 2) | 2,110 | 1 | 190 s | 3.5 min | 190 s |
| | (2, 10) | 430 | 4 | 1,562 s | 32 min | 692 s |
| (18, 3) | (18, 1) | 91,995 | 8 | 7,524 s = 2.1 h | 2.4 h | 1,252 s |
| | (9, 2) | 36,849 | 8 | 8,598 s = 2.4 h | 2.2 h | 1,290 s |
| | (6, 3) | 1,283 | 2 | 443 s | 11 min | 257 s |
| | (3, 6) | 517 | 3 | 1,068 s | 20 min | 510 s |

- By pair: (16, 2) 13.2 CPU-hours, (20, 2) 8.5, (18, 3) 4.9; together 95,734 s = 26.6 hours.
  The samples said 27; the model of section 25 said 37.
- The static part of a class: 24 s for (16, 2) class (16, 1), under 10 s for the others. All
  the other files of the three pairs: 103 s together.
- The build was not stopped and nothing was run again.

**[measured] All 16 pairs.** Trees: 1,727 s (section 28), 37,116 s (section 29), 95,734 s:
134,577 s = 37.4 CPU-hours. On the clock, 4 jobs: 12 minutes, 2.84 hours, 6.79 hours: 9.8
hours. Section 25 estimated about 48 CPU-hours.

**[checked] The whole table.** `lake build Enumeration EnumerationNative`: all 9,876 jobs up
to date after the two root files were built again with the new status. Evaluated in Lean:

- `nativeTable`: 16 rows, 1,380,468 fields. By pair: (12, 2) 5,493; (16, 2) 890,111;
  (18, 2) 2,991; (20, 2) 314,543; (22, 2) 8,942; (15, 3) 1,172; (18, 3) 130,647; (21, 3)
  10,004; (15, 5) 1,012; (20, 5) 7,587; (14, 7) 654; (21, 7) 3,784; (22, 11) 2,346; (17, 17)
  290; (19, 19) 362; (23, 23) 530.
- `table ++ nativeTable`: 1,058 rows, 1,393,286 fields. The LMFDB's table `lf_fields` has
  1,393,286 rows (checked on 20 November).

Axioms, by `#print axioms`:

| Theorem | Axioms |
|---|---|
| `table_complete` (1,042 pairs) | `propext`, `Classical.choice`, `Quot.sound` |
| `tableKeys_table` | none |
| `tableKeys_fullTable` (the whole table has every pair once) | `propext`, `Classical.choice`, `Quot.sound` |
| `nativeTable_complete` (16 pairs) | these three and 229 of `native_decide` |
| `fullTable_complete` (1,058 pairs) | these three and 229 of `native_decide` |

The 229: 39 named `X.static…`, one for each wild class, and 190 named `X.range k…`. No
`sorryAx`.

**What the two theorems say together.** `fullTable_complete`: for every row (n, p, classes)
of `table ++ nativeTable`, p is prime and the fields given by the entries of `classes` are the
extensions of degree n of ℚ_p inside a separable closure, each exactly once.
`tableKeys_fullTable` with `mem_allPairs`: the rows are those of the pairs (n, p) with
1 ≤ n ≤ 23 and p < 200 prime, each pair once.

**Not in this.**

- For the 16 pairs the trees are run as compiled code and taken on trust (229 axioms; Lean's
  compiler, the C compiler, the runtime). The 1,042 other pairs are checked by the kernel.
- The entries are the LMFDB's `unram` and `eisen` as they were retrieved on 20 to 24 November
  by the generators; that the files hold the LMFDB's rows is checked by the generators, not
  by Lean. Lean checks that the lists in the files are complete and without repetition.
- The LMFDB's defining polynomial over ℤ (column `coeffs`) is linked to its entry for 461
  pairs: the 458 of the kernel table and (17, 17), (19, 19), (23, 23).
- The 13 pairs coded C in the kernel: a later goal, by the user's decision; not started.

**Status.** READY FOR REVIEW: the whole table is implemented and checked. Not COMPLETE: the
reviewer (GPT) has not reviewed it. Everything since `040e840` is uncommitted.

## 31. Two measurements for moving pairs to the kernel: 26 November

Asked by the user: experiments on improving the methods, with cheaper agents. Two
measurements, each by a delegated agent working in scratch; nothing in the library was
changed and nothing was built. I checked the sizes of the first table myself; the timings of
the second are the agent's.

**[measured] What the build output of `Enumeration` is** (1.77 GB):

| Kind | Size | Grows with |
|---|---|---|
| `.olean` | 730 MB | the trees |
| `.setup.json` (Lake's list of imported files) | 757 MB | the number of files that import Mathlib: 6.4 MB for each of 172 files |
| `.c` | 227 MB | the plans |
| `.ilean` | 54 MB | the trees |

- For the 16 classes in pieces whose nodes were counted: 603 bytes of `.olean` and 192 bytes
  of `.c` for a node (166 to 1,220 and 36 to 383 by class), against 11 bytes of source; 10.6
  KB of `.olean` for a piece.
- One small class, (6, 2) class (2, 3), compiled in three variants: a plan costs about 4.2 KB
  of `.olean`, its bookkeeping 1.5 KB, a piece 1.2 KB. The `.c` comes from the plans alone.
- Read in Lake's source, not tested: the `.c` file and `.setup.json` are written for every
  file; no option of `lakefile.toml` turns them off.
- So the 8 pairs coded B are about 0.7 GB of output that grows with the trees. **[estimated]**
  In this format the eight small pairs coded C would be about 15 GB, the five large ones about
  300 GB, the three coded D about 800 GB (nodes scaled by the native CPU time).

**[measured] Where the kernel's time goes**, on four real pieces (`cutOK`), 2 or 3 runs each,
within 2 %:

| Class | Piece | Whole | Children | Bounds | Lookup | Rest |
|---|---|---|---|---|---|---|
| (7, 7) class (7, 1) | depth 2 to 7 | 3.30 s | 89 % | 4 % | 3 % | 3 % |
| | depth 7 to 12 | 3.33 s | 89 % | 4 % | 3 % | 4 % |
| (6, 3) class (3, 2) | depth 1 to 3 | 3.79 s | 95 % | 2 % | 2 % | 2 % |
| | depth 3 to 4 | 2.70 s | 95 % | 2 % | 3 % | 1 % |

- Inside a child: for (7, 7), `powers` 53 to 56 %, `findMinpoly` 37 %; for (6, 3) class
  (3, 2), `powers` 24 to 26 %, `findMinpoly` 55 to 57 %.
- The cost of a child does not grow with depth.
- One multiplication in the base costs the kernel 15 µs for (7, 7) and 430 µs for (6, 3)
  class (3, 2).
- **[inferred]** If children cost nothing: 9 times faster for f = 1, 19 times for f > 1; no
  change of the arithmetic can give more. Children as data that the kernel verifies save only
  `findMinpoly`, since the verification needs the powers: 1.5 to 2 times. A faster base
  multiplication: up to 5 or 6 times for f > 1, about 1.2 times for f = 1, where the time is
  in the handling of lists.

**[checked]** In the 23 classes with f > 1 of the native library, 1,694 of 228,168
polynomials (1 %) have all their coefficients in ℤ_p. So nothing is gained from the fact that
the trees of the conjugates coincide for such a polynomial.

**What follows.** With the present algorithm the kernel can gain a factor of a few, at most
9 to 19. That is enough for the eight small pairs coded C and not for the others; I had
guessed 10 to 100 before the measurement, which was too much. Nothing is started.

**[measured] A kernel sample of (17, 17) class (17, 1)**, 26 November
(`tree_size.py 17 17 1 --sample 3 --budget 16`): 289 fields, 263,296 nodes (per field: least
288, median 441, largest 8,703); every tree gives the LMFDB's automorphism count. Three
fields, 9,432 nodes in 657 pieces, in the kernel: 11,952 s, so 1.27 s for a node, and 6.65 GB
at the peak for the one file of the sample. Estimate for the class: 18,340 pieces, 4 MB of
plans, 92.7 hours of kernel time. The time is as expected (3 to 4 CPU-days); the memory is
twice what a file of pieces of the pairs coded B needed (2.5 to 2.9 GB), so two jobs may not
fit in 15 GB. Not started: the move of (17, 17) waits for the user's choice.

