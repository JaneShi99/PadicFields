# Native against kernel: the eight pairs that moved on 30 November 2026

Written by Claude on 30 November 2026, at the user's request, as a table for the paper. Eight
pairs `(n, p)` were first proved with `native_decide` (library `EnumerationNative`, 24 and 25
November) and then again with the kernel alone (library `Enumeration`, 28 to 30 November), by
the traversal with the rules S and C. Their 15 wild classes are compared here. Nothing was
built or measured for this note: the sizes are counted in the repository, the times and the
memory are those recorded in the notes when the classes were built (section 5).

**Not like for like.** The two columns differ in what is trusted and in the method. Native: the
first traversal, run as compiled code, trusted through one axiom for each computation, Lean's
compiler, the C compiler and Lean's runtime. Kernel: the traversal with the rules S and C, in
pieces where a field is too large for one computation, and nothing trusted beyond the kernel
and the three standard axioms. So the table shows what the kernel costs; it does not show the
kernel to be faster or smaller.

## 1. By pair

| pair (n, p) | fields | native lines | native source | native compiled | native CPU, trees | kernel lines | kernel source | kernel compiled | kernel file time | kernel largest file | kernel, first traversal (model) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| (12, 2) | 5,493 | 6,276 | 175 KB | 943 KB | 73 s | 22,321 | 1.4 MB | 81.6 MB | 3.55 h | 2.7 GB | 3 days |
| (14, 7) | 654 | 988 | 35 KB | 324 KB | 114 s | 3,849 | 241 KB | 11.6 MB | 24 min | 1.2 GB | 3 days |
| (15, 3) | 1,172 | 1,519 | 53 KB | 398 KB | 103 s | 9,219 | 606 KB | 23.6 MB | 2.9 h | 2.6 GB | 4 days |
| (15, 5) | 1,012 | 1,354 | 48 KB | 361 KB | 176 s | 6,656 | 435 KB | 20.7 MB | 1.2 h | 1.3 GB | 7 days |
| (17, 17) | 290 | 445 | 17 KB | 151 KB | 72 s | 1,445 | 95 KB | 6.4 MB | 11 min | 1.1 GB | 2 days |
| (19, 19) | 362 | 518 | 22 KB | 159 KB | 167 s | 1,894 | 130 KB | 8.6 MB | 21 min | 1.1 GB | 4 days |
| (22, 11) | 2,346 | 2,817 | 133 KB | 576 KB | 5,076 s | 20,798 | 1.4 MB | 53.2 MB | 7.0 h | 2.9 GB | 5 months |
| (23, 23) | 530 | 728 | 34 KB | 206 KB | 625 s | 3,172 | 230 KB | 14.6 MB | 53 min | 1.8 GB | 14 days |
| **all 8** | 11,859 | 14,645 | 517 KB | 3.1 MB | 6,406 s (1.8 h) | 69,354 | 4.5 MB | 220.3 MB | 16.5 h | 2.9 GB | |

Kernel against native, for the eight pairs together: 4.7 times the lines, 8.8 times the source
in bytes, 71 times the compiled files, 9.3 times the time (file time against CPU of the
trees). In files: 394 against 82.

The columns:

- **fields**: the entries of the lists of the pair, with its tame and unramified ones. The 15
  wild classes have 11,843 of the 11,859; the sizes and the times are those of the wild
  classes only. The tame classes and the unramified polynomials were checked by the kernel
  in both versions, in seconds.
- **lines, source**: the generated Lean files of the wild classes (statement file, static
  checks, data, ranges or parts). KB is 1,000 bytes.
- **compiled**: the `.olean` files of these modules.
- **native CPU, trees**: seconds of CPU of the `native_decide` computations of the trees. The
  rest of a native class is under 1 s, and its statement file 2 to 3 s.
- **kernel file time**: the sum of the times that Lake reports for the files of the class;
  nearly all of it is the kernel. It is CPU of one core, not time on the clock.
- **kernel largest file**: the most memory, not backed by a file, that one file of the pair
  took while it was checked. For the native classes there is only a bound: a file of a range
  took under 0.7 GB.
- **kernel, first traversal (model)**: an estimate, never run. It is the cost model of
  19 November (`nov-19.md`, section 6, column "Kernel today"), fitted to the classes with
  `n ≤ 9` that had been timed in the kernel, for the traversal without the rules. The same
  model, divided by the measured factors for compiled code, predicted the native runs within
  0.6 to 1.2 times, pair by pair (`nov-19.md`, section 28). The model also gives 33 GB for
  one field of (12, 2) as one computation and over 100 GB for the seven other pairs, which
  is why they were not tried.

## 2. By class

| pair | class (e, f) | fields | native files | native lines | native source | native compiled | native CPU, trees | kernel files | kernel lines | kernel source | kernel compiled | kernel file time | kernel largest file |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| (12, 2) | (12, 1) | 3,936 | 5 | 4,167 | 111 KB | 338 KB | 28 s | 81 | 15,245 | 982 KB | 59.9 MB | 8,485 s | 2.7 GB (`Check`) |
| (12, 2) | (6, 2) | 156 | 5 | 333 | 12 KB | 161 KB | 4.1 s | 6 | 936 | 58 KB | 2.6 MB | 235 s | 1.2 GB |
| (12, 2) | (4, 3) | 1,344 | 5 | 1,546 | 43 KB | 234 KB | 37 s | 25 | 5,098 | 342 KB | 17.2 MB | 3,234 s | 1.9 GB (`Check`) |
| (12, 2) | (2, 6) | 54 | 5 | 230 | 9 KB | 210 KB | 3.8 s | 8 | 1,042 | 63 KB | 2.0 MB | 811 s | 1.1 GB |
| (14, 7) | (14, 1) | 434 | 5 | 593 | 20 KB | 157 KB | 23 s | 14 | 2,296 | 143 KB | 7.5 MB | 8 min | 1.2 GB |
| (14, 7) | (7, 2) | 217 | 5 | 395 | 15 KB | 167 KB | 91 s | 9 | 1,553 | 98 KB | 4.1 MB | 978 s | 1.0 GB |
| (15, 3) | (15, 1) | 969 | 5 | 1,139 | 38 KB | 193 KB | 17.4 s | 22 | 3,662 | 243 KB | 14.7 MB | 955 s | 2.6 GB (`Check`) |
| (15, 3) | (3, 5) | 201 | 5 | 380 | 14 KB | 205 KB | 86 s | 43 | 5,557 | 363 KB | 8.9 MB | 9,638 s | 2.1 GB |
| (15, 5) | (15, 1) | 745 | 5 | 910 | 32 KB | 180 KB | 26.6 s | 17 | 2,829 | 186 KB | 13.5 MB | 684 s | 1.3 GB |
| (15, 5) | (5, 3) | 265 | 5 | 444 | 17 KB | 180 KB | 149 s | 23 | 3,827 | 249 KB | 7.2 MB | 3,592 s | 1.2 GB |
| (17, 17) | (17, 1) | 289 | 5 | 445 | 17 KB | 151 KB | 72 s | 10 | 1,445 | 95 KB | 6.4 MB | 11 min | 1.1 GB |
| (19, 19) | (19, 1) | 361 | 5 | 518 | 22 KB | 159 KB | 167 s | 14 | 1,894 | 130 KB | 8.6 MB | 21 min | 1.1 GB |
| (22, 11) | (22, 1) | 1,562 | 6 | 1,765 | 84 KB | 296 KB | 845 s | 44 | 9,553 | 649 KB | 31.5 MB | 5,966 s | 2.9 GB |
| (22, 11) | (11, 2) | 781 | 9 | 1,052 | 49 KB | 280 KB | 4,231 s | 54 | 11,245 | 708 KB | 21.7 MB | 19,271 s | 2.1 GB |
| (23, 23) | (23, 1) | 529 | 7 | 728 | 34 KB | 206 KB | 625 s | 24 | 3,172 | 230 KB | 14.6 MB | 53 min | 1.8 GB (`Check`) |

`Check` marks a class whose largest file is the file of the static checks; otherwise it is a
part file of trees.

## 3. Rule S alone against the rules S and C

Five of the classes were built in the kernel twice: first under rule S alone (28 and 29
November), then under S and C (30 November). Both are measured, and these are like for like.

| pair | class (e, f) | file time, S | file time, S and C | largest file, S | largest file, S and C | lines, S | lines, S and C |
|---|---|---|---|---|---|---|---|
| (17, 17) | (17, 1) | 21 min | 11 min | 6.5 GB | 1.1 GB | 1,163 | 1,445 |
| (19, 19) | (19, 1) | 37 min | 21 min | 5.9 GB | 1.1 GB | 1,951 | 1,894 |
| (23, 23) | (23, 1) | 93 min | 53 min | 5.7 GB | 1.8 GB | 3,089 | 3,172 |
| (14, 7) | (14, 1) | 77 min | 8 min | 6.4 GB | 1.2 GB | 2,964 | 2,296 |
| (14, 7) | (7, 2) | 111 min | 16 min | 5.8 GB | 1.0 GB | 2,574 | 1,553 |
| **all 5** | | 5.6 h | 1.8 h | | | 11,741 | 10,360 |

Rule U is not in any of these numbers: it was tried as a prototype, is not proved, and no class
uses it (`Nov26.md`, sections 19, 27 and 29).

## 4. What is not recorded

- **Native memory**, by class or by pair: only the bound of 0.7 GB for a file of a range.
- **Native time on the clock**, by class or by pair. The runs were of several pairs at once,
  with 4 jobs: 12.0 minutes for seven of these pairs with (18, 2), and 2.84 hours for (22, 11)
  with four other pairs.
- **Kernel time on the clock** for most classes: the builds ran with one or two jobs, several
  classes in a run. Where it is recorded it is about half the file time with two jobs.
- **Kernel file time to the second** for four of the five classes of section 3: the note has
  minutes.
- The largest memory is the largest file in most notes, and the largest process in those of
  (15, 5); with two jobs the build took up to 4.2 GB together.

Two points on the counts. The compiled files of the kernel classes leave out 13 files
(1.1 MB) that are left in the build folder from the first build of (14, 7) and have no source
any more. And (12, 2) class (12, 1) was built twice (8,485 s, then 8,231 s after a change of
a comment line); the table has the first.

## 5. Where the numbers come from

- **Sizes.** Native: the files of `EnumerationNative/Cases/<X>` in commit `99a5e77`, the last
  that has them (82 files and 14,645 lines, which is what `ed70101` removed). Kernel:
  `Enumeration/Cases/<X>` in commit `9089c7a`. Compiled: the `.olean` files under
  `.lake/build/lib/lean` for these modules; those of the native classes are from 24 and 25
  November and were still in the build folder. Counted by an Opus agent and counted again
  independently by Claude: the 30 rows agree.
- **Native CPU of the trees.** `nov-19.md`, section 28 (the table of the pilot) and section 29
  (the table with (22, 11)).
- **Native memory.** The text of `EnumerationNative.lean` in commit `99a5e77`.
- **Kernel times and memory.** `Nov26.md`: section 26 for (15, 5), section 27 for (15, 3),
  section 28 for (12, 2) and (22, 11), section 29 for the five classes of section 3 here (the
  table there has both builds), and the 16.5 hours of the 15 classes together.
- **The model.** `nov-19.md`, section 6.
