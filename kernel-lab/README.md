# Removing `native_decide` from the 8 pairs: measurements, a dry run and a plan

2026-12-11, at `84ae877`. This directory is a Lake project of its own, without mathlib: it
builds `../Enumeration/{Checker,Traversal,RuleC,Rows}.lean` as they are, and the prototypes in
`Lab/`. Nothing outside this directory changes, and no file here is imported by the
repository. "Frozen" below means those files of `Enumeration` as they are. How to rerun
everything: §7.

## 1. The short answer

The kernel is not the obstacle; the list-based arithmetic is. On real fields of the D pairs, two
changes that need little new proof make a whole field cost **0.1 to 1 s of kernel time** instead
of **2 to 22 s**, with peak memory under 1 GB instead of up to 8 GB:

1. **Packed children.** A nonzero-residue child's polynomial `χ'` is checked by `χ'(θ) ≡ 0` in
   `(ℤ/p^c)[X]/(χ)` on Kronecker-packed natural numbers (one GMP product per polynomial product,
   Barrett reduction by the monic `χ`). `χ'` itself is untrusted (certificate, or computed in the
   kernel by any method), exactly as in the frozen `child`.
2. **Table-driven node bookkeeping.** `levelBound2` and `selTerms` recompute `v_p(C(r, j) χ_r)` for
   all `e²/2` pairs at every node. Only the `j` where `v_p(C(r, j))` reaches a new strict minimum
   can attain the least weight, so a per-class table of those candidates suffices.

The compiled dry run over all 1,368,582 fields of the 24 wild classes (§2a) accepts every field.
A kernel calibration on 263 of them puts the 16 classes with small `q` (1,363,318 fields) at
**about 240 kernel CPU-hours**, under 2.1 GB a field (about a day on a 16-core, 128 GB machine
with 12 jobs). Today's rules S and C would need about 1,400 kernel-hours for (16, 2) class (16, 1)
alone, and the November estimates were "years". The 8 classes with `q ≥ 256` (5,264 fields) need
§4 first.

For **large residue fields** the cost is the first level and rule C's enumeration of all `q`
residues, not the trees. In every large-`q` class each listed polynomial has the same first digit
and `gcd(e, q − 1) = 1`, so exactly one unit multiple per twist survives: solving for it instead
of trying all `q − 1` takes (22, 2) class (2, 11) from 22,517 trees per field to 11 (§4).

## 2. Measurements

### Today's rules S and C on the D pairs (never measured before: the static checks did not fit)

Compiled, 40 fields of (16, 2) class (16, 1): 2.4 ms a field (44 ms with the first checker);
27 nodes, 7.5 children with `γ ≠ 0`, depth at most 17. The whole class is about 30 minutes as
compiled code.

Kernel, frozen code (a field's trie pruned to the paths its lookups visit, keeping every
visited node's `maxD` and the emptiness of every child, so the traversal is identical):

| (16, 1) field | children `γ ≠ 0` | kernel | peak memory |
|---|---|---|---|
| 191272 | 2 | 2.0 s | 1.2 GB |
| 382544 | 7 | 6.6 s | 3.0 GB |
| 592943 | 22 | 22 s | 8.3 GB |

One frozen `child` with `γ ≠ 0`: 0.64 s (e = 16, c = 12), 0.72 s (18, 8), 0.87 s (20, 6),
1.2 s (21, 6). `levelBound2` 8 ms a node, `kidsC` 25 to 44 ms a node. So (16, 1) is about
765,088 × 6.5 s ≈ 1,400 kernel-hours today.

### The two changes

| | frozen | packed / tables |
|---|---|---|
| child check, e = 16 to 21 | 0.6 to 1.2 s | 7 to 9 ms (incl. elaborating the statement) |
| field 191272 / 382544 / 592943 | 2.0 / 6.6 / 22 s | 0.17 / 0.35 / 0.9 s |
| peak memory of those fields | 1.2 / 3.0 / 8.3 GB | 0.5 / 0.6 / 0.8 GB |

Checked against the frozen code, compiled: the packed check accepts the frozen `child`'s
polynomial and rejects a perturbed one on all 90 logged children of (16, 2), (18, 3), (20, 5),
(21, 7) (p = 2, 3, 5, 7); the tables give the frozen `levelBound2` and `selTerms` (up to order)
on all 1,800 (node, depth) pairs tried.

Kernel, whole fields, packed children with tables (`decide +kernel`; `#print axioms` gives
`propext` only), one job: 17 fields of (16, 1), (20, 1), (18, 3) class (18, 1), (20, 5) class
(20, 1), (21, 7) class (21, 1), all true, 0.1 to 0.4 s a field (one at 1.0 s), at most 0.8 GB.
Six jobs at once, 24 fields of (16, 1) and 12 of (20, 1): 0.55 s a field on average after the
start-up of Lean, at most 1.2 s, at most 0.72 GB.

After the two changes a node costs about 12 ms, mostly the trie lookup (`digit` by `getD` and a
division at each of up to `e c` levels). Packed digit keys would cut that further; not tried.

## 2a. The dry run and the kernel budget

Program `Lab/Dry.lean` (`dry`, run by `tools/run_dry.sh`). Totals per class in
`results/dry_summary.json` and, for the rerun of the `f > 1` classes with the packed check,
`results/dry_pk_summary.json`; the per-field counts and the certificates are not committed
(§7 rewrites them).

**What ran.** The traversal meant for the kernel, as compiled code: rule S; rule C with the
table bookkeeping; rule U at the first level (only the `δ` whose first digit `δ^e a₀ / p mod p`
is a first digit of the class); children with `γ ≠ 0` from the frozen `child`, written in DFS
order as the certificate. At every node the frozen `levelBound2` and `kidsC` were also run and
compared. Every `f = 1` child was also checked by the packed check of §1. Every `f > 1` child
was checked by a packed check over the base too (below), and a perturbed copy of each child had
to be rejected.

**Result.** All 24 wild classes, 1,368,582 fields (the other 27 of the 1,368,609 are tame or
unramified), 82 jobs, 576 s on the clock with 14 jobs, 1.7 CPU-hours:

- every field is accepted, with the claimed number of leaves;
- 32.6 M nodes, and no disagreement between the tables and the frozen functions at any of them;
- 7.93 M children with `γ ≠ 0`, every one accepted by its packed check; the 1,039,587 of
  `f > 1` also with the perturbed copy rejected.

**Packed check for `f > 1`** (`Lab/PackedG.lean`). An element `∑ a_ij X^i Y^j` of `A[X]`,
`A = (ℤ/p^c)[Y]/(ν)`, is packed with block `i` for `X^i` and slot `j` of a block for `Y^j`,
blocks of `2f − 1` slots so that a product stays inside its block. A product is one product of
natural numbers; every block is reduced modulo `ν` by Barrett in `Y` (masks for the high and low
slots of all blocks at once), then the whole modulo `χ` by Barrett in `X` with coefficients in
`A`. Both `μ`'s are untrusted and checked as before. In the kernel: 30 to 60 ms a child against
1.1 s for the frozen `child` (e = 8, f = 2 and e = 4, f = 5; wall clock, while another job
loaded the machine).

**Kernel calibration.** For each class, random fields plus the two heaviest (most children, most
nodes): 263 fields, each written as a kernel file with its trie pruned to the paths it visits
(`Lab/KGen.lean`, `kgen`; f = 1 by `rootLeavesCTU`, f > 1 by `G.checkGC`, both in
`Lab/TravU.lean`). All 263 are accepted by `decide +kernel`. Times are CPU seconds less the
0.27 s of an empty file. The estimate is the mean of two: mean time × fields, and a fit of time
on nodes and children applied to the exact totals (235 and 248 hours).

| pair | class | q | fields | nodes/field | children γ≠0 /field | max children | kernel s/field | worst s, GB | kernel h |
|---|---|---|---|---|---|---|---|---|---|
| (16, 2) | (16, 1) | 2 | 765,088 | 26.0 | 6.93 | 48 | 0.57 | 3.4, 1.2 | 122 |
| (20, 2) | (20, 1) | 2 | 259,968 | 26.8 | 3.99 | 13 | 0.57 | 1.3, 0.7 | 41 |
| (16, 2) | (8, 2) | 4 | 116,692 | 17.7 | 6.66 | 42 | 0.46 | 1.6, 0.7 | 15 |
| (18, 3) | (18, 1) | 3 | 91,995 | 21.2 | 5.71 | 32 | 0.52 | 2.1, 0.8 | 13 |
| (20, 2) | (4, 5) | 32 | 52,032 | 13.6 | 2.89 | 20 | 2.50 | 5.9, 2.1 | 41 |
| (18, 3) | (9, 2) | 9 | 36,849 | 8.7 | 1.91 | 28 | 0.28 | 1.3, 0.7 | 3.0 |
| (21, 3) | (21, 1) | 3 | 8,745 | 10.9 | 0.75 | 2 | 0.23 | 0.6, 0.5 | 0.6 |
| (22, 2) | (22, 1) | 2 | 8,190 | 22.5 | 1.00 | 1 | 0.41 | 0.7, 0.5 | 0.5 |
| (16, 2) | (4, 4) | 16 | 8,188 | 12.9 | 3.51 | 29 | 1.02 | 3.2, 1.3 | 2.3 |
| (20, 5) | (20, 1) | 5 | 4,565 | 19.0 | 1.58 | 16 | 0.36 | 1.2, 0.6 | 0.5 |
| (21, 7) | (21, 1) | 7 | 2,835 | 10.4 | 1.00 | 18 | 0.26 | 1.1, 0.6 | 0.2 |
| (20, 2) | (10, 2) | 4 | 2,110 | 17.5 | 1.09 | 3 | 0.30 | 0.7, 0.5 | 0.2 |
| (18, 2) | (18, 1) | 2 | 2,046 | 18.5 | 1.00 | 1 | 0.29 | 0.6, 0.5 | 0.1 |
| (20, 5) | (10, 2) | 25 | 2,030 | 10.1 | 1.22 | 18 | 0.55 | 1.5, 0.7 | 0.3 |
| (18, 3) | (6, 3) | 27 | 1,283 | 16.8 | 1.88 | 16 | 1.01 | 2.2, 0.9 | 0.4 |
| (18, 2) | (6, 3) | 8 | 702 | 14.9 | 1.09 | 3 | 0.44 | 0.9, 0.6 | 0.1 |
| **16 classes, q ≤ 32** | | | **1,363,318** | | | | | **5.9, 2.1** | **≈ 240** |
| (21, 3) | (3, 7) | 2,187 | 1,257 | 10.1 | 0.78 | 14 | | | §4 |
| (20, 5) | (5, 4) | 625 | 985 | 6.0 | 1.00 | 16 | | | §4 |
| (21, 7) | (7, 3) | 343 | 945 | 4.6 | 1.00 | 18 | | | §4 |
| (22, 2) | (2, 11) | 2,048 | 750 | 18.7 | 1.08 | 11 | | | §4 |
| (18, 3) | (3, 6) | 729 | 517 | 9.0 | 0.96 | 17 | | | §4 |
| (20, 2) | (2, 10) | 1,024 | 430 | 17.5 | 1.32 | 19 | | | §4 |
| (18, 2) | (2, 9) | 512 | 238 | 16.1 | 1.28 | 9 | | | §4 |
| (16, 2) | (2, 8) | 256 | 142 | 15.0 | 1.70 | 15 | | | §4 |

**The 8 classes with `q ≥ 256`.** Their fields are small (5 to 19 nodes a field), but rule U's filter
tries all `q − 1` unit multiples for each of the `f` twists, and rule C tests all `q` residues at
each expanding node, in list arithmetic over `A`. One field of (16, 2) class (2, 8) (`q = 256`)
takes 58 s and 16.7 GB in the kernel. (22, 2) class (2, 11) has 9.6 times as many rule-C tests a
field and `f = 11`, so it would not fit in memory. These classes need the two changes of §4. After
them a field is `f` small trees with about one child in all, comparable to the `f > 1` rows
above. (20, 2) class (4, 5) (`q = 32`, 2.5 s a field) would probably also gain from them; not
measured.

**What the budget leaves out.**
- The data: each calibration file carries the trie pruned to its own field. In production the
  class's full trie (or a substitute, §3 item 5) is shared by all fields of a range file, and
  its static checks are separate kernel work. Not yet measured.
- Lean's start-up (0.27 s CPU a file): amortized over a range of fields.
- Where `χ'` comes from: the calibration reads certificates. The dry run wrote all 7.93 M of
  them: 194 MB gzipped, 134 MB of it for (16, 2) class (16, 1). Computing them in the kernel
  instead would add the untrusted computation.

## 3. What has to be built and proved

Nothing in `Checker.lean` or `Statement.lean` changes. The soundness interface already admits
all of this: the tree proof uses `child` only through `child_inv` (`TraversalTree.lean`, line
166), and rules U and C enter through `FirstsSound` and `KidsSound`.

1. **A traversal with a pluggable child.** `exploreR` with a child function and the hypothesis
   that it returns a reduced `χ'` with `χ'(π' + γ π'^(m+1)) ≡ 0 mod p^c` (what `child_spec`
   gives). The proofs of `TraversalTree`/`TraversalSpec` carry over with `child_inv` replaced.
   Small.
2. **Packed arithmetic.** Kronecker packing with no-overflow bounds; Barrett's quotient is exact
   once `μ χ ≡ X^(2e−2)` above degree `e − 1` is checked (one product per node, so `μ` stays
   untrusted); per-slot reduction by a mask (p = 2) or a packed Barrett step (odd p). Conclusion:
   the packed check implies the ring statement of item 1. Medium; the same kind of argument as
   `packedRes_sound`, larger. For `f > 1`, the base `ℤ_p[t]/(ν)` packed as a second variable
   (blocks of `2f − 1` slots, Barrett in both variables): prototyped (`Lab/PackedG.lean`, §2a).
3. **Tables for `levelBound2` and `selTerms`.** Equality with the frozen functions from the
   prefix-minimum lemma; the table is checked once per class. Small.
4. **Where `χ'` comes from.** Either certificates (zero kernel time; for (16, 1) about 6.5
   polynomials a field, 140 MB of raw data for the class), or computed in the kernel by any
   untrusted packed method (Newton's identities with `v_p(e!)` extra digits; no proof needed,
   since the result is checked). Estimated 1.5 to 2 times the check. Decide on olean size.
5. **Data at this scale.** Not prototyped, and the main engineering risk:
   - the lists as packed `Nat` literals instead of `String` (the kernel would unfold `decodeRows`);
   - each range with its own sublist: `listed.getD t` is linear in `t`, so `checkTargets` over a
     765,088-field list is quadratic in the kernel;
   - the static checks in chunks (`classOK`'s `massOK` is global; partial mass sums are easy);
   - the trie: today's `trieOK` needed 10 GB at 2,835 fields. Either a trie given as data and
     checked in parts (`trieOK_of_parts`), or sorted digit keys with binary search, which only
     needs sortedness (linear, chunked) and a range-maximum of the different exponents.
6. **Large `q`** (§4): rule U by solving (small) and rule C on an `𝔽_p`-basis (medium).

The compiled dry run over every field is done (§2a): every field is accepted, the certificates
are written, and the node and child counts give the kernel budget.

## 4. Large residue fields

Compiled survey, rules S and C (per field):

| class | q | trees started | survive the first lookup | residues tested by rule C |
|---|---|---|---|---|
| (22, 2) class (2, 11) | 2,048 | 22,517 | 7.7 | 23,900 |
| (21, 3) class (3, 7) | 2,187 | 15,302 | 3 | 6,560 |
| (20, 2) class (4, 5) | 32 | 155 | 3.5 | 268 |
| (16, 2) class (8, 2) | 4 | 6 | 1.75 | 53 |

**Rule U by solving.** The first informative digit of `δ^e φ(X/δ)` is `ū₀ δ̄^e`. In all these
classes the trie has a single first digit (every listed `a₀ ≡ p mod p²`) and
`gcd(e, q − 1) = 1`, so `δ̄ = (d / ū₀)^(e*)` with `e e* ≡ 1 mod (q − 1)` is the only survivor
(Fermat in `𝔽_q`). Measured with the equivalent filter: 22,517 → 11 trees a field for (2, 11),
15,302 → 7 for (3, 7), 155 → 5 for (4, 5), 6 → 2 for (8, 2); every sampled field still passes.
Kernel cost: one exponentiation in `𝔽_q` per twist. Proof: `FirstsSound`, from the digit of
`scalePoly` at level `e` and the bijectivity of `x ↦ x^e`. Where `g = gcd(e, q − 1) > 1` (only
small `q` here: (18, 3) class (18, 1), (20, 5) class (20, 1), (21, 7) class (21, 1), the classes
(6, 3) of (18, 3) and (10, 2) of (20, 5)), `g` solutions are given and counted.

**Rule C on a basis.** At an expanding node the predicted digit is affine in `γ̄` over `𝔽_p`
whenever the selected Taylor exponents `j` are powers of `p` (the notes' V1-lin prototype found
this at every node). Then: `f` evaluations give the matrix, one solve for each allowed digit gives
a coset of the kernel, and a certificate (particular solution, kernel basis, rank witness, or a
functional for a digit not in the image) replaces `q` tests. Proof: `KidsSound` plus linear
algebra over `ZMod p`.

With both, a field of a large-`q` class is `f` small trees: (2, 11), which the notes put at
hundreds of kernel-hours, becomes minutes. The same rules also speed the compiled path.

## 5. A cheap step meanwhile

`EnumerationNative` still runs the first checker (37 CPU-hours for its 16 pairs in November).
Rules S and C are proved; switching the native classes to `checkTargetsBy … Rules.sc` (as the
kernel classes do) should bring the native build from hours to well under one, for (16, 1) about
30 minutes of compiled time instead of 9.7 hours.

## 6. Suggested order

1. Done: the compiled dry run (§2a). Optionally the switch of §5.
2. Phase 1, `f = 1` (1.14 M of the 1.37 M fields, about 180 kernel-hours): items 1, 2 (p = 2
   and odd p), 3, 4, 5. Move (16, 1), (20, 1), (18, 1) and the `f = 1` classes of the C pairs.
3. Phase 2, `f > 1` (225,150 fields): the packed check over `A` (about 60 kernel-hours for the
   8 classes with `q ≤ 32`), rule U by solving and rule C on a basis (needed for the 8 classes
   with `q ≥ 256`).
4. Then `fullTable_complete` on the three standard axioms, and `EnumerationNative` goes. The
   1,050 pairs already in the kernel could also be rebuilt with the new traversal (90 hours
   today), but nothing requires it.

## 7. Files, and how to rerun

Lean (`lake build` here builds the library and the programs, in seconds):

- `Lab/Packed.lean`: the packed child check for `f = 1` (`Pk.childOK`: `mulmod` with Barrett
  reduction by `χ`, `μ` by packed long division, `muOK`). `Lab/PackedG.lean`: the same for
  `f > 1` (`PkG.childOK`, two variables).
- `Lab/NodeT.lean`: the candidate tables (`cands`) and `lb2`, `sel` (§2).
- `Lab/TravP.lean`, `Lab/TravPT.lean`, `Lab/TravU.lean`: the traversals the kernel files run.
  `rootLeavesCT` (packed certificates, tables, every `δ`), `rootLeavesCTU` (the same with rule U),
  `G.checkGC` (f > 1, packed certificates, tables, rule U), `G.checkG` (f > 1 with the frozen
  `child`).
- `Lab/Dry.lean` (`dry`): the dry run (§2a). `CROSS=1` compares every node with the frozen
  `levelBound2` and `kidsC`, `PK=1` runs the packed checks, `PERTURB=1` requires a perturbed child
  to fail them.
- `Lab/KGen.lean` (`kgen`): kernel files `Lab/K/<class>_<t>.lean`, the trie pruned to the paths
  the traversal visits. `MODE=u` (default) the traversal of §2a; `MODE=t` the same without
  rule U (§2, packed column); `MODE=sc` the frozen `rootLeavesR` with `Rules.sc` (§2, frozen
  column); `MODE=frozenchild` f > 1 with the frozen `child`.
- `Lab/Survey.lean` (`survey`): counts of the frozen S + C traversal per field (§2, §4); `RULEU=1`
  adds the first-digit filter, `DUMP=dir ONLY="t …"` logs the children. `Lab/PkTest.lean`
  (`pktest`), `Lab/NodeTest.lean` (`nodetest`): agreement of `Pk.childOK` and of the tables
  with the frozen code on logged nodes. `Lab/GenCands.lean` (`gencands`): prints the tables.
- `Lab/Bench/`: the kernel timings of §2 and §2a for single steps (frozen `child`, packed check,
  `levelBound2`, `kidsC`, tables; an empty file for Lean's start-up). Check one with
  `lake env lean Lab/Bench/<file>.lean`; `tools/runmany.sh FILE…` prints time and memory.

Python and shell (`tools/`), run from this directory:

```
lake build
python3 tools/extract.py Q2E16 Q2E20 …          # data/<class>/ from EnumerationNative/Cases
python3 tools/plan_jobs.py dry/full             # dry/full/jobs.txt, all 24 classes
CROSS=1 PK=1 tools/run_dry.sh dry/full 14       # the dry run (§2a), 10 minutes with 14 jobs
python3 tools/drysum.py dry/full                # the totals, dry/full/summary.json
python3 tools/calib.py                          # 279 kernel files, dry/calib/fields.txt
grep -v -E "^(Q2E2F|Q3E3F|Q5E5F4|Q7E7F3)" dry/calib/fields.txt > dry/calib/small.txt
JOBS=6 tools/run_calib.sh dry/calib/small.txt   # the kernel calibration (§2a)
python3 tools/calsum.py                         # the budget
```

Classes are named by their directories in `EnumerationNative/Cases` (`Q2E16` is (16, 2) class
(16, 1)). `tools/barrett.py` tests the exactness of Barrett's quotient; `tools/firstdigits.py`
counts the first digits of each class (§4). `results/`: the totals of the dry run, the
calibration times (`cls t real user sys maxRSS-MB rc`) and their summary, and the jobs as run.
The kernel files use `decide +kernel` only; `#print axioms` on one gives `propext`.
