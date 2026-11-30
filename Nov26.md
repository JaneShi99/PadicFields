# Proposal: a faster way to compute the children of a tree node

26 November 2026. **Status: a proposal for discussion.** Nothing is implemented and nothing
was measured for it beyond the profile of `nov-19.md`, section 31. The enumeration milestone
(1,058 pairs) is COMPLETE and is not changed by this note.

The rule of the project stands: G4–G6 and their completion criteria may not be added to,
split, renamed, weakened or replaced without the user's approval; GPT reviews before
COMPLETE; the user handles commits.

## 1. Why

The kernel is about 3,000 times slower than compiled code, so 16 pairs are checked by
`native_decide`. Measured (`nov-19.md`, section 31): computing the children of tree nodes is
89 % of the kernel's time for a class with f = 1 and 95 % for a class with f = 2. So the
present algorithm can gain at most 9 to 19 times from cheaper children, and anything beyond
that needs fewer children.

## 2. What the checker does now (`Enumeration/Checker.lean`, `child`)

A node is an Eisenstein polynomial χ of degree e, of a uniformizer π, with a level m. For
**every** residue γ, p^f of them, the checker computes the polynomial χ' of the uniformizer
π + γ π^(m+1):

1. θ = X + γ X^(m+1) modulo χ (`theta`);
2. the powers 1, θ, …, θ^e, by e general products modulo χ (`powers`, `mul`): about 2 e³
   multiplications in the base ring;
3. the monic χ' of degree e with χ'(θ) = 0, by a triangular solve of c + 1 passes, each pass
   gaining one p-adic digit (`findMinpoly`, `solve`, `passAux`): about (c + 1) e²
   multiplications; then the check χ'(θ) = 0 (`evalIsZero`);
4. the lookup of χ' in the trie of the listed polynomials (`lookup`), which rejects most
   children.

Measured split of a child: for (7, 7) class (7, 1), step 2 is 53 to 56 % and step 3 is 37 %;
for (6, 3) class (3, 2), step 2 is 24 to 26 % and step 3 is 55 to 57 %.

## 3. The suggested changes

### A. Start the solve from the parent, and stop when the trie has rejected the child

- *Warm start.* χ' is close to χ: θ − X = γ X^(m+1) has valuation (m + 1) / e. Start the
  solve from the coefficients of χ, so that the residual is already divisible by a power p^v
  that grows with m. The number of passes that do any work falls from c + 1 to about c − v.
- *Early exit.* After k passes the solution is final below the p-adic digit k. Interleave the
  lookup with the passes: descend the trie with the digits that are final, and stop as soon
  as the trie is empty. A rejected child then costs the powers and the few passes up to the
  digit that decides.
- *Soundness.* A lemma that the passes only add multiples of p^k after pass k, so that a
  rejection on final digits is a rejection of χ'. No new number theory.
- *Expected gain.* Most of step 3 for rejected children: up to about 1.5 times for f = 1 and
  2 times for f > 1. **Not measured.**

### B. One big number for a ring element

- A coefficient vector of length e (and for f > 1 its f components) packed into one natural
  number, products by Kronecker substitution. The kernel multiplies big numbers fast and
  handles lists slowly; for f = 1 the profile puts the time in the handling of lists.
- *Soundness.* A model proof for the packed ring, as `packedRes_sound` for the residue field.
- *Expected gain.* A few times on step 2. **Not measured.** The profile bounds a faster base
  multiplication alone at 5 to 6 times for f > 1 and 1.2 times for f = 1; packing whole
  elements is a larger change than that and is not covered by the bound.

### C. Do not try all p^f residues: solve for the ones that survive

- *The claim, from memory, to be checked against the sources* (Monge, "A family of
  Eisenstein polynomials generating totally ramified extensions, identification of
  extensions and construction of class fields", 2014; Pauli and Sinclair, "Enumerating
  extensions of (π)-adic fields with given invariants", 2017). For m ≥ 1, the polynomials χ
  and χ' agree below a level L(m) given by the ramification polygon of χ, and at that level
  their difference depends on γ through the residual polynomial of the polygon, which is
  additive: a sum of terms a_s γ^(p^s). So γ ↦ (deciding digit) is an 𝔽_p-linear map of the
  residue field.
- *Use.* The surviving γ are the solutions of A(γ) = d for the few digits d that the trie
  allows: a coset of the kernel of an f × f system over 𝔽_p. The checker would compute A
  once for a node and visit only that coset.
- *Expected gain.* The number of children of a node falls from p^f towards the number of
  survivors: for (22, 2) class (2, 11), from 2,048; for (21, 3) class (3, 7), from 2,187. The
  classes with small e and large f took 80 to 96 % of the time of the pairs coded C. It
  would speed up the native runs as well. **Not measured.**
- *Soundness.* This needs the claim as a theorem in Lean, about the checker's arithmetic. I
  do not know a way to get it from a computation at each node alone. This is the expensive
  part, and the one I am least sure of.

### What I no longer suggest

Sharing work among the children of a node (θ^k = Σ C(k, j) γ^j X^(k + j m), with the powers of
X reduced once for the node). In chat I said that it saves most of step 2. Counting again: it
replaces about 2 e³ multiplications for a child by about e³ / 2, a factor of 4 on step 2 at
best, and it needs e² products for a node first, so it pays only where p^f is much larger
than e. Change C aims at the same classes and gains far more.

## 4. Constraints

- `Enumeration/Checker.lean` is frozen: a change to it repeats 73 hours of kernel work. A new
  checker is a new function in a new file, with either its own soundness proof or a proof
  that its verdict implies `checkTargets … = true`. No statement of the library changes.
- A new checker must still be usable by `native_decide`, for the pairs that stay there.
- Build output: about 0.8 KB for a tree node today (`nov-19.md`, section 31). Changes A and B
  do not reduce the number of nodes; change C would.

## 5. Measurements to make before any proof

1. For a class with f = 1 and one with f > 1: how many of the p^f children of a node the trie
   rejects, and at which digit.
2. The valuation v of the residual after a warm start, by level m.
3. For two or three nodes: whether the deciding digit is an additive function of γ, by
   computing it for all γ. This tests the claim of change C on real data at no risk.
4. The kernel's time for one packed product against one product on lists, for e = 7 and
   e = 17.

## 6. Questions for the reviewer

1. Is the claim of change C right as stated, and for which m and which shapes of ramification
   polygon? Does it need m ≥ 1 only, or conditions at the breaks?
2. Is there a way to justify change C at each node by a computation the kernel can check,
   without formalizing the theory of the ramification polygon?
3. Is the early exit of change A sound as sketched, given that the passes are triangular
   modulo p?
4. What have I missed: other places where the algorithm does more work than the mathematics
   needs?

## 7. Codex review, 26 November

**Verified in the code and the recorded profile.** Section 2 has the right leading operation
counts for a nonzero representative. `explore` visits all $q=p^f$ representatives of an
expanding node, but `child` returns the parent immediately for zero. The node invariant is
`χ(π) = 0 mod p^c`. For nonzero γ, `findMinpoly` makes exactly `c + 1` passes, then `child`
checks length, reduced codes and `evalIsZero`. Lookup happens in the recursive call, with
the **child's** level bound. Section 31 times `findMinpoly` separately from the final check.
Its 9–19× ceilings apply to eliminating child cost on those four pieces. It gives neither
rejection depths nor the fraction rejected in the large-$f$ cases.

**A (question 3).** A warm start needs both the parent coefficients and the residual
`−χ(θ)` in the power basis of $X$. With $V$ the parent's `levelBound`, the residual is
divisible coefficientwise by at least $p^{⌊V/e⌋}$, since the terms in that basis have
distinct valuation classes modulo $e$. Starting at precision $v$ therefore needs at most
$c-v$ passes once that divisibility is certified. The current loop keeps going even when
the residual is zero. Charge the initial polynomial evaluation against the passes saved.

Early rejection is sound with **two** invariants. Modulo $p$, $X^e=0$ and
$θ^i=X^i(1+γX^m)^i$ for $m≥1$, so the rows in `passAux` have diagonal one and zeros
before the pivot. From a residual in $p^k$, each correction lies in $p^k$ and one sweep
leaves a residual in $p^{k+1}$. Thus the solution is final modulo $p^{k+1}$. After
certifying $k$ digits, inspect only trie levels $H<\min(ek,V_{\rm child})$, where the bound uses depth $m+1$.
For example, cap each coefficient valuation at $k$ in the child bound computed from the
partial solution. This gives a lower bound for every completion. At a compressed leaf, compare only
that certified prefix. A mismatch farther down can discard a valid region. For a proof by
implication to the frozen checker, also prove the skipped `child` succeeds for these bases.
`child_spec` assumes success. Removing all of `findMinpoly` alone would give about 1.49×
and 2.1× on the measured pieces. Actual savings depend on rejection depths and setup cost.

**B.** Kronecker substitution applies to the convolution. For $M=p^c$ and canonical
scalar coefficients, a radix greater than $ef(M-1)^2$ suffices for the raw bivariate
product, with stride at least $2f-1$ between successive $X$-powers. Reduction by $ν$ and $χ$
needs its own carry bounds or intermediate normalization. Prove decoding commutes with
these operations and preserves canonical codes at the list interface. `packedRes_sound`
is a model for that proof at residue precision. A few times on `powers` is plausible but
unmeasured. Time complete reduced products, including any conversion, at the actual $c$.

**C (question 1, checked against the papers).** Take a totally ramified separable extension
of degree $e$ over the checker's unramified base, with residue field $k$, exact monic
Eisenstein polynomial $χ$, and $v_π(π)=1$. Put

$$
ρ(T)=π^{-e}χ(π(1+T)),\quad h=\min_{j≥1}\{v_π(ρ_j)+mj\},\quad
H=e+h=ea+i\ (0≤i<e),\quad S_m(T)=\overline{π^{-h}ρ(π^mT)}.
$$

For every integer $m≥1$, let $χ'$ be the minimal polynomial of **any**
$β=π+γπ^{m+1}+O(π^{m+2})$. The trie digits agree below $H$. At $H$ the exact rule is

$$
\overline{(χ_i-χ'_i)/p^a}=η^a S_m(\bar γ),\qquad η=\overline{π^e/p}=\overline{-χ_0/p}.
$$

Indeed $χ(β)=\sum_{r<e}(χ_r-χ'_r)β^r$, whose nonzero terms have distinct valuations
modulo $e$. Only index $i$ can contribute at weight $H$. The *change* is linear over
$𝔽_p$, so the child's digit is affine in $\bar γ$. Away from a slope $-m$ the supporting
line meets one vertex and $S_m$ is a nonzero scalar times Frobenius to a power, hence
bijective on $k$. At a segment of slope $-m$ with left abscissa $b$, the additive
polynomial is $S_m(T)=T^b A(T)=\sum_s a_sT^{p^s}$ for the usual segment residual
polynomial $A$. It can have a
nontrivial kernel on $k$. No break restriction is needed for additivity. If $S_m(\bar γ)=0$, the
first actual difference can occur later. Later digits have no such linearity guarantee.
The depth-zero scaling by $δ$ is a separate operation. [Monge, Proposition 2 and Lemma 3](https://arxiv.org/pdf/1109.4617#page=5) · [Pauli–Sinclair, §5](https://mat112.uncg.edu/pauli/publications/Pauli-Sinclair_2016_Enumerating.pdf#page=18)

**C (question 2, proposed finite check).** The binomial expansion already in `rowBound`
offers a proof without a polygon library. For $H=\texttt{levelBound}<ec$, retain the terms
$d=\binom rjχ_r$, $j≥1$, of weight $e v_p(d)+r+mj=H$, including $χ_e=1$.
Each contributes $\overline{d/p^v}\,η^{-v}T^j$, $v=v_p(d)$, to the normalized initial
polynomial. Prove this expansion once for every point of the child region. The parent's
error modulo $p^c$ disappears at this weight. The kernel can then check the polynomial's
support for $p$-powers and solve for every allowed digit, including a compressed leaf's
digit. Decode digit labels in the residue basis for field arithmetic. Check coverage of
each linear system's solutions, or just evaluate this small
residue polynomial on all $q$ inputs. Full child construction is needed only for the
retained residues. Use the existing traversal if the check fails or $H=ec$.

For the allowed next digits $D$ after the common prefix, the number retained is
$|\ker S_m|$ times the number of digits in $D$ hit by the affine map. Each hit admits a
whole coset, so all $q$ residues can still pass. Measure those two factors at $q=2048,2187$
before projecting a speedup. The digit identity excludes roots throughout an omitted
region, which suits a direct root-count proof. Preserve multiplicities for retained
residues. `levelsOK` currently counts $q$ tasks per expanded node in a by-child slice.
Fewer attempted children need not mean fewer stored frontier nodes or proportional file savings.

**What I would try first (question 4).** For large $f$, try the residue-only scan above
before implementing matrix solves. Time the $q-1$ initial `scalePoly` roots per twist
separately, since C only prunes below them. For cheaper full children, first specialize
$e=2$. If $χ=X^2+uX+w$ and $θ=s+tX$, its polynomial is
$Y^2-(2s-tu)Y+(s^2-stu+t^2w)$ by trace and norm. Cache $X^{m+1}\bmod χ$ across siblings.
For general $e$, the diagonal-one proof in A also removes `pivotInv`, which calls
`grBase.inv` by exponentiation for every row. For sparse allowed-digit sets, store just
the occupied trie edges. Today `Trie.build` filters the list once per possible digit
and `descend` indexes a linked list. These are proposals for a new checker.
The existing milestone remains indivisible. Any change to G4–G6 or their completion
criteria requires explicit user approval.

## 8. Measurements, 26 to 27 November

Two delegated agents, in scratch; nothing in the library was changed and nothing was built.
The timings are the agents'; I did not run them again.

**[measured] The children of a node.** An instrumented copy of the traversal, which gave the
checker's leaves on every sampled field. Samples: 8 fields of (17, 17) class (17, 1), 5 of
(22, 2) class (2, 11), 5 of (21, 3) class (3, 7).

| | (17, 1), q = 17 | (2, 11), q = 2,048 | (3, 7), q = 2,187 |
|---|---|---|---|
| Expanding nodes | 675 | 48 | 50 |
| Nonzero γ tried today | 10,800 | 98,256 | 109,300 |
| Nonzero γ that survive the lookup | 470 | 15 | 6 |
| Survivors for a node: mean, largest | 0.70, 16 | 0.31, 1 | 0.12, 2 |
| Rejected at the first new digit, level H | all 10,330 | all 98,241 | all 109,294 |
| Nodes where the digit at H is affine in γ | all 675 | all 48 | all 50 |
| Kernel of the linear part | 1; 17 at one node | 1; 2 at 15 nodes | 1; 3 at one node |
| What a filter on that digit alone retains | 470 | 15 | 6 |
| Share of the time in the first level | under 1.5 % | 5.5 % | 3.4 % |

- The claim of change C held at all 773 nodes, for every γ, and the filter on the one digit
  was exact: it kept the survivors and nothing else. No child was rejected at a later digit.
- The first level (the q − 1 roots of `scalePoly` for each twist) is not pruned by change C,
  and is what remains: 2.5 to 36 % of the time of a field of (2, 11), by field.

**[measured] The kernel on the other changes**, three runs each, spread at most 2 to 5 %:

| Change | Measured | Whole child, inferred |
|---|---|---|
| Closed form for e = 2 (trace and norm) | 12.0 to 13.1 times faster than `child`, same polynomials; (2, 11) and (14, 2) class (2, 7) | 7 to 8 times for a class with e = 2 |
| Warm start of the solve | 24 to 36 % of `findMinpoly` saved; 1 to 3 of the 7 passes do no work | 1.1 times for f = 1, 1.2 to 1.25 for f = 2 |
| Without `pivotInv` | the same results on every item | small |
| Packed product, e = 7 and e = 17 | 2.2 times faster than the product on lists; the time is in splitting and reducing, not in the multiplication | 1.4 times for f = 1 |

**What follows.**

- Change C is the one that matters. On these samples it leaves 1 child in 20 for (17, 1) and
  1 in several thousand for the two classes with large f. **[inferred]** For those two the
  time left is the first level: about 18 and 29 times faster, natively and in the kernel. For
  (17, 1) the children fall 23 times and the rest of a piece is 11 %, so about 7 times.
- The closed form for e = 2 is 12 times on a child, but after change C few children are
  left; it matters only if C is not built.
- The warm start and the packed product give 1.1 to 1.4 times. They are not worth a new
  proof now.
- **[estimated]** With change C alone the eight small pairs coded C would be about a week of
  kernel CPU instead of two months, and (17, 17) about 14 hours instead of 93. The five large
  pairs would still be months, unless the first level is made cheaper as well.

**Not done.** Change C is not built or proved; the proof route is the one of section 7
(the binomial expansion of `rowBound`). The samples are small: 18 fields in three classes.

## 9. Change C as a prototype, 28 November

An unverified prototype of change C (source: `Nov26-filter-prototype.lean.txt`; `keepV1` gives
the residues whose digit at the level H is in the trie) was run against the checker. The gate
set by the user: go ahead only if kernel time falls and disk falls too, or at least the new
lines are few.

**The filter is right on whole classes [measured, compiled].** Three classes, 315,236 children
at 16,486 expanding nodes: the filter never drops a child that the checker keeps, and the digit
formula is right at every node.

| class | children today | kept | compiled, today | compiled, filter |
|---|---|---|---|---|
| (7, 7) class (7, 1), 49 fields | 6,132 | 918 | 175 ms | 22 ms |
| (14, 2) class (2, 7), 78 fields | 50,432 | 508 | 12.9 s | 1.7 s |
| (17, 17) class (17, 1), 289 fields | 258,672 | 15,488 | 72.3 s | 2.7 s |

**Kernel time [measured].**
- (7, 7), all 243 pieces of the class as they are cut today: 589 s with the checker, 54 s with
  the filter (10.9 times).
- (14, 2) class (2, 7), three pieces: 7.9, 8.4, 8.0 s with the checker; 0.69, 0.69, 3.3 s with
  the filter.
- (17, 17), re-cut at the budget 16: field 0, four pieces, 2.7 s in all (the first five of its
  65 pieces today take 36 s; all 65 about 560 s **[inferred]**); field 8, 2.6 s; field 32, the
  largest tree of the class, 37 pieces, 595 s (573 pieces today, not timed; about 2.4 hours
  **[inferred]** from 8,703 children).
- A child with γ = 0 is cheap (about 0.05 s for e = 17); another child costs 1.0 to 1.1 s with
  or without the filter. The gain is in the children not computed.

**Disk: pieces and plans when the trees are cut again with the filter [measured].** Same
planner, same budget; the filtered planner visits the kept children only. The unmodified
planner gives the 243 pieces of (7, 7) and the text of its `Part` files exactly.

| class | fields | budget | pieces | plan text as written to `Part` files |
|---|---|---|---|---|
| (7, 7) | all 49 | 40 | 243 → 70 | 32.4 KB → 14.2 KB |
| (17, 17) | 0 to 9 | 16 | 650 → 40 | 76.1 KB → 5.8 KB |
| (17, 17) | 32 | 16 | 573 → 37 | not counted |

Every new piece passes the filtered checker compiled, and `planOK` holds for the new plans.
The size of the `.olean` files was not measured.

**Memory [measured].** A file with pieces of field 32 of (17, 17) peaks at 5.9 GB, with or
without the filter (5.2 GB for field 0 today; 0.8 GB for field 0 with the filter). Two files
at a time on this machine, not four.

**[inferred] (17, 17) as a whole with the filter:** 7,902 of the kept children have γ ≠ 0, so
about 3 hours of kernel CPU instead of 93; about 1,500 pieces instead of 18,340; about 0.3 MB
of plans instead of 4 MB.

**Lines.** The proof is planned in `Nov26-proof-plan.md`: 1,300 to 1,850 lines written by
hand, once, next to 10,457 lines of general theory today. No generated proofs.

**Against the gate.** Kernel time: yes, 11 times for (7, 7) and about 30 times for (17, 17).
Disk: yes for (17, 17) (13 times less plan text on ten fields); 2.3 times for (7, 7), which is
in the kernel already and stays as it is. Lines: 12 to 18 % more theory.

**The two classes with large f [measured, compiled]; details in `Nov26-prototype.md`.** A
variant evaluates the residue polynomial on a basis over F_p and extends by additivity
("V1-lin"; it checks first that the exponents are powers of p, which held at every node).
With it the filtered traversal accepts every field of both classes, and on ten fields of each
the digit agrees with the full child for every γ.

| class | fields | compiled, today | compiled, V1-lin |
|---|---|---|---|
| (22, 2) class (2, 11) | 750 | 7,854 s | 553 s |
| (21, 3) class (3, 7) | 1,257 | 10,036 s | 530 s |

Most of what is left there (about 89 % where measured) is the first level, which change C
does not touch. With the variant that evaluates all q residues the gain is smaller (about 7
and 12 times, inferred from one slice of each class). No expanding node had V = e c, so the
fallback never ran. In the three classes with f > 1 the filter keeps a few children that
their own lookup then rejects (216, 40 and 12).

**Not done.** The re-cut of all 289 fields of (17, 17). Kernel times for the two classes with
large f. Nothing is proved beyond the ring lemma of `Nov26-DigitLemma.lean.txt`; the proof
plan covers the variant that evaluates all q residues, not V1-lin, whose additivity is not
described by `Base.Model`.

## 10. What change C makes more expensive, 28 November

Nothing measured became more expensive as a whole: kernel and compiled times both fall.

**Slightly worse [measured].**
- A piece where the filter removes nothing: the first-level piece of field 14 of (7, 7) takes
  0.72 s in the kernel instead of 0.65 s.
- A piece of the new cut can be longer than the longest piece today: 3.78 s against 3.60 s on
  (7, 7), at the same budget.

**No better [measured].**
- Memory: a file with pieces of field 32 of (17, 17) peaks at 5.9 GB with the filter; without
  it the samples gave 5.2 to 6.65 GB.
- A child that is computed costs the same (1.0 to 1.1 s for e = 17, γ ≠ 0).

**New costs that the timings do not show.**
- The proof: 1,300 to 1,850 lines by hand, and a review of new theory.
- A second traversal with its own soundness proof next to `Checker.lean`, which is frozen, and
  one more mode in the generators.
- The build of the new theory files: not measured (the ring lemma, 375 lines, checks in 2.9 s).

**Against leaving (17, 17) as it is.** Today its trees are 72 s of compiled code, under 2 GB,
in one range file. In the kernel with the filter: about 3 hours **[inferred]**, 5.9 GB, about
1,500 pieces **[inferred]**. The filter lowers the price of the kernel; it does not remove it.

**Not measured.** The size of the `.olean` files; the time outside the kernel for the new
plans (negligible on (7, 7): 54.1 s in all, 54 s of it in the kernel).

## 11. Which of the 16 native pairs could move to the kernel: an estimate, 28 November

**[estimated throughout; nothing was run for this section.]** Method: kernel seconds =
compiled seconds of the trees (`nov-19.md` sections 28 to 30) × the ratio of kernel to
compiled time, ÷ the gain of the filter.

- The ratio, measured on classes that are in the kernel: 3,560 for (8, 2) class (8, 1); 4,490
  for (13, 13) class (13, 1); 4,635 for (17, 17) class (17, 1) (from the sample); 2,690 for
  (14, 2) class (2, 7); 2,266 and 2,600 for (12, 3) classes (6, 2) and (3, 4). Used here:
  4,300 to 4,700 for f = 1 and e from 12 to 18; 5,000 to 5,500 for e ≥ 19 (extrapolated);
  2,500 to 2,600 for f > 1; 3,000 for f = 2 and e ≥ 8 (a guess).
- The gain, measured compiled: 8 for (7, 7); 27 for (17, 17); 7.4 for (14, 2) class (2, 7);
  about 7 (14 with V1-lin) for (22, 2) class (2, 11); about 12 (19 with V1-lin) for (21, 3)
  class (3, 7). The original projection used q = p^f as a ceiling for unmeasured gains.
  That assumption gives no bound on time: the zero child is cheap and the nonzero children
  can be expensive. The measured 27-fold gain at q = 17 already exceeds q. Read the
  “over” figures in sections 11–12 as model estimates. Section 16 proposes a way to
  revise them using timings of the work actually removed.

| pair | classes: compiled s today | kernel today | kernel with filter | limit |
|---|---|---|---|---|
| (17, 17) | (17, 1) 72 | 93 h (sampled) | 3 h | |
| (19, 19) | (19, 1) 167 | 220 h | 8 h | memory above 6 GB likely |
| (14, 7) | (14, 1) 23; (7, 2) 91 | 90 h | 10 h | |
| (15, 3) | (15, 1) 17.4; (3, 5) 86 | 85 h | 17 h | (15, 1) has q = 3 |
| (15, 5) | (15, 1) 26.6; (5, 3) 149 | 140 h | 19 h | |
| (23, 23) | (23, 1) 625 | 950 h | 30 h | memory may not fit in 15 GB |
| (12, 2) | (12, 1) 28; (6, 2) 4.1; (4, 3) 37; (2, 6) 3.8 | 65 h | 33 h | (12, 1) has q = 2 |
| (18, 2) | (18, 1) 36; (6, 3) 47; (2, 9) 314 | 310 h | 70 h | (18, 1), and the first level of (2, 9) |
| the 8 small pairs | 1,727 | 1,950 h | 190 h | |
| (22, 11) | (22, 1) 845; (11, 2) 4,231 | 4,700 h | 370 h | |
| (21, 7) | (21, 1) 761; (7, 3) 5,088 | 4,700 h | 440 h | |
| (20, 5) | (20, 1) 906; (10, 2) 1,711; (5, 4) 4,739 | 6,100 h | 780 h | |
| (22, 2) | (22, 1) 334; (2, 11) 7,854 | 6,100 h | 700 to 1,100 h | (22, 1) has q = 2; first level of (2, 11) |
| (21, 3) | (21, 1) 611; (3, 7) 10,036 | 8,100 h | 800 to 1,000 h | (21, 1) has q = 3; first level of (3, 7) |
| the 5 large C pairs | 37,116 | 30,000 h | 3,100 to 3,700 h | |
| (18, 3) | 17,633 | 18,000 h | over 4,800 h | section 12 |
| (20, 2) | 30,512 | 31,000 h | over 11,000 h | section 12 |
| (16, 2) | 47,589 | 54,000 h | over 24,000 h | section 12 |

**Reading.**
- The eight small pairs: about 190 kernel hours with the filter, 2.6 times the kernel library
  of today (73 h); with two jobs at a time for the memory, about four days on this machine.
- The five large C pairs: 370 to 1,100 hours each. Not on this machine.
- The three D pairs: years. Their cost is in classes with f = 1 and p = 2 or 3.
- With all eight small pairs moved, 8 native pairs are left, and they hold 99 % of the fields
  checked natively: the small pairs have 12,504 of 1,380,468. `fullTable_complete` would still
  rest on `native_decide`.

**Weak points.** The gains for q not measured; the ratio for e ≥ 19; the memory for e = 19 and
23 (one data point: 5.9 GB at e = 17); the gains were measured compiled, and in the kernel
only on (7, 7), on three pieces of (14, 2) and on three fields of (17, 17). A pair may be off
by a factor of two either way.

## 12. The D pairs class by class: partial results, 28 November

**[estimated; nothing was run.]** Same method as section 11.

| pair | class | fields | q | compiled s | kernel today | kernel with filter |
|---|---|---|---|---|---|---|
| (16, 2) | (16, 1) | 765,088 | 2 | 34,760 | 43,000 h | over 21,000 h |
| | (8, 2) | 116,692 | 4 | 11,976 | 10,000 h | 3,300 to 5,000 h |
| | (4, 4) | 8,188 | 16 | 784 | 550 h | 90 to 140 h |
| | (2, 8) | 142 | 256 | 69 | 50 h | 5 to 7 h |
| (20, 2) | (20, 1) | 259,968 | 2 | 13,870 | 19,000 h | over 9,600 h |
| | (4, 5) | 52,032 | 32 | 14,890 | 10,300 h | 1,300 to 2,100 h |
| | (10, 2) | 2,110 | 4 | 190 | 160 h | 50 to 80 h |
| | (2, 10) | 430 | 1,024 | 1,562 | 1,100 h | 80 to 160 h |
| (18, 3) | (18, 1) | 91,995 | 3 | 7,524 | 9,800 h | over 3,300 h |
| | (9, 2) | 36,849 | 9 | 8,598 | 7,200 h | 1,400 to 2,400 h |
| | (6, 3) | 1,283 | 27 | 443 | 310 h | 40 to 60 h |
| | (3, 6) | 517 | 729 | 1,068 | 770 h | 40 to 65 h |

**Within reach, one class at a time:** (16, 2) classes (2, 8) and (4, 4); (20, 2) classes
(10, 2) and (2, 10); (18, 3) classes (6, 3) and (3, 6). Together 12,670 fields, about 300 to
500 kernel hours with the filter. The other six classes hold 1,322,624 of the 1,335,294 fields
of the D pairs and stay native.

**The cheapest partial result:** (16, 2) class (2, 8), 142 fields: about 50 kernel hours with
the checker of today, so with no new proof; 5 to 7 hours with the filter.

**What a partial result takes.**
1. No new theory to state it or to use it. A class has its own theorems `sound` and
   `complete` (for example `Enumeration.Q2E2F8.complete`), and the row of a pair takes the
   Boolean facts of each class (`isCompleteClass_rel irred conjOK_conjs classOK_listed bound`,
   `isCompleteClass_tot … classOK_listed trieOK_listed check`), however they were proved
   **[read in `EnumerationNative/Pairs/Q2.lean`]**. So a pair can have some classes checked by
   the kernel and others by `native_decide`. The unramified and tame classes of the native
   pairs use no `native_decide` already.
2. The generators: today every wild class of a native pair is native. `gen_pairs.py` needs a
   mode per class, and a decision on where a class checked by the kernel lives when its pair
   is in `EnumerationNative`.
3. For the classes that need the filter: the proof of change C with its version for pieces,
   and for f > 1 the step from the filtered checker to `ClassBound` (`Nov26-proof-plan.md`,
   item 6).
4. The computation of the table above. The memory of kernel pieces for large q is not
   measured; (14, 2) class (2, 7), q = 128, needed pieces cut by children.
5. What is gained: for that class, theorems with the three standard axioms only, and fewer
   axioms of `native_decide` under the pair (for (16, 2) class (2, 8): 2 fewer of 229). The
   pair and `fullTable_complete` still rest on `native_decide` through the other classes.

**Not counted.** For e = 2 the closed form of the child (section 8, 12 times on a child) would
help the classes (2, 8) and (2, 10) further; it needs a proof of its own.

**All the classes of the D pairs [read in `EnumerationNative/Pairs/Q2.lean`, `Q3.lean`].** The
unramified and tame classes are checked by the kernel today.

| pair | class | fields | checked today by |
|---|---|---|---|
| (16, 2): 890,111 | (1, 16) | 1 | kernel (unramified) |
| | (2, 8) | 142 | `native_decide` |
| | (4, 4) | 8,188 | `native_decide` |
| | (8, 2) | 116,692 | `native_decide` |
| | (16, 1) | 765,088 | `native_decide` |
| (20, 2): 314,543 | (1, 20) | 1 | kernel (unramified) |
| | (5, 4) | 2 | kernel (tame) |
| | (2, 10) | 430 | `native_decide` |
| | (10, 2) | 2,110 | `native_decide` |
| | (4, 5) | 52,032 | `native_decide` |
| | (20, 1) | 259,968 | `native_decide` |
| (18, 3): 130,647 | (1, 18) | 1 | kernel (unramified) |
| | (2, 9) | 2 | kernel (tame) |
| | (3, 6) | 517 | `native_decide` |
| | (6, 3) | 1,283 | `native_decide` |
| | (9, 2) | 36,849 | `native_decide` |
| | (18, 1) | 91,995 | `native_decide` |

## 13. The idea of partial classes, 28 November

**The idea.** A pair need not move to the kernel as a whole. The unit that is checked is the
class (e, f) of a pair (n, p), n = e f. Each wild class has its own list, its own trees and its
own theorems, so any single class can be checked by the kernel while the other classes of the
pair stay with `native_decide`. This gives results for the pairs that will never fit as a
whole (the D pairs, the large C pairs): "the LMFDB's list of the extensions of ℚ_p with this e
and this f is complete", on the three standard axioms.

**What the statement is.** Nothing new: the theorems `sound` and `complete` that every class
has today (for example `Enumeration.Q2E2F8.complete` for (16, 2) class (2, 8)). Today they
rest on `native_decide` for the 16 native pairs; for a class moved to the kernel they would
not. The statement about the pair, and `fullTable_complete`, keep their axioms of
`native_decide` until every class of the pair is moved.

**Why no new theory is needed.** The row of a pair is built from the Boolean facts of its
classes, one class at a time (section 12, point 1), and does not ask how they were proved.

**What has to be decided or built.**
1. A mode per class in `gen_pairs.py` (today a native pair has all its wild classes native),
   and the place of a kernel class of a native pair: in `Enumeration` (the library that has
   the three standard axioms only) with the pair in `EnumerationNative`, or all in
   `EnumerationNative`. One interface for both, not a patch per pair.
2. How the result is reported: a table by class, with its axioms, next to the table by pair.
3. Whether a partial pair counts for anything in the milestone. As the contract stands it does
   not: G4–G6 are about the pairs and are not changed by this.

**Candidates [estimated, method of section 11].** The D pairs are in section 12: six classes
within reach, 12,670 fields, 300 to 500 kernel hours with the filter; the cheapest is (16, 2)
class (2, 8), about 50 hours with the checker of today. For the large C pairs:

| pair | class | compiled s | kernel today | kernel with filter |
|---|---|---|---|---|
| (22, 11) | (22, 1) | 845 | 1,170 h | 80 h |
| | (11, 2) | 4,231 | 3,500 h | 290 h |
| (21, 7) | (21, 1) | 761 | 1,060 h | 130 h |
| | (7, 3) | 5,088 | 3,700 h | 310 h |
| (20, 5) | (20, 1) | 906 | 1,260 h | 315 h |
| | (10, 2) | 1,711 | 1,430 h | 180 h |
| | (5, 4) | 4,739 | 3,400 h | 285 h |
| (22, 2) | (22, 1) | 334 | 460 h | 310 h |
| | (2, 11) | 7,854 | 5,700 h | 400 to 770 h |
| (21, 3) | (21, 1) | 611 | 850 h | 425 h |
| | (3, 7) | 10,036 | 7,250 h | 380 to 600 h |

Within reach there, with the filter: (22, 11) class (22, 1), (21, 7) class (21, 1), perhaps
(20, 5) class (10, 2).

**A finer cut, not examined.** Inside a class, the fields of one discriminant exponent. It
would need a count of the extensions by discriminant (Krasner's formula) in place of the mass
of the whole class, which the library does not have as far as I know.

## 14. Would other invariants of local fields make this much faster? A brainstorm, 28 November

**[brainstorm; nothing run, nothing proved. One fact read in the code.]**

**The fact [read].** A branch of a tree stops when `T.maxD < m + 1` (`Checker.lean`, `explore`),
and `maxD` bounds the *different exponents* D of the listed polynomials below the trie node. So
every branch that survives is followed to the depth D. For (17, 17), field 0 (`x^17 + 17`,
D = 33), the plan has nodes at m = 1, …, 32.

**1. The ramification polygon: the largest slope in place of D. The one that would matter.**
Two roots β ≠ β' of ψ have v(β' − β) at most (largest slope of the ramification polygon of ψ)
+ 1: for a larger distance the linear term of ψ(x + β) is alone of least valuation. Beyond that
level a ball holds at most one root of ψ, which is all the leaf rule needs. The largest slope
is read from the valuations of the coefficients, like `rowBound`. D is the *sum* of the
distances to the other roots; the largest slope is their *maximum*.
- (17, 17): the distances are D / 16, about 2, so depth 3 instead of 33. The trees with
  automorphisms (field 32: 16 branches of 32 costly children) would shrink about ten times on
  top of the filter.
- p = 2, e = 16: D up to 79, the largest distance at most about 17: three to five times
  fewer levels.
- Proof: the same tools as change C (the Taylor expansion with Hasse derivatives, valuations
  that are distinct modulo e). A few hundred lines, and the trie stores the slope in place
  of D.

**2. The first level as a power equation.** The first level tries the q − 1 unit multiples
δ π. The lowest digit of the scaled polynomial is the old one times a power of δ, so the δ that
survive solve δ^k = a in the residue field. This is the filter of change C for the level 0,
and it is the 89 % that is left in the classes with large f.

**3. Polygon and residual polynomials as invariants that separate fields.** Little to gain
now: with the filter the trie already rejects the other polynomials at almost no cost. It
would pay only for fields that need no tree at all (alone with their invariants in the list,
and no automorphism possible by the polygon); how many there are is not known, and in the
large classes with p = 2 probably few.

**4. A normal form (Monge's reduced Eisenstein polynomials).** If "two reduced polynomials
give the same field exactly when …" were a theorem, a field would cost a few minimal
polynomials instead of a tree, and a class like (16, 2) class (16, 1) might come down from
tens of thousands of hours to hundreds. This is the only item here that could reach the D
pairs, and it is a large formalization (the whole reduction theory), not a lemma.

**5. Galois invariants** (Galois group, Artin slopes): no help; they are harder to verify than
what the trees verify.

**6. Counts by invariant** (Krasner's formula by discriminant; counts by ramification
polygon): no speed, but they would allow the finer partial results of section 13.

**Not an invariant, but of the same size as item 1:** a child from its parent by a first-order
update instead of a new minimal polynomial (about e² products instead of 2e³).

**Reading.** Items 1 and 2 are extensions of change C and would each give several times more;
together with C they might bring the eight small pairs to tens of hours and some classes of the
large C pairs within reach. None of 1, 2, 3 reaches the large classes of the D pairs; only a
normal form (item 4) could.

## 15. Two further changes, written out: S (stop at the largest slope) and U (the first level by its first digit), 28 November

**Status: ideas, for review. Nothing run, nothing proved.** Tags: **[read]** read in
`Enumeration/Checker.lean` or `Enumeration/Tree.lean`; **[by hand]** worked out on paper here;
**[inferred]**, **[expected]** not checked. Both changes would live in the new traversal of
change C (`Checker.lean` stays frozen). Notation of section 7: a node is `(π', χ, m)`, `π'` a
uniformizer of the field of the tree, `χ` its polynomial modulo `p^c`; its *region* is
`{β : v(β − π') ≥ m + 1}` (`rootsNear`, **[read]**); `t(i, j) = e·v_p(C(i, j) χ_i) + (i − j) +
(m + 1) j` are the terms of `rowBound`, and `V = min(e c, min t(i, j))` is `levelBound`.

### Change S: a leaf as soon as m is above the largest slope of the ramification polygon

**Today [read].** `explore` makes a leaf when `T.maxD < m + 1 && (T.isOnly self || e * c ≤ V)`.
`maxD` bounds the different exponents `D_ψ = v(ψ'(β))` of the polynomials `ψ` of `T`. The
reason: `D_ψ` is the sum of `v(β − β')` over the other roots `β'`, so two roots of `ψ` are at
distance at most `D_ψ`, and a region of depth `m ≥ D_ψ` holds at most one. Every branch that
survives is therefore followed to the depth `D`, even when `T` is `{self}` long before.
Example: (17, 17), field 0, `x^17 + 17`, `D = 33`: the plan has nodes at m = 1, …, 32.

**The change.** At the node compute, in the loop of `levelBound`, two minima instead of one:
`W₁ = min_i t(i, 1)` and `W₂ = min_{j ≥ 2, i} t(i, j)`. New rule for a leaf:

    (W₁ < W₂ && W₁ < e * c  ||  T.maxD < m + 1)  &&  (T.isOnly self || e * c ≤ V)

The old test stays as an alternative, so the new rule is never later than the old one.

**Claim S1 [by hand].** If `ψ` is monic Eisenstein of degree `e` and, for the terms of `ψ` at
the depth `m`, `W₁(ψ) < W₂(ψ)` and `W₁(ψ) < e c`, then `ψ` has at most one root in a region of
depth `m`. Proof: let `β ≠ β'` be two roots in the region, `s = v(β' − β) ≥ m + 1`. Then
`0 = ψ(β') = ∑_{j ≥ 1} ψ^{[j]}(β) (β' − β)^j` (Hasse derivatives; `v(β) = 1`). The term `j = 1`
has valuation exactly `W₁ + (s − m − 1)`: the valuations `e·v_p(i ψ_i) + i − 1` are distinct
modulo `e`, and `W₁ < e c` makes the least of them exact. A term `j ≥ 2` has valuation at least
`W₂ + j (s − m − 1)`, which is larger. So the sum is not zero.

**Claim S2 [by hand]: the test on χ is enough.** If `W₁(χ) < W₂(χ)` and `W₁(χ) < e c`, then
`V = W₁(χ)`, and every `ψ` that passes `agrees` against `χ` at `V` (so every `ψ` of `T`) has
`W₁(ψ) = V < W₂(ψ)`. Proof: `ψ_i = χ_i + p^{a_i} u_i` with `a_i = ⌈(V − i) / e⌉`. A term of `ψ`
either is at least the term of `χ`, or comes from `p^{a_i} u_i` and is at least `V + m j`; for
`j ≥ 2` both are above `V`. For `j = 1` and the index `i₁` where `χ` attains `V`, the part
`p^{a} u` has larger valuation than `i₁ χ_{i₁}`, so the term of `ψ` is `V` as well; the other
`i` give more than `V`. So S1 applies to every `ψ` of `T`, and a leaf counts each at most
once, as today. No new data: the trie and its `D` are unchanged.

**What it means.** `W₁ < W₂` at the depth `m` says: `m` is larger than every slope of the
ramification polygon of `χ` (the Newton polygon of `χ(π' x + π') / π'^e`), whose largest slope
is `λ = max_{j ≥ 2} (w₁ − w_j) / (j − 1)`, `w_j = min_i (e·v_p(C(i, j) χ_i) + i)`, `w₁ = D + 1`.
So the depth of a branch becomes `⌊λ⌋ + 1` in place of `D`. Since the sum of the distances
`v(β − β') − 1` is `D − e + 1`, always `⌊λ⌋ + 1 ≤ D − e + 2`.

**Claim S3 [expected; not needed for soundness].** At the first node with `m > λ`, every
Eisenstein polynomial that agrees with `χ` below the level `V = D + 1 + m` has exactly one
root in the region (Newton polygon of `ψ(x + π')`: one segment of slope at least `m + 1`, then
slopes at most `λ + 1`). So `T` is then the set of the listed polynomials of this field, and
for a list without repetition `T = {self}`: the leaf is made at once, and no node deeper than
`⌊λ⌋ + 1` is ever visited. If `T` is larger there, the list is wrong and the check fails, as
it should.

**Sizes [by hand], for the fields of the largest D.**

| class | D | largest slope λ | depth today | depth with S |
|---|---|---|---|---|
| (17, 1), p = 17 | 33 | 17/16 | 33 | 2 |
| (22, 1), p = 11 | 43 | 2.2 | 43 | 3 |
| (21, 1), p = 7 | 41 | 3.5 | 41 | 4 |
| (20, 1), p = 5 | 39 | 5 | 39 | 6 |
| (21, 1), p = 3 | 41 | 10.5 | 41 | 11 |
| (16, 1), p = 2, `x^16 − 2` | 79 | 16 | 79 | 17 |
| (22, 1), p = 2 | 43 | 22 | 43 | 23 |
| e = 3, p = 3 | 5 | 1.5 | 5 | 2 |
| e = 2, p = 2 | 3 | 2 | 3 | 3 |

**[inferred]** With change C a tree is its branches times its depth, so S divides what is left
by about `D / (λ + 1)`: ten times and more for large p (the heavy trees of (17, 17), with 16
branches of 32 costly children, would have 16 branches of one), two to five times for p = 2,
nothing for e = 2. (17, 17) might go from about 3 hours to under half an hour. The classes
(16, 1), (20, 1), (18, 1) of the D pairs gain about 4 times, not enough.

**Proof [expected].** A few hundred lines, with what exists: the Taylor expansion with Hasse
derivatives (`le_addVal_aeval_of_close`), the valuations distinct modulo e (`addVal_aeval_eq`),
`levelBound_le_term`, and for S2 `eqMod_of_le` and `vp_eq_of_dvd`. In `explore'_sound` the new
leaf is one more case of the leaf that exists.

**Risks.** The exactness of the term `j = 1` when `vp` is capped at `c` (the condition
`W₁ < e c` is meant to cover it; to be checked against `Base.Model`). The plans and the fuel of
the pieces assume the depths of today; they only get smaller.

### Change U: the first level by its first digit

**Today [read].** `rootLeaves` tries every nonzero residue `δ` (`Bs.reps.tail`, q − 1 values):
it builds the polynomial of `δ π` (`scalePoly`: coefficients `φ_i δ^(e − i)`, each power by
repeated multiplication), then `explore … 1`, which computes `levelBound` and the `lookup`.
For f > 1, `checkTarget` does this for each of the f twists. Most `δ` end at an empty lookup.
After change C this is most of what is left in the classes with large f (about 89 % where
measured, section 9).

**The fact [read + by hand].** At m = 1, `V ≥ e + 1`, so the lookup always follows the digit of
the level `e`: the digit at `p¹` of the constant coefficient, which for `δ π` is the digit of
`φ₀ δ^e`. In the residue field this is `d₀(φ) · δ̄^e`. (The levels below `e` hold zeros.)

**U1: test that digit first.** Compute `Bs.digit (φ₀ · δ^e) 1` only; skip `δ` when the trie has
nothing under that digit at the level `e` (the `allowedDigits` of change C, at the node reached
by `e` zeros; when a leaf comes earlier, the digit of its polynomial). For the `δ` that are
kept, go on as today.
- Soundness can be a statement about code only: for a skipped `δ` the old `explore` returns
  `some []`, because `descend` reaches `empty` (or `confirm` fails on the leaf, by `digit_eq`).
  So the new `rootLeaves` *equals* the old one, and `rootLeaves_sound` is used as it is.
  **[expected]** About a hundred lines, all about tries. Unlike for change C, implying the old
  verdict is true here.
- Gain: `scalePoly`, `levelBound` and the lookup are saved for the skipped `δ`; the product
  `φ₀ · δ^e` is still computed q − 1 times. Small when e is small (for e = 2 `scalePoly` is three
  products), so U1 alone does not remove the 89 %.

**U2: a table of the e-th powers of the residues, once per class.** Data `powTable`: for each
residue `a`, the list of the `δ` with `δ̄^e = a`. A Boolean check, run once per class like
`trieOK`, says that every `δ` of `Bs.reps.tail` stands in the row of its e-th power. Then for
a field and a twist: for each allowed digit `d` of the level `e`, take the row of `d / d₀(φ)`.
The work is proportional to the number of allowed digits (often one) instead of q − 1.
- For e a power of p the map `δ ↦ δ^e` is a bijection of the residues: one `δ` for each
  allowed digit. In general at most `gcd(e', q − 1)`, `e'` the part of e prime to p.
- Soundness needs: the digit at `p¹` of a product is the product of the residues (does
  `Base.Model` give this? `digit_eq` and `Setting.semB` are what I know of), a division in the
  residue field, and the table check. No Frobenius is needed: the table replaces it.
- **[inferred]** The first level becomes negligible: up to nine times more for the classes
  with large f on top of change C with V1-lin ((22, 2) class (2, 11): 553 s compiled → about
  60 s; (21, 3) class (3, 7): 530 s → about 60 s). For f = 1 the first level is p − 1 values
  and matters only after change S.

**Risk.** If the listed polynomials have many different digits at the level `e`, many `δ` pass
and U gains little. The lists seen so far have one ((17, 17): constant coefficient 17).

### Before any proof: one measurement for both

A compiled, instrumented traversal, as was done for change C: per class, the number of nodes
with `W₁ < W₂` that are not yet leaves today (what S removes), the depth reached with S, a
check that `T` is `{self}` at the first such node (claim S3), and at the first level the
number of `δ` that pass the digit test. Classes: (7, 7), (17, 17), (14, 2) class (2, 7),
(22, 2) class (2, 11), (21, 3) class (3, 7), and samples of (16, 2) class (16, 1).

### Questions for the reviewer

1. Are S1 and S2 right as stated? Is the strict inequality `W₁ < W₂` the right condition, and
   is `W₁ < e c` enough for the exactness of the linear term?
2. Is the test on `χ` at the node better than storing `⌊λ⌋ + 1` in the leaves of the trie in
   place of `D`?
3. Is S3 true, so that with S no tree is deeper than `⌊λ⌋ + 1`?
4. For U1, is equality with the old `rootLeaves` the right route? For U2, is a table checked
   by a Boolean acceptable, like the trie?
5. Do S and U together change the order of work? My reading: C, S and U are one new traversal
   with one soundness proof, and S may be worth more than C for the classes with f = 1.

## 16. Combined review and recommended order, 28 November

**Recommendation for discussion.** C predicts one digit before building a child, S stops a
branch once its region holds at most one root per candidate, and U filters the initial unit
multiples. They act at different points. Evaluate their effects separately before choosing
which to put in the new traversal. The three-hour estimate for (17, 17) is still an
extrapolation. The measured comparison on all 243 existing pieces of (7, 7) is 589 s to 54 s.

1. **Measure S and U where each could matter most.** On (17, 17), compare the old traversal,
   C alone, S alone, and C with S on the same fields, including field 32. Record when the
   actual leaf test fires and compare the final verdicts and root-count bounds. On (22, 2)
   class (2, 11) and (21, 3) class (3, 7), compare C alone with C plus U. The earlier
   inspection of the stored rows found that the residue of the constant coefficient divided
   by p is 1 in all 750 and 1,257 rows, respectively. Every twist fixes 1. In both classes
   e = p, so the only compatible initial residue solves δ^p = 1 and is δ = 1. This predicts
   one representative per twist out of 2,047 or 2,186. Time the selection itself, and compare
   the returned leaf lists with the original traversal. For revised cost projections charge
   separately for initial scaling, cheap zero children, expensive retained or skipped
   nonzero children, and the filter. Sample a small-q class before extrapolating to D.

2. **Prove the rule the timed code actually uses.** For C the needed conclusion is that a
   skipped residue contains zero roots of every listed candidate. The scratch lemma computes
   a coefficient congruence. The proof plan extracts its digit using the base arithmetic
   modulo p^c, while the prototype evaluates a polynomial in the residue field using η⁻¹.
   Either prove that these predictors give the same digit under the checker's hypotheses,
   or time the exact predictor covered by the proof. Start with direct evaluation on the
   residues. The basis-linear variant can wait for evidence of a remaining bottleneck.
   [Proof plan](Nov26-proof-plan.md) · [Timed prototype](Nov26-filter-prototype.lean.txt)

   For S, the strict inequalities W₁ < W₂ and W₁ < ec give a plausible proof route.
   At m ≥ 1, coefficient errors from agreement at V have weight at least V + mj > V.
   Prove the at-most-one bound for each candidate with a root in the region. At the
   precision cap use the existing rule, and retain its candidate-identity or full-precision
   condition when deciding to make a leaf.
   S3's stronger existence and depth claims can remain conjectural. For U, start with the
   direct digit test and prove that each omitted initial call returns an empty list at
   positive fuel. If scanning all residues still dominates, check a cached table against
   the direct selection, preserving multiplicities and order when claiming list equality.

3. **Use the 289 wild fields of (17, 17) for the first end-to-end kernel comparison.**
   Include the split-plan proof and time the proved basic filter. If S earns its place in
   step 1, report its incremental effect. Record kernel CPU, elapsed time, peak memory,
   generated plan bytes, compiled `.olean` bytes, and the axioms of the resulting class
   and pair theorems. These measurements answer the user's time and disk question for
   a whole class. Use them before choosing more pairs or investing in a generator mode
   per class. Section 13's mixed kernel/native classes remain an option for later work.

The accepted 1,058-pair enumeration remains one indivisible completed milestone. These
experiments and proofs are proposals. G4–G6 and their completion criteria remain fixed.

## 17. The steps from here, 28 November

Agreed with the user on 28 November, after the review of section 16. Each step ends at a
decision; nothing after a decision starts without it.

| step | what | gives | effort | computation |
|---|---|---|---|---|
| 1 | measure the rules one by one | the time of each of C, S, U on (17, 17), on the two classes with large f and on a sample of (16, 2) class (16, 1); the cost of a rule where it cannot help; the predictor of the proof plan against the one of the prototype | one session | 1 to 2 hours, scratch only |
| 2 | a design note for the new traversal | definitions, statements, how a class uses it, whether pieces are still needed; then Codex reviews it | one session | none |
| 3 | the proofs | S (a few hundred lines), C (about 850), U1 (about 100), the links to the class theorems (300 to 400), pieces (400 to 500) only if still needed | 3 to 6 sessions | minutes |
| 4 | (17, 17) end to end in the kernel | the 289 wild fields; CPU, elapsed time, memory, bytes of plans and of `.olean`, axioms | one session | about 3 hours with C alone |
| 5 | more pairs, if step 4 is convincing | the seven other small pairs, then single classes | several sessions | days, in the background |

**Decisions.** After step 1: which of C, S, U are worth a proof, and whether the large
classes of the D pairs deserve a design. After step 3: Codex reviews the new theory before a
class is built with it. After step 4: the user decides on step 5, which is a long
computation.

**Not now.** The build of (17, 17) without a filter (four days). (16, 2) class (2, 8) with
the checker of today (50 hours). A generator mode per class and a format for the data of the
large D classes.

**Points from the discussion.**
- The rules are sound for every class, so the plan is one traversal with every proved rule on,
  not a choice per class. This rests on the cost of a rule being small where it does not help,
  which is not measured: step 1 times S on a class with e = 2 and U on a class with f = 1. If
  the cost is not small, a switch per class, set by a rule in the generator.
- The work is one tree per field, compared with the whole list through the trie: linear in
  the number of fields (44 ms a field at 765,088 fields, 55 ms at 259,968, 95 ms at 91,995,
  compiled). A small quadratic term is there, not measured: `listed.getD t` walks t cells.
- Fields by step, of 1,393,286: in the kernel today 0.9 %; with the eight small pairs 1.8 %;
  with the large C pairs and the small classes of the D pairs 5.1 %; the other 94.9 % are six
  classes of the D pairs ((16, 2) class (16, 1) alone 54.9 %), and whether the rules reach them
  is what the sample of step 1 is for. For those the data is a second obstacle: the kernel
  cannot read the text that `native_decide` reads.

## 18. Step 1, part A: the rules C and S measured, 28 November

An unverified traversal with two switches (source: `Nov26-step1a-traversal.lean.txt`): C, the
single-digit filter evaluated for every residue, and S, the leaf rule of section 15. With both
off it returns what `rootLeaves` returns. **In every class and variant below the leaf lists
equal those of the checker, `checkTarget` is true on every field run, and the count for claim
S3 (a node where the rule S holds for the first time but `T` is not `{self}`) is 0.**
Everything here is **[measured]** unless marked.

**(17, 17), class (17, 1), all 289 fields, compiled.**

| variant | seconds | children γ = 0 | children γ ≠ 0 | skipped by C | depth of a leaf, max / mean |
|---|---|---|---|---|---|
| checker | 72.7 | 15,216 | 243,456 | | 33 / 28.6 |
| C | 2.76 | 7,586 | 7,902 | 243,184 | 33 / 28.6 |
| S | 0.291 | 49 | 784 | | 2 / 1.57 |
| C and S | 0.140 | 49 | 272 | 512 | 2 / 1.57 |

Without S the depths of the leaves are the different exponents, 17 to 33. With S: 240 leaves
at m = 1 and 321 at m = 2, as predicted by hand. Only 49 nodes expand at all.

**(17, 17) in the kernel, a whole field in one `decide +kernel`.**

| field | C alone (section 9, in pieces) | S alone | C and S |
|---|---|---|---|
| 0 | 2.7 s | 21.8 s, 6.1 GB | 0.97 s, 0.86 GB |
| 8 | 2.6 s | 21.2 s, 6.1 GB | 0.96 s, 0.86 GB |
| 32 | 595 s, 5.9 GB | 21.1 s, 6.1 GB | 21.0 s, 6.1 GB |

A child with γ ≠ 0 costs about 1.3 s; 16 of them in one check need 6.1 GB. **[inferred]** The
class with C and S: 272 such children and 289 fields at about 1 s, so about 10 to 15 minutes
of kernel CPU, against 93 hours with the checker and about 3 hours with C alone; with S alone
about 20 to 25 minutes. No field needs to be cut in pieces for the time; the memory of the 49
nodes that expand (6 GB) is what remains.

**Samples of two large classes of the D pairs, compiled, milliseconds per field (mean).**

| class | fields sampled | checker | C | S | C and S | leaf depth, checker → S |
|---|---|---|---|---|---|---|
| (16, 2) class (16, 1) | 300 of 765,088 | 42.5 | 13.0 | 6.67 | 2.49 | max 79, mean 67 → max 17, mean 15.5 |
| (18, 3) class (18, 1) | 200 of 91,995 | 80.6 | 17.0 | 12.2 | 2.53 | max 53, mean 47 → max 10, mean 9 |

So with q = 2, C alone gives 3.3 times, more than q (the correction of section 16), and C with
S gives 17 and 32 times. Children with γ ≠ 0 that are computed, per field of (16, 1): 135 with
the checker, 34 with C, 22 with S, 7 with both.

**(16, 2) class (16, 1) in the kernel, C and S, a whole field, on a trie reduced to the 300
sampled polynomials** (timing only; compiled, the counts on the reduced trie equal those on the
full one): a typical field (7 children with γ ≠ 0) 8.4 s and 3.2 GB; the largest tree (20) 28.2 s
and 7.7 GB; field 0 (17) 23.4 s and 6.6 GB. **[inferred, crude]** At 9 s a field the class is
about 1,900 kernel hours (80 CPU-days), against the 43,000 hours estimated for the checker.

**The cost of S where it cannot help: (14, 2) class (2, 7), e = 2.** Compiled, whole class,
three runs: 12.98, 13.00, 12.78 s without S and 12.78, 12.80, 13.12 s with it; with C 1.73 s
and with C and S 1.77 s. In the kernel on three pieces: 31 → 33 ms, 22 → 23 ms, 21.4 → 21.5 s.
S changes no count there. So about 1 %, within the noise.

**Failures.** Two kernel runs of whole fields of (14, 2) class (2, 7) ran out of memory (one
was killed at 12.7 GB before a guard was added). They are not measurements.

**Not done.** The checker itself in the kernel on whole fields of (17, 17) (it stays
inferred). Kernel runs of (18, 3) class (18, 1). Kernel runs with the full trie of
(16, 2) class (16, 1): it cannot be written as literal data.

## 19. Step 1, part B: the rule U1 and the predictor of the proof plan, 28 November

Unverified code (source: `Nov26-step1b-traversal.lean.txt`). No mismatch and no failure in any
run. **[measured]** unless marked.

**The predictor that the proof covers.** `predCode` (arithmetic modulo p^c, then one digit;
`Nov26-proof-plan.md`) against the predictor of the prototype (residue field, "V1"):

- Agreement at every expanding node and every γ of the whole classes (7, 7), (17, 17) and
  (14, 2) class (2, 7): 16,486 nodes, 315,236 values of γ; `predCode`, V1 and the digit of the
  child itself are equal every time. No node had V ≥ e c.
- Compiled, whole classes, milliseconds: (7, 7) 174 with the checker, 21 with V1, 17 with
  `predCode`; (17, 17) 72,683 / 2,727 / 2,601; (14, 2) class (2, 7) 12,752 / 1,740 / 1,453.
- Kernel: all 243 pieces of (7, 7): 589 s with the checker, 52.8 s with V1, 49.1 s with
  `predCode`. Pieces 56, 57, 112 of field 0 of (14, 2) class (2, 7): 7.9, 8.4, 8.0 s with the
  checker; 0.69, 0.68, 3.27 s with V1; 0.35, 0.35, 1.08 s with `predCode`.

So the rule that the proof plan proves is the faster one, and point 2 of section 16 is met for
C: the timed rule and the proved rule can be the same.

**U1 on the classes with large f.** Compiled, seconds.

| | (22, 2) class (2, 11), fields 0 to 124 | (21, 3) class (3, 7), fields 0 to 103 |
|---|---|---|
| C (all residues), total | 178.5 | 72.6 |
| of which the first level | 86.7 | 40.7 |
| C with U1, total | 140.0 | 48.3 |
| of which the first level | 48.5 | 16.7 |
| the selection of U1 alone | 49.6 | 17.3 |
| C on a basis (V1-lin) with U1, total | 58.4 | 21.3 |
| unit multiples that pass, per field and twist | 1 of 2,047, always δ = 1 | 1 of 2,186, always δ = 1 |

- The prediction of section 16 holds: exactly one unit multiple passes.
- With U1 the first level *is* the selection: `φ₀ · δ^e` for every δ, about 18 µs each for
  f = 11. U1 saves about 45 % of the first level and 22 % and 34 % of the whole. It does not
  remove the first level; a table (U2) would be needed **[inferred]**.
- The leaf lists of C with U1 equal those of the checker on 10 fields of each class and on all
  of (7, 7).

**The cost of U1 where it cannot help**, compiled, three runs each: (7, 7) 21, 21, 21 ms
without and 20, 20, 20 with; (17, 17) 2,699, 2,660, 2,716 without and 2,713, 2,659, 2,664
with. Within the noise. One unit multiple of 6, and of 16, passes.

**Not done.** U1 in the kernel. `predCode` together with U1 on the classes with large f.

## 20. Reading of step 1, and a recommendation, 28 November

1. **S is the rule that matters most where e is large, and it is the smallest proof.** On
   (17, 17): 250 times compiled alone, and a field in the kernel in 21 s at most. It gives
   nothing for e = 2 and costs about 1 % there.
2. **C is worth its proof as the second rule.** On top of S: 2 times on (17, 17), 2.7 times on
   the sample of (16, 2) class (16, 1), 4.8 times on (18, 3) class (18, 1); alone 7 to 9 times
   on the classes with e = 2. The predictor to prove is `predCode`.
3. **U1 alone is not worth a proof now.** A quarter to a third on the classes with large f,
   nothing elsewhere. Those classes need three things together to move much: U with a table,
   C on a basis, and both proved. Leave them until such a class is a target.
4. **Pieces may not be needed for the first target.** With S no tree of (17, 17) is deeper
   than 2; a field is one check of at most 21 s. The memory of a check with 16 costly children
   (6.1 GB) is the constraint; cutting such a node by children would lower it.
5. **(17, 17) end to end: with S alone about 20 to 25 minutes of kernel CPU [inferred], with S
   and C about 10 to 15.** So the first end-to-end result does not need the proof of C.
6. **The large D classes.** (16, 2) class (16, 1) with S and C: about 9 s a field in the
   kernel on three fields, so about 1,900 hours **[inferred, crude]**, and 3 to 8 GB a field.
   Twenty times better than before and still not a thing for this machine; and its data cannot
   be given to the kernel as it is stored now.

**Recommended order for the proofs (step 3), for the user and the reviewer to decide:** S
first, with the links to the class theorems, then (17, 17) end to end with S alone; then C
(`predCode`); U later, with a table, if a class with large f becomes a target.

## 21. Steps 3 and 4 (phase 1): rule S proved, and (17, 17) class (17, 1) in the kernel, 28 November

**Status: IN PROGRESS. Not reviewed by Codex.** The user said "commit and continue" after the
design note; Codex has not yet read the note (`Nov28-traversal-design.md`) or these proofs.
Nothing of the accepted enumeration was changed: the work is new files, and one generator
(`gen_case.py`) got a new mode. The rule stands: G4–G6 may not be added to, split, renamed,
weakened or replaced without the user's approval; GPT reviews before COMPLETE; the user handles
commits.

**What was built [Lean].** Opus agents wrote the proofs against fixed statements; I checked,
simplified and built them. No `sorry`, no `native_decide`, no new axiom.

| file | holds | lines | the design said |
|---|---|---|---|
| `Enumeration/Traversal.lean` | the definitions of the design note, §1 | 115 | 90 |
| `Enumeration/TraversalSpec.lean` | facts about the code | 269 | 180 |
| `Enumeration/RuleS.lean` | rule S: `eq_of_roots_of_linear_dominant`, `card_rootsNear_le_one_of_S` | 225 | 300 |
| `Enumeration/TraversalTree.lean` | `Rules.Sound`, `exploreR_sound`, `rootLeavesR_sound`, `LeafSound` | 228 | 200 |
| `Enumeration/TraversalNat.lean` | `NatClassBound` and the class theorems for f = 1 | 411 | 400 |
| `Enumeration/TraversalRel.lean` | `classBound_of_checkTargetsBy` (f > 1) | 131 | 100 |
| total | | 1,379 | 1,270 |
| `Enumeration/tools/traversal.py`, and `gen_case.py --traversal s` | the class files | 89 + 70 | ~150 |

**Where it differs from the design note.**
1. **Rule S needs less.** The core lemma does not need that `W₁` is the least weight of the
   terms with `j = 1`. It needs that some term with `j = 1` *has* the weight `W₁`, that the
   terms with `j ≥ 2` have weights at least `W₂ > W₁`, and that the candidate agrees with χ at
   the level `W₁`. The main term then has valuation at most `W₁ + u` and every other term at
   least `W₁ + u + 1` (`u = v(β' − β) − m − 1`). So the lower bound for `W₁` was dropped from
   the statement, and its code fact (`levelBound2_fst_le_term`) from the library.
2. `LeafSound` is in `TraversalTree.lean`, so that the files for f = 1 and f > 1 both import it.
3. Two covering lemmas (`exists_child_of_mem_rootsNear`, `exists_first_of_mem_allRoots`) repeat
   the arguments inside `card_rootsNear_le_sum` and `card_allRoots_le_sum` of `Tree.lean`,
   because the traversal sums over the list that the rules return, not over all residues.
4. `TraversalRel.lean` is done already, though (17, 17) does not need it. Classes with f > 1 have
   their theorem; `gen_rel.py` has no switch yet.
5. Two copied lemmas keep the heartbeat options of their originals (`w_le_of_natClassBound`,
   `card_le_count_of_twist_by`).

**The class (17, 17), class (17, 1) [measured].** Generated by
`Enumeration/tools/gen_case.py 17 17 --traversal s --part 50`, in `Enumeration/Cases/Q17E17/`:
`Check.lean` (the list, a literal trie, the static checks, `leaves`, `fieldOK`; 47 KB), six
files `Part k.lean` with one line `theorem field t : fieldOK t = true := by decide +kernel`
per field (19 KB), and the statement file (12 KB). 78 KB in all. No plans and no pieces.

| | seconds | |
|---|---|---|
| `Check` (static checks) | 5 | |
| `Part1`, fields 0 to 49 | 1,014 | 49 of them expand one node: about 20.7 s and 6.0 to 6.5 GB each |
| `Part2` to `Part6`, 239 fields | 231 | under 1 s a field, 1 GB |
| the statement file | 3 | |
| all, two jobs at once | 1,119 wall (18.7 min) | sum of the files 1,253 s (20.9 min) |

- The estimate for today's checker was 93 hours (section 11). This is about 270 times less.
  The 20 to 25 minutes inferred in section 20 held.
- The fields whose tree goes below the first level are exactly the fields 0 to 48 **[Lean]**.
- `#print axioms` of `Enumeration.Q17E17.complete`, `sound`, `bound`, `check`:
  `propext`, `Classical.choice`, `Quot.sound`. The statement of `complete` is that of the
  native class, word for word.
- The rows fetched today equal the rows cached for the native class (289 labels,
  polynomials, automorphism counts, exponents).
- The three older modes of `gen_case.py` still write the committed files byte for byte:
  checked on (3, 3), on (7, 7) (`--budget 40`) and on the native (17, 17).

**The duplication, for the reviewer.** `TraversalNat.lean` holds versions of the f = 1 class
theorems that take `NatClassBound` in place of a trie and a run of `checkTargets`. About 300
of its lines are copies:

| new | copy of |
|---|---|
| `natClassBound_of_checkTargetsBy` | `checkTarget_sound_id` (`Target.lean`) |
| `isEmpty_algEquiv_of_natClassBound`, `w_le_of_natClassBound`, `class_sound_nb` | `isEmpty_algEquiv_of_checkTarget`, `w_le_of_checkTarget`, `class_sound` (`Fields.lean`) |
| `complete_nb`, `complete_sigma_nb` | `complete`, `complete_sigma` (`Complete.lean`) |
| `complete_tot_nb`, and the section `Prime` | `complete_tot`, section `Prime` (`PrimeDegree.lean`) |
| `isCompleteClass_tot_nb` | `isCompleteClass_tot` (`CompositeDegree.lean`) |
| `card_le_count_of_twist_by`, `classBound_of_checkTargetsBy` (`TraversalRel.lean`) | `card_le_count_of_twist`, `classBound_of_checkTargets` (`RelIso.lean`) |

`natClassBound_of_checkTargets` proves `NatClassBound` from the old checker, so each original
is a one-line consequence of its copy. Deriving the originals that way would delete about 300
lines from five accepted files and re-elaborate the 58 class files above them (no kernel work
is rerun). That is a change to the accepted milestone's files, so it waits for a decision.

**Not done.**
- **Phase 2**, the user's decision: (17, 17) in the kernel table. It edits
  `Enumeration/Pairs/Q17.lean`, `Enumeration/Pairs.lean`, `Enumeration/Coverage.lean`,
  `EnumerationNative/Pairs.lean`, deletes the native class (same namespace) and moves `irred17`
  to `Enumeration/Unram/`. `gen_pairs.py` needs the row for a class with `bound`. The count of
  `native_decide` axioms of `fullTable_complete` would then fall by those of (17, 17).
- `Enumeration.lean` does not import the new files. Build them with
  `lake build Enumeration.Cases.Q17E17 Enumeration.TraversalRel`.
- `gen_rel.py --traversal` (classes with f > 1).
- Rule C (about 760 lines by the design note) and rule U.
- Any other pair or class. None was measured with S alone except (17, 17).

## 22. The other classes under rule S, and a field in pieces, 28 November

After (17, 17), three things: the generator mode for classes with f > 1, a survey of the other
native classes with f = 1 under rule S alone, and a way to check a field in several
computations. Nothing accepted is changed, and no pair or class was built.

**Classes with f > 1.** `gen_rel.py --traversal s` writes a class in the same shape as
`gen_case.py --traversal s` (`Check.lean` with `leaves` and `fieldOK`, the parts, the statement
file with `bound : ClassBound …` from `classBound_of_checkTargetsBy`; `sound` and `complete`
unchanged). Without the option the committed (2, 2, 2) class is written byte for byte.

**The survey, f = 1.** For each class: the number of levels that each field needs (compiled
run), then three fields per level in the kernel, one at a time. "Per field" is the time of the
field's computation alone (file loading subtracted); the totals are sums over the levels from
these samples, not runs. Machine as before; one kernel at a time. The levels are found on the
grid 1, 2, 3, 4, 6, 8, 12, 16, 24 of the fuel, so "24" means 17 to 24, and so on.

| pair, class (n, 1) | fields | levels: fields | heaviest field | total, estimated |
|---|---|---|---|---|
| (17, 17) | 289 | 2: 49, 1: 240 | 21 s, 6.5 GB | 21 min (built, section 21) |
| (19, 19) | 361 | 2: 55, 1: 306 | 37 s, 8.8 GB | 46 min |
| (23, 23) | 529 | 2: 67, 1: 462 | over 11 GB as one computation | 1.6 h in pieces (below) |
| (14, 7) | 434 | 3: 194, 2: 198, 1: 42 | 19 s, 5.3 GB | 80 min |
| (15, 5) | 745 | 4: 525, 3: 160, 2: 48, 1: 12 | 9 s, 3.6 GB | 90 min |
| (15, 3) | 969 | 8: 729, 6: 198, 4: 18, 3: 18, ≤ 2: 6 | 10 s, 4.1 GB | 2.3 h |
| (22, 11) | 1,562 | 3: 482, 2: 950, 1: 130 | over 11 GB as one computation | not timed |
| (18, 2) | 2,046 | 24: 1,536, 16: 384, 12: 96, ≤ 8: 30 | 31 s, 8.3 GB | 15 h |
| (12, 2) | 3,936 | of 1,000 sampled: 16: 504, 12: 384, 8: 73, 6: 30, ≤ 4: 9 | 8 s, 4.1 GB | 6.6 h, within about 30 % |

No field failed its check in the compiled runs. The survey was stopped here to free the
machine for the builds of section 23 (32 minutes of kernel runs used). Left for the survey of
step 4, with the scripts in scratch (`survey/`):

- levels only, no kernel timing: (21, 7) class (21, 1), 2,835 fields (of the first 1,267:
  4: 841, 3: 344, 2: 68, 1: 14); (20, 5) class (20, 1), 4,565 fields (of 804 sampled:
  6: 688, 4: 74, 3: 29, 2: 10, 1: 3);
- not started: (22, 2) class (22, 1), 8,190 fields; (21, 3) class (21, 1), 8,745 fields;
- not surveyed because of their size: (18, 3) class (18, 1), 91,995 fields; (20, 2) class
  (20, 1), 259,968; (16, 2) class (16, 1), 765,088.

Some timings of (18, 2) at 8 levels and more may be a few seconds high: other kernel runs of
mine overlapped them. The (12, 2) values affected were measured again.

**A fault of the generator, found by the survey.** With `--traversal`, `Check.lean` does not
compile for a class of more than about 1,000 fields: `def listed` reaches the recursion limit
at 1,562 fields ((22, 11)), and above about 2,100 fields the elaboration of `listed`, `leaves`
or `trie` runs out of heartbeats ((21, 7), (12, 2)). The survey used scratch copies with
`set_option maxRecDepth` before `listed` and, above 2,100 fields, `maxHeartbeats 0`. The four
classes of steps 2 and 3 have at most 529 fields and are not affected. To be fixed in
`traversal.py` before any larger class.

Reading. With rule S alone the time is minutes to hours where today's checker was estimated in
days to years (section 11). What stops a class is the memory of one computation: the kernel
keeps what it has computed until the declaration ends. The work is in the children: a root is
a multiple of the listed polynomial, every other node is found by `child` (a minimal
polynomial by linear algebra).

| class | per child |
|---|---|
| (17, 17), class (17, 1) | 1.2 s, 0.3 GB |
| (23, 23), class (23, 1) | 3.1 s, 0.7 GB |
| (14, 7), class (7, 2) | 1.1 s, 0.25 GB |

A heavy field of (23, 23) computes 23 children (17 GB), one of (14, 7), class (7, 2) computes
98 (two trees of 49; 25 GB).

**A field in pieces.** Design note, option (b), made general. The old pieces
(`SplitChecker.lean`, `Split.lean`, 700 lines) are about `explore` and write the nodes at the
cuts into the files. The new ones are smaller and write no nodes:

| file | lines | what |
|---|---|---|
| `Enumeration/TraversalCut.lean` (no Mathlib) | 100 | `Cut` (`piece n`, `seq k a b`, `down a`), `pieceR`, `kidsR`, `rootsR`, `good`, `Cut.fits` |
| `Enumeration/TraversalSpec.lean`, last section | 95 | `good_of_pieceR`, `checkTargetsBy_of_cut` |
| `Enumeration/TraversalPlan.lean` (untrusted tool) | 87 | `costR`, `planCut`, `printCuts` |
| `Enumeration/tools/traversal.py`, `gen_case.py`, `gen_rel.py` | +110 | option `--budget N` with `--traversal` |

- A `Cut` says how the trees below a list of nodes are cut: one piece with `n` leaves; the
  first `k` nodes one way and the rest another; or one node that does not stop, with a cut of
  its children. The nodes at a cut are computed again in each piece (the steps down to it are
  cheap), so a cut is a short term and any depth is allowed.
- `pieceR … C fuel m N i` is the computation of the piece `i`. `checkTargetsBy_of_cut`: if the
  bookkeeping holds (`Cut.fits`: the leaves add up to the claimed automorphisms, there are `n`
  pieces) and the `n` pieces hold, then `checkTargetsBy (rootLeavesR …) twists listed t [w]`
  holds. It is a statement about code: no field theory, axioms `propext`, `Quot.sound`.
- So a field is checked whole (`field t : fieldOK t = true := by decide +kernel`) or in pieces
  (`cut t_i`, put together to the same `field t` in the statement file). Everything above
  `field t` is unchanged.
- `--budget N`: a field whose trees compute more than `N` children is cut into pieces of at
  most `N` children. The cuts come from a compiled run of `planCut`; a wrong cut fails in the
  kernel.

Measured **[Lean, kernel]**:

- (17, 17), field 0, budget 8: four pieces, 8.4 + 10.2 + 1.2 + 1.0 s, peak 3.2 GB. Whole:
  20.7 s, 6.5 GB. The pieces put together give `fieldOK 0 = true`.
- (23, 23), field 0, budget 6: five pieces, 15.9 + 18.4 + 19.2 + 14.8 + 2.7 s = 71 s, peak
  5.4 GB.
- Planned only: (23, 23) with budget 6 is 67 fields in 335 pieces (16 files, 228 KB);
  (14, 7), class (7, 2), with budget 12 is 82 fields in 750 pieces (164 KB against 68 KB whole).
- Without `--budget`, (17, 17) and the trial of (14, 7), class (7, 2) are written byte for
  byte as before, so the built (17, 17) stands.

**What could be built now, and what it would cost** (estimates; none started, each is the
user's decision):

| pair | native classes | kernel time, estimated |
|---|---|---|
| (19, 19) | (19, 1) | 46 min, whole fields, one job at a time |
| (23, 23) | (23, 1) | 1.6 h in pieces; two jobs fit |
| (14, 7) | (14, 1), (7, 2) | 80 min + 2.6 h |

The classes with f > 1 of the other pairs are not surveyed yet.

**Not done.** As in section 21 (phase 2, the duplicated class theorems, rule C, rule U), and:
the survey of the classes with f > 1; a build of any class other than (17, 17), class (17, 1).

## 23. Would C or U help before the next three pairs, and the steps from here, 28 November

**The three rules, as they stand.**

| rule | status | what it gave |
|---|---|---|
| S (stop at the largest slope) | proved, in use | (17, 17): 93 h estimated, 21 min built |
| C (single-digit filter) | measured on an unverified prototype (sections 18, 19), not proved | on top of S: 2 times on (17, 17), 2.7 and 4.8 times on samples of (16, 2) and (18, 3); alone 7 to 9 times where e = 2 |
| U (first level by its first digit) | measured (section 19), not proved, set aside | 22 to 34 % on classes with large f, nothing elsewhere |

**C before (19, 19), (23, 23), (14, 7)?** No. Read off the planned cuts of section 22 (a child
that leads to no leaf is one that C could skip; on (17, 17) C skipped exactly those, 512):

- (17, 17): 32 heavy fields with 1 of 17 children alive, 17 with all alive.
- (23, 23): 44 heavy fields with 1 of 23 alive, 23 with all alive: 63 % of the costly children
  are dead. So about 2 times, as on (17, 17). (19, 19) not counted; same shape expected.
- (14, 7), class (7, 2): at most about a tenth of the children lead anywhere (for instance 21
  fields with 1 alive of 98, 11 with 2 of 98, 7 with 14 of 98). This is an upper bound for C,
  which sees one digit; the prototype was not run on this class. Class (14, 1): not known.

The three pairs cost about 6.3 hours of kernel time as they are (0.8, 1.6, 1.3 + 2.6). C would
save about half, once, for about 760 lines of proof (design note). It does not pass the gate
for these targets. With pieces the memory of a job is 3 to 5 GB, so two or three jobs run at
once, with no new proof: that is the speed-up used now. C is to be decided for the next tier
((18, 2) class (18, 1) at about 15 hours with S alone, (22, 11)), with both surveys in hand.

**The steps from here, agreed with the user on 28 November** ("looking good … please write it
down somewhere then we continue as we planned"):

1. Finish the survey of the f = 1 classes; add its remaining rows to section 22: (12, 2),
   (20, 5), (21, 7), (21, 3), (18, 3), (16, 2), (20, 2), (22, 2).
2. Build (19, 19) and (23, 23) in the kernel, standalone, with pieces, two jobs. About 2.4
   hours of kernel time together. The tables stay as they are.
3. Build (14, 7): class (14, 1), about 80 minutes, and class (7, 2), about 2.6 hours in pieces.
   The first class with f > 1 under the new traversal.
4. Survey the classes with f > 1 of the other pairs (compiled runs and a few fields in the
   kernel), between the builds, not during them.
5. Decide on rule C from the two surveys. The user's decision, with the numbers.
6. Codex reviews the design note, the proofs of rule S and the pieces, after step 3.
7. After the review: the built pairs into the kernel table (deletes their native classes,
   lowers the count of `native_decide`), and the duplicated class theorems removed.

Steps 5 to 7 each wait for the user. Commits are the user's; everything since `c600452` is
uncommitted. The rule of the project stands: G4–G6 may not be added to, split, renamed,
weakened or replaced without the user's explicit approval; partial work stays IN PROGRESS;
GPT reviews before COMPLETE.

## 24. Steps 2 and 3: the builds, 28 and 29 November

Each class is generated by `--traversal s --budget N` into `Enumeration/Cases/`, built alone
(`lake build Enumeration.Cases.<name>`, two jobs unless said, a guard that stops the build
below 1,500 MB of free memory), and left outside `Enumeration.lean` and both tables. Before
each build: the polynomials and automorphism counts of the new `Check.lean` equal those of the
native class, in the same order; the pieces of a first field fit `checkTargetsBy_of_cut`.
"File time" is the sum of the times that Lake reports for the files.

**(19, 19), class (19, 1): built [Lean, kernel].** `gen_case.py 19 19 --traversal s --budget 8
--part 50`: 361 fields, 55 of them in 220 pieces, 11 part files, 156 KB.

- 1,150 s on the clock with two jobs; 2,209 s of file time (36.8 min; 46 estimated). The four
  parts of 12 heavy fields: 382 to 391 s each, so 32 s a heavy field. The six light parts: 47
  to 74 s. The statement file: 28 s.
- Memory: 5.9 GB for the largest process, 8.0 GB for both. My estimate for pieces of 8
  children was 4.4 GB, so a piece costs more than its share of the whole field (8.8 GB for 19
  children).
- `#print axioms` of `Enumeration.Q19E19.complete`, `sound`, `bound`: `propext`,
  `Classical.choice`, `Quot.sound`. The statement of `complete` is that of the native class.

**The generator, for classes of more than 1,000 fields** (the fault of section 22).
`traversal.long_data` now puts `set_option maxRecDepth` (four times the words of the list)
before `listed`, and above 2,000 fields `set_option maxHeartbeats 0` before `listed`, `trie`
and `leaves`. Classes of at most 1,000 fields get nothing: (17, 17) and (19, 19) are written
byte for byte as built. With it `Check.lean` compiles for (22, 11) class (22, 1) (1,562
fields, 40 s, 6.3 GB) and (12, 2) class (12, 1) (3,936 fields, 85 s, **12.2 GB**: the static
checks of that class alone come near the memory of this machine; to be looked at before that
class is built).

**(23, 23), class (23, 1): built [Lean, kernel].** `gen_case.py 23 23 --traversal s --budget 4
--part 50`: 529 fields, 67 of them in 469 pieces, 19 part files, 256 KB. (Budget 4, not the 6
of the probe in section 22, to leave room for two jobs after what (19, 19) showed.)

- 2,948 s on the clock with two jobs (49 min); 5,608 s of file time (93 min; 96 estimated).
  The parts of heavy fields: 456 to 467 s for 7 fields each, so 66 s a heavy field. The light
  parts: 109 to 137 s for 50 fields.
- Memory: 5.7 GB for the largest process, 7.0 GB for both. A piece of 4 children did not need
  less than the probe's piece of 6 (5.4 GB): within one file the memory does not fall back to
  the start between declarations.
- `#print axioms` of `Enumeration.Q23E23.complete`, `sound`, `bound`: `propext`,
  `Classical.choice`, `Quot.sound`. The statement of `complete` is that of the native class.
- As one computation a heavy field of this class did not fit in memory at all (section 22).

**(14, 7), class (14, 1): built [Lean, kernel].** `gen_case.py 7 14 --traversal s --budget 14
--part 50`: 434 fields, 194 of them in 388 pieces (the fields that compute 21 or 28 children;
198 compute 14 and are whole, 42 compute none), 13 part files, 192 KB.

- 2,345 s on the clock with two jobs (39 min); 4,600 s of file time (77 min; 80 estimated).
- Memory: 6.4 GB for the largest process.
- `#print axioms` of `Enumeration.Q7E14.complete`, `sound`, `bound`: `propext`,
  `Classical.choice`, `Quot.sound`. The statement of `complete` is that of the native class.

**(14, 7), class (7, 2): built [Lean, kernel].** The first class with f > 1 under the new
traversal. `gen_rel.py 7 7 2 --traversal s --budget 12 --part 50`: 217 fields, 82 of them in
750 pieces, 19 part files, 220 KB.

- 3,365 s on the clock with two jobs (56 min); 6,639 s of file time (111 min; 156 estimated:
  a child cost about 0.8 s, not the 1.1 s of the probe).
- Memory: 5.8 GB for the largest process, 7.1 GB for both.
- `#print axioms` of `Enumeration.Q7E7F2.complete`, `sound`, `bound`: `propext`,
  `Classical.choice`, `Quot.sound`. The statement of `complete` is that of the native class
  (`relComplete`, with `bound` from `classBound_of_checkTargetsBy`).

**Steps 2 and 3 together.**

| class | fields | in pieces | on the clock, two jobs | file time | estimated | peak, one process |
|---|---|---|---|---|---|---|
| (19, 19), (19, 1) | 361 | 55 fields, 220 pieces | 19 min | 37 min | 46 min | 5.9 GB |
| (23, 23), (23, 1) | 529 | 67 fields, 469 pieces | 49 min | 93 min | 96 min | 5.7 GB |
| (14, 7), (14, 1) | 434 | 194 fields, 388 pieces | 39 min | 77 min | 80 min | 6.4 GB |
| (14, 7), (7, 2) | 217 | 82 fields, 750 pieces | 56 min | 111 min | 156 min | 5.8 GB |

With (17, 17) (21 min of file time), five native classes of four pairs are now checked by the
kernel: 5.6 hours of file time, 0.9 MB of generated files. For (17, 17), (19, 19), (23, 23)
and (14, 7) every native class is done, so each of these pairs could move to the kernel table
(step 7, after the review). Nothing was moved: the native classes, both tables and
`Enumeration.lean` are as they were. Build the new classes with
`lake build Enumeration.Cases.Q17E17 Enumeration.Cases.Q19E19 Enumeration.Cases.Q23E23
Enumeration.Cases.Q7E14 Enumeration.Cases.Q7E7F2`.

## 25. Step 4: the other native classes under rule S, and what rule C would add, 29 November

The survey of step 4 (section 23), run after the builds: the 19 native classes with f > 1
that are not built and have at most 8,188 fields, and the five classes with f = 1 that
section 22 left. Nothing was built and nothing accepted is changed; the numbers are
estimates.

**How.** A script run from scratch (source: `Nov29-survey.py.txt`; it writes nothing in the
repository) does for each class:

- the class files, by the generators with `--traversal s` into scratch;
- the children that the traversal computes in each field of a sample (all fields up to 240,
  else 200 evenly spaced; 16 for the five classes marked \*), by the planner of section 22 as
  compiled code;
- in the kernel, one job at a time: the field with the median count among those that compute
  children, cut into pieces of 4 children (`printCuts`, budget 4), all its pieces, or the
  first 12 if it computes more than 300 children; a field that computes no child, as one
  check; and `Check.lean` as generated, for the static checks.

"Per child" is the time of the pieces over their children (the loading of the file
subtracted), so it contains the roots of that field. The file time is the children of the
class times that, plus for every field the time of a field without children where one was
measured. The estimates for the four builds of section 24, made in a similar way, were 3 to
40 per cent too high. On the clock with two jobs a class takes about half its file time.

| pair | class (e, f) | fields | children a field: mean (most) | children, class | per child | file time, estimated |
|---|---|---|---|---|---|---|
| (15, 5) | (5, 3) | 265 | 113 (375) | 30,000 | 0.82 s | 7.5 h |
| (12, 2) | (6, 2) | 156 | 73 (144) | 11,432 | 0.41 s | 1.3 h |
| (12, 2) | (4, 3) | 1,344 | 48 (120) | 64,800 | 0.43 s | 7.7 h |
| (12, 2) | (2, 6) | 54 | 318 (768) | 17,152 | 0.38 s | 1.8 h |
| (15, 3) | (3, 5) | 201 | 449 (1,215) | 90,153 | 0.76 s | 21 h |
| (18, 2) | (6, 3) | 702 | 87 (144) | 61,300 | 1.01 s | 17 h |
| (18, 2) | (2, 9) \* | 238 | 3,490 (9,216) | 830,000 | 0.95 s | 220 h |
| (22, 11) | (22, 1) | 1,562 | 25 (44) | 38,700 | 2.06 s | 23 h |
| (22, 11) | (11, 2) | 781 | 45 (242) | 35,400 | 2.97 s | 33 h |
| (21, 7) | (21, 1) | 2,835 | 45 (63) | 128,500 | 1.65 s | 59 h |
| (21, 7) | (7, 3) | 945 | 230 (1,029) | 217,000 | 1.79 s | over 108 h |
| (20, 5) | (20, 1) | 4,565 | 68 (100) | 308,000 | 1.43 s | 122 h |
| (20, 5) | (10, 2) | 2,030 | 128 (200) | 260,000 | 2.12 s | 155 h |
| (20, 5) | (5, 4) \* | 985 | 742 (2,500) | 731,000 | 1.30 s | 264 h |
| (20, 2) | (10, 2) | 2,110 | 58 (80) | 122,000 | 1.58 s | 54 h |
| (20, 2) | (2, 10) \* | 430 | 7,360 (20,480) | 3,160,000 | 1.22 s | 1,070 h |
| (18, 3) | (6, 3) | 1,283 | 255 (486) | 327,000 | 1.15 s | 105 h |
| (18, 3) | (3, 6) \* | 517 | 1,730 (4,374) | 895,000 | 0.90 s | 225 h |
| (16, 2) | (4, 4) | 8,188 | 106 (384) | 870,000 | 1.00 s | 241 h |
| (16, 2) | (2, 8) | 142 | 1,413 (4,096) | 200,704 | 0.71 s | 40 h |
| (22, 2) | (22, 1) | 8,190 | 41 (44) | 337,000 | 1.47 s | 137 h |
| (22, 2) | (2, 11) | 750 | not counted | | | |
| (21, 3) | (21, 1) | 8,745 | 28 (30) | 241,000 | 1.78 s | 119 h |
| (21, 3) | (3, 7) \* | 1,257 | 5,880 (15,309) | 7,390,000 | 1.24 s | 2,540 h |

\* Counts from 16 fields: the mean is good to about a quarter. For (22, 2) class (2, 11) the
planner did not finish one field in 45 minutes; by the classes (2, 6) to (2, 10), which
compute 5 to 7 times 2^f children a field, it would compute over ten million children.
Where the class column has no rounding ((6, 2), (2, 6), (3, 5), (2, 8)) every field was
counted. The pieces of the timed fields needed 1.0 to 4.7 GB for one process, except (15, 3)
class (3, 5) with 7.7 GB (the roots, below), and the three classes of over 8,000 fields with
5.5 to 6.4 GB, of which about 5 GB is the scratch file compiling the data, which a part file
of a build does not do. No field failed in the compiled runs.

Not surveyed, for their size: (18, 3) classes (18, 1) (91,995 fields) and (9, 2) (36,849);
(20, 2) classes (20, 1) (259,968) and (4, 5) (52,032); (16, 2) classes (16, 1) (765,088) and
(8, 2) (116,692).

**The pairs**, with the classes of f = 1 from section 22: file time for all native classes of
a pair, rule S alone.

| pair | native classes | file time | in the way, besides the time |
|---|---|---|---|
| (15, 5) | (15, 1) 1.5 h, (5, 3) 7.5 h | 9 h | nothing found |
| (12, 2) | (12, 1) 6.6 h, (6, 2) 1.3 h, (4, 3) 7.7 h, (2, 6) 1.8 h | 17 h | the static checks of (12, 1): 12.2 GB |
| (15, 3) | (15, 1) 2.3 h, (3, 5) 21 h | 23 h | the roots of (3, 5): 7.9 GB for a field as one check |
| (22, 11) | (22, 1) 23 h, (11, 2) 33 h | 56 h | nothing found |
| (18, 2) | (18, 1) 15 h, (6, 3) 17 h, (2, 9) 220 h | 250 h | |
| (21, 7) | (21, 1) 59 h, (7, 3) over 108 h | over 165 h | the roots of (7, 3); static checks 9.9 GB |
| (20, 5) | (20, 1) 122 h, (10, 2) 155 h, (5, 4) 264 h | 540 h | the static checks of (20, 1) |
| (22, 2) | (22, 1) 137 h, (2, 11) not counted | | the static checks of (22, 1) |
| (21, 3) | (21, 1) 119 h, (3, 7) 2,540 h | 2,700 h | the static checks of (21, 1) |
| (18, 3), (20, 2), (16, 2) | each has classes of 36,000 to 765,000 fields | | |

With rule S alone three more pairs are within reach: (15, 5), (12, 2) and (15, 3), 49 hours of
file time together, about a day on the clock with two jobs. (22, 11) is 56 hours. Everything
else is weeks or more, and for the last three rows the size of the files comes first.

**Where the time is, in the classes with large f.** The counts of a field are multiples of
q = p^f: under rule S alone a node at which the traversal does not stop has a child for
every residue, so q children ((18, 2) class (2, 9): 512 to 9,216 children a field, always a
multiple of 512), and most of them die at once (at most a tenth alive in (14, 7) class
(7, 2), section 23). For e = 2 rule S changes nothing at all (section 18, on (14, 2) class
(2, 7)); the rule measured to help there is C, 7 to 9 times as compiled code. What C would
give on top of S in the classes of the table is counted below.

**Found on the way.**

1. *Two more faults of the generator, for large classes; fixed in `traversal.py`.* The list
   `ws` reaches the compiler's recursion limit at 8,188 fields (not at 4,565): above 4,000
   fields it now gets `set_option maxRecDepth` (four times the fields; twice was enough). In
   classes with f > 1 the option for the kernel's recursion stood before `conjOK_conjs`
   instead of `classOK_listed`, and `classOK_listed` failed at 2,030 and 2,110 fields; it now
   stands before the theorem it is for. Both checked by the survey's second run ((20, 5)
   class (10, 2), (20, 2) class (10, 2): static checks in 38 s and 44 s; the three classes of
   over 8,000 fields compile). Classes of at most 1,000 fields are written as before, so the
   five built classes stand.
2. *The static checks do not fit for large classes.* `Check.lean` as generated: 6.1 GB at
   1,562 fields ((22, 11) class (22, 1)), 9.9 GB at 2,835 ((21, 7) class (21, 1)), 12.2 GB
   at 3,936 ((12, 2) class (12, 1)), and stopped by the memory guard at 11.4 GB for 4,565
   fields and more. It is `trieOK_listed`: alone 10.1 GB at 2,835 fields, where
   `classOK_listed` alone needs 3.3 GB. A class of more than about 3,000 fields needs the
   check of the trie in several computations. Not designed.
3. *The roots are not free when f > 1.* The planner counts children only (section 22: "a
   root is a multiple of the listed polynomial"). A field has (q - 1) f roots, and a root
   costs a thirtieth to a fortieth of a child ((15, 5) class (5, 3): 372 roots, 10 s and
   3.0 GB for a field without children; (22, 11) class (11, 2): 240 roots, 17 s, 4.9 GB;
   (15, 3) class (3, 5): 1,210 roots, 31 s, 7.9 GB). In four classes a field without
   children was stopped by the memory guard at 11.6 GB as one check: (21, 7) class (7, 3)
   (1,026 roots), (18, 3) class (3, 6), (20, 5) class (5, 4), (21, 3) class (3, 7). So their
   estimates above leave out the fields without children (62 per cent of the fields of
   (21, 7) class (7, 3)). A `Cut` can already cut the list of roots (`seq`); the
   planner must count them. Only `TraversalPlan.lean`, which is not trusted, would change.
   Needed before (15, 3) class (3, 5) with two jobs, and before any of the four classes
   named.

**What rule C would give on top of S: counted and timed with the unproved rule.** For the
decision of step 5. The definitions of rule C of the design note (`selTerms`, `predCodeT`,
`allowedDigits`, `kidsC`; the rules "S and C") were put, in scratch, next to the same class
files (the same script; the definitions are those of `Nov28-Statements.lean.txt`). Nothing
of it is proved, and no file of the library has it.

- *Counts*, compiled: the children computed with S and C in the same sampled fields. Every
  one of these fields passes its check (`checkTargetsBy`) with S and C: 4,249 fields of 28
  classes (the 24 above, and from section 22 (15, 5) class (15, 1), (15, 3) class (15, 1),
  (12, 2) class (12, 1) and (18, 2) class (18, 1), counted again with S for this).
- *Kernel, classes with at most 78 roots a field*: 20 whole fields spread over the class,
  in one file; the time of a field is their mean.
- *Kernel, classes with 240 roots and more* (†): the field that was timed with S, all its
  pieces, cut with roots and children counted alike, 120 a piece.

The file time with S and C is the time of a field times the fields: inferred from 20 fields,
or from one.

| pair | class | children in the sample: S | S and C | times fewer | a field, S and C | file time: S | S and C |
|---|---|---|---|---|---|---|---|
| (15, 5) | (15, 1) | 2,610 | 686 | 3.8 | 0.9 s | 1.5 h | 0.2 h |
| (15, 5) | (5, 3) | 22,625 | 369 | 61 | 15 s † | 7.5 h | 1.1 h |
| (12, 2) | (12, 1) | 5,588 | 3,187 | 1.8 | 1.8 s | 6.6 h | 2.0 h |
| (12, 2) | (6, 2) | 11,432 | 3,104 | 3.7 | 1.3 s | 1.3 h | 0.1 h |
| (12, 2) | (4, 3) | 9,640 | 1,667 | 5.8 | 2.1 s | 7.7 h | 0.8 h |
| (12, 2) | (2, 6) | 17,152 | 368 | 47 | 11 s † | 1.8 h | 0.2 h |
| (15, 3) | (15, 1) | 3,720 | 1,390 | 2.7 | 0.8 s | 2.3 h | 0.2 h |
| (15, 3) | (3, 5) | 90,153 | 545 | 165 | 40 s † | 21 h | 2.3 h |
| (22, 11) | (22, 1) | 4,961 | 669 | 7.4 | 3.8 s | 23 h | 1.7 h |
| (22, 11) | (11, 2) | 9,075 | 314 | 29 | 16 s † | 33 h | 3.5 h |
| (18, 2) | (18, 1) | 6,626 | 3,513 | 1.9 | 1.9 s | 15 h | 1.1 h |
| (18, 2) | (6, 3) | 17,464 | 2,403 | 7.3 | 2.2 s | 17 h | 0.4 h |
| (18, 2) | (2, 9) | 55,808 | 137 | 407 | 400 s † | 220 h | 26 h |
| (21, 7) | (21, 1) | 9,065 | 1,483 | 6.1 | 3.5 s | 59 h | 2.8 h |
| (21, 7) | (7, 3) | 45,962 | 304 | 151 | 69 s † | over 108 h | 18 h |
| (20, 5) | (20, 1) | 13,510 | 2,988 | 4.5 | 5.3 s | 122 h | 6.8 h |
| (20, 5) | (10, 2) | 25,650 | 1,217 | 21 | 4.9 s | 155 h | 2.8 h |
| (20, 5) | (5, 4) | 11,875 | 38 | 313 | 127 s † | 264 h | 35 h |
| (20, 2) | (10, 2) | 11,568 | 3,105 | 3.7 | 2.8 s | 54 h | 1.6 h |
| (20, 2) | (2, 10) | 117,760 | 140 | 841 | not timed | 1,070 h | |
| (18, 3) | (6, 3) | 50,976 | 2,185 | 23 | 5.8 s | 105 h | 2.1 h |
| (18, 3) | (3, 6) | 27,702 | 52 | 533 | 200 s † | 225 h | 29 h |
| (16, 2) | (4, 4) | 21,248 | 1,829 | 11.6 | 7.0 s | 241 h | 16 h |
| (16, 2) | (2, 8) | 200,704 | 992 | 202 | 127 s † | 40 h | 5.0 h |
| (22, 2) | (22, 1) | 8,222 | 4,311 | 1.9 | 4.7 s | 137 h | 11 h |
| (22, 2) | (2, 11) | not counted | 151 | | not timed | | |
| (21, 3) | (21, 1) | 5,511 | 1,985 | 2.8 | 2.6 s | 119 h | 6.2 h |
| (21, 3) | (3, 7) | 94,041 | 51 | 1,844 | not timed | 2,540 h | |

What the table says:

- *With f > 1 rule C removes almost all the children*: 29 to 1,844 times fewer where e is
  p or 2, 3.7 to 23 times fewer in the other classes with f > 1. What is left of such a
  field is its roots: the field of (18, 2) class (2, 9) computes 11 children and 4,599
  roots, in 400 s. A root costs at most 29 to 87 ms in the nine classes marked †.
- *With f = 1* the children are 1.8 to 7.4 times fewer, and the time falls more than the
  count, 3 to 21 times. **[inferred]** The child with γ = 0 has the polynomial of its parent
  and costs almost nothing, and it is the others that C removes: the timed field of (18, 2)
  class (18, 1), q = 2, has 36 children with S, half of them with γ = 0, in 24 s, and 19
  with S and C, in 2 s.
- *The three classes not timed* have 10,230, 22,517 and 15,302 roots a field; pieces of 120
  roots were stopped by the memory guard. By the cost of a root in their neighbours, (20, 2)
  class (2, 10) would be a hundred hours and more, the other two several hundred hours each
  **[inferred]**.
- Memory with pieces of 120 roots: 3.0 GB for (15, 3) class (3, 5), 5.3 to 8.0 GB for the
  classes (2, 8), (7, 3), (5, 4), (3, 6), 11.1 GB for (18, 2) class (2, 9). A build would
  take smaller pieces.

| pair | file time, S alone | S and C, inferred |
|---|---|---|
| (15, 5) | 9 h | 1.3 h |
| (15, 3) | 23 h | 2.5 h |
| (12, 2) | 17 h | 3.0 h |
| (22, 11) | 56 h | 5.2 h |
| (21, 7) | over 165 h | 21 h |
| (18, 2) | 250 h | 28 h |
| (20, 5) | 540 h | 45 h |
| (22, 2), (21, 3) | | 11 h and 6 h for the class with f = 1; hundreds of hours of roots for the other |
| (18, 3), (20, 2), (16, 2) | | the classes surveyed: 31 h, over 100 h, 21 h; the others are too large to write |

Section 23 holds for the pairs it was about (C is about 2 times where f = 1 and e = p).
For the classes with f > 1 rule C is 3.7 to 1,844 times in the children and 7 to 55 times
in the time. With S and C seven more pairs come to about 105 hours of file time
together, where S alone does three of them in 49 hours. After C the cost of a class with
large f is its roots, which is what rule U is about (section 19: U1 saves about 45 per cent
of the first level as compiled code; not timed in the kernel).

The rule is not proved (about 760 lines by the design note), and the times with it are
from one field or twenty fields a class. The need for the planner to count roots, and for
the check of the trie in several computations, stays with or without C.

Kernel time used by the survey: about three and a half hours in all, one job at a time; the
counts ran as compiled code. The results are in scratch (`survey2/results.md`, `res/`), copied
here.

**Step 4 is done.** What waits for the user, unchanged: the decision on rule C (step 5); the
review by Codex of the design note, the proofs of rule S and the pieces (step 6); after it,
the four pairs into the kernel table (step 7); any further build; the commits.

## 26. Step 5: rule C proved, and the first class under the rules S and C, 29 November

**Status: IN PROGRESS. Not reviewed by Codex.** The user read section 25 and said "Commit your
progress and continue". The work up to section 25 is committed (`380adcb`, `e37b7b1`,
`d3256d8`; not pushed). I took "continue" as the word for the recommendation of section 25:
prove rule C before any further pair. Nothing of the accepted enumeration was changed: the
work is new files, and the planner and the generators got options. The rule stands: G4–G6 may
not be added to, split, renamed, weakened or replaced without the user's approval; GPT reviews
before COMPLETE; the user handles commits.

**What was built [Lean].** No `sorry`, no `native_decide`, no option. `#print axioms` of
`Rules.sc_sound`, `kidsC_sound`, `digit_of_root_in_child`, `mem_allowedDigits`,
`predCodeT_selTerms`, `coeff_congr_rows`: `propext`, `Classical.choice`, `Quot.sound`.

| file | holds | lines | the design said |
|---|---|---|---|
| `Enumeration/RuleC.lean` | the code: `selTerms`, `predCodeT`, `allowedDigits`, `kidsC`, `Rules.sc` (no Mathlib) | 93 | 70 |
| `Enumeration/DigitRing.lean` | the digit lemma for rings: `coeff_congr`, `coeff_congr_rows` | 464 | 350 |
| `Enumeration/RuleCSpec.lean` | what the code computes, for any interpretation of the codes: `predCodeT_selTerms` | 202 | 200 |
| `Enumeration/RuleCTrie.lean` | `mem_allowedDigits` | 146 | 80 |
| `Enumeration/RuleCSound.lean` | `digit_of_root_in_child`, `kidsC_sound`, `Rules.sc_sound` | 182 | 60 |
| total | | 1,087 | 760 |

The code is the one that the survey of section 25 counted and timed (`rulesSC` there), word
for word; `predCode` of the design note was dropped (`kidsC` gets `V` from the traversal).
`DigitRing.lean` is the scratch proof of 28 November (`Nov26-DigitLemma.lean.txt`) with one
theorem added. Four Opus agents proved one file each against statements that I fixed first
(two to four minutes each); I read the proofs, removed one hypothesis that a lemma did not
need, and built.

**How the proof goes.**
1. *Rings* (`coeff_congr`, from 28 November). `β` is a root of `ψ` in the region of the child
   `γ` of the node `(π', χ, m)`, and `V = e a + i` is at most the weight of every Taylor
   term. Modulo `π'^(V + 1)`, `χ(β)` is on one side the sum of the Taylor terms of weight
   `V` at `π'`, with `π'^e` replaced by `-χ_0`, and on the other `(χ_i - ψ_i) β^i`. So
   `ψ_i ≡ χ_i - ∑ C(r, j) χ_r (-χ_0)^(a - v_rj) γ^j` modulo `p^(a + 1)`.
   `coeff_congr_rows` has the sum in the order of the checker (rows `r ≤ e`, then `j ≤ r`).
2. *The code* (`predCodeT_selTerms`). For every interpretation of the codes in a ring,
   `predCodeT` on the terms of `selTerms` is that right-hand side. Induction along the
   recursion of `selRow` and `selAux`, which is that of `rowBound` and `levelBoundAux`.
3. *Together* (`digit_of_root_in_child`). In a setting, step 2 modulo `p^c` and step 1 give
   `ψ_i ≡ ` the code modulo `p^(a + 1)` (as `a < c`), so the digits number `a` agree. The
   statement asks for `V < e c`, `2 ≤ c`, and `V` at most the weights of the terms; it does
   not mention `levelBound`.
4. *The trie* (`mem_allowedDigits`). The lookup follows `V` digits from the root. Where it
   ends at a node, the path has length `V`, so a polynomial below it lies in the child of
   its digit of level `V`, and that child is not empty. Where it ends at a leaf, the leaf
   is the polynomial.
5. *The rule* (`kidsC_sound`). A listed polynomial with a root in the region of the child
   `γ` has a root in the region of the node, so it is in the lookup (as in
   `exploreR_sound`); by 4 its digit is allowed, by 3 that digit is the predicted one; so
   `kidsC` keeps `γ`. `Rules.sc_sound` then gives `exploreR_sound`, `rootLeavesR_sound` and
   `leafSound_rootLeavesR` for `Rules.sc`, with no change to the files of rule S.

**The planner counts roots** (finding 3 of section 25). `planCut` and `printCuts`
(`Enumeration/TraversalPlan.lean`, untrusted) take a cost `kid` for a child and `root` for a
root; the defaults `1` and `0` are the old behaviour. A child that costs nothing (`γ = 0`)
is still counted like the others, so a cut can be finer than needed.

**The generators.** `traversal.py` has a table of rules: `s` (`Rules.sOnly`) and `sc`
(`Rules.sc`), each with the modules of its code and of its proof and with the proof term.
`gen_case.py` and `gen_rel.py` take `--traversal sc`, and `--roots R` (with `--budget N`: a
root counts as the `R`-th part of a child, so a piece holds at most `N` children or `N R`
roots). `Check.lean` of an `sc` class imports `Enumeration.RuleC` besides the traversal; the
statement file imports `Enumeration.RuleCSound`. With `--traversal s` the output is as before:
(19, 19) class (19, 1) is written byte for byte as built.

**(15, 5), class (15, 1): built [Lean, kernel].** `gen_case.py 5 15 --traversal sc --budget 8
--part 50`, in `Enumeration/Cases/Q5E15{.lean,/}` (204 KB). With the rules S and C no field
computes more than 8 children, so no field is in pieces: 745 fields, one computation each.

| | |
|---|---|
| on the clock, two jobs | 365 s (6.1 min) |
| sum of the files | 684 s (11.4 min): `Check` 12 s, the 15 parts 668 s (11 s to 173 s), the statement file 4 s |
| estimated in section 25, with the unproved rule | 0.2 h (12 min); with rule S alone 1.5 h |
| peak memory | 1.3 GB a process, 2.3 GB together |

- `#print axioms` of `Enumeration.Q5E15.complete`, `sound`, `bound`, `check`: `propext`,
  `Classical.choice`, `Quot.sound`. The statement of `complete` is that of the native class.
- The 745 polynomials and the automorphism counts are those of the native class
  (`EnumerationNative/Cases/Q5E15/Data1.lean`), in the same order.

**(15, 5), class (5, 3): built [Lean, kernel].** `gen_rel.py 5 5 3 --traversal sc --budget 4
--roots 30 --part 60`, in `Enumeration/Cases/Q5E5F3{.lean,/}` (284 KB). A field has 372
roots, so every one of the 265 fields is in pieces, of at most 4 children or 120 roots: 1,200
pieces in 21 files.

| | |
|---|---|
| on the clock, two jobs | 1,844 s (30.7 min) |
| sum of the files | 3,592 s (59.9 min): `Check` 3 s, the 21 parts 3,580 s (36 s to 212 s), the statement file 8 s |
| estimated in section 25, with the unproved rule | 1.1 h (66 min); with rule S alone 7.5 h |
| peak memory | 1.2 GB a process, 2.3 GB together |

- `#print axioms` of `Enumeration.Q5E5F3.complete`, `sound`, `bound`, `check`: `propext`,
  `Classical.choice`, `Quot.sound`. The statements of `complete` and `sound` are those of the
  native class.
- The 265 polynomials, the automorphism counts and the conjugates `conjs` are those of the
  native class (`EnumerationNative/Cases/Q5E5F3`), in the same order.
- The pieces peak at 1.2 GB, so this class would also pass with larger pieces and fewer lines.

**(15, 5) is the first pair under the rules S and C**: its two native classes took 36.8 minutes
on the clock and 71 minutes of file time, where section 25 estimated 1.3 hours with the
unproved rule and 9 hours with rule S alone. With (17, 17), (19, 19), (23, 23) and (14, 7),
every native class of five pairs is now checked by the kernel, each standalone: nothing is in
the tables, `Enumeration.lean` does not import the new files, and the native classes are
untouched.

**Not done.**
- No other pair. By section 25, with S and C: (15, 3) 2.5 h, (12, 2) 3.0 h, (22, 11) 5.2 h,
  (21, 7) 21 h, (18, 2) 28 h, (20, 5) 45 h of file time. Each is a long computation and needs
  the user's word. The first two estimates held for (15, 5) within 10 per cent.
- The check of the trie in several computations, for classes of more than about 3,000 fields
  (finding 2 of section 25). (12, 2) class (12, 1) has 3,936 fields and its static checks
  peak at 12.2 GB, so it is the first class that this stops.
- The planner still counts a free child (`γ = 0`) like the others.
- Rule U (roots), for the classes with large f.
- The review by Codex of the design note, the proofs of rule S, the pieces, and now rule C
  (step 6); the tables (step 7).

## 27. (15, 3) in the kernel, the trie in parts, a prototype of rule U, and a stop, 29 November

**Status: IN PROGRESS. Not reviewed by Codex. Work was stopped at the user's request; the build
of (15, 3) class (3, 5) was then finished on the user's word ("Resume cautiously"), under a
limit on memory (below). Nothing else was started.** The user
asked whether the six pairs of section 26 are C or D pairs (all six are C pairs: (15, 3),
(12, 2), (18, 2) small, (22, 11), (21, 7), (20, 5) large) and said "Sure. Continue as you see
fit". I took it as the word for the next pairs under S and C, the small ones first. The rule
stands: G4–G6 may not be added to, split, renamed, weakened or replaced without the user's
approval; GPT reviews before COMPLETE; the user handles commits.

**(15, 3), class (15, 1): built [Lean, kernel].** `gen_case.py 3 15 --traversal sc --budget 12
--part 50`, in `Enumeration/Cases/Q3E15{.lean,/}` (256 KB). No field computes more than 12
children, so none is in pieces: 969 fields, one computation each. (With `--budget 8`, 243
fields would be in two pieces each.)

| | |
|---|---|
| on the clock, two jobs | 521 s (8.7 min) |
| sum of the files | 955 s (15.9 min): `Check` 18 s, the 20 parts 900 s (12 s to 103 s), the statement file 37 s |
| estimated in section 25, with the unproved rule | 0.2 h (12 min); with rule S alone 2.3 h |
| peak memory | 2.6 GB, in `Check.lean` (the static checks); the parts at most 0.8 GB |

- `#print axioms` of `Enumeration.Q3E15.complete`, `sound`, `bound`, `check`: `propext`,
  `Classical.choice`, `Quot.sound`. The statements of `complete` and `sound` are those of the
  native class.
- The 969 polynomials and the automorphism counts are those of the native class, in the same
  order.

**(15, 3), class (3, 5): built [Lean, kernel].** `gen_rel.py 3 3 5 --traversal sc --budget 4
--roots 30 --part 60`, in `Enumeration/Cases/Q3E3F5{.lean,/}` (452 KB, 5,556 lines): 201
fields, each in pieces (a field has 1,210 roots), 2,275 pieces in 41 files.

| | |
|---|---|
| on the clock | three runs, because of the two stops: 887 s with two jobs (`Check` and 7 parts), one part with one job, then 4,105 s with two jobs (33 parts and the statement file) |
| sum of the files | 9,638 s (2.7 h): `Check` 3 s, the 41 parts 9,599 s (87 s to 272 s), the statement file 36 s |
| estimated in section 25, with the unproved rule | 2.3 h; with rule S alone 21 h |
| peak memory | 2.1 GB for one file; 4.2 GB for the two jobs together |

- `#print axioms` of `Enumeration.Q3E3F5.complete`, `sound`, `bound`, `check`: `propext`,
  `Classical.choice`, `Quot.sound`. The statements of `complete` and `sound` are those of the
  native class.
- The 201 polynomials, the automorphism counts and the conjugates `conjs` are those of the
  native class (`EnumerationNative/Cases/Q3E3F5`), in the same order.

**(15, 3) is the second pair under the rules S and C**: its two native classes took 2.9 hours
of file time (10,593 s), where section 25 estimated 2.5 hours with the unproved rule and 23
hours with rule S alone. With (17, 17), (19, 19), (23, 23), (14, 7) and (15, 5), every native
class of six pairs is now checked by the kernel, each standalone: nothing is in the tables,
`Enumeration.lean` does not import the new files, and the native classes are untouched.

**The check of the trie in parts [Lean].** Finding 2 of section 25: `trieOK` is one
computation, and its memory grows with the list.

| file | holds | lines |
|---|---|---|
| `Enumeration/TrieParts.lean` | `Trie.partOK`: what `trieOK` computes, for a trie that hangs below a path and holds the listed polynomials `i, …, i + n - 1` (no Mathlib, no proof) | 28 |
| `Enumeration/TriePartsSpec.lean` | `Trie.Parts` (the children of a node, put together from parts: empty, a part, or a node in the same way), `Trie.Parts.spec`, `trieOK_of_parts` | 124 |

- `trieOK_of_parts`: if the children of the root are put together from checked parts and hold
  the whole list, then `trieOK Bs c e listed (.node D cs) = true`. So the theorems that ask for
  `trieOK` are used as they are. `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.
- The generators take `--trie-parts N` (`traversal.trie_parts`): a node with more than `N`
  polynomials stays in `trie`, each child with at most `N` becomes a definition `trieP k` with
  one computation `triePart k` in `Check.lean`; the statement file proves `trieOK_listed` from
  them. Where the trie is cut is not trusted: the term of `Trie.Parts` is checked like any
  proof. Without the option the files are written as before ((15, 5) class (15, 1) compared
  with the built files).
- Measured in scratch, `Check.lean` alone: (15, 3) class (15, 1), 969 fields: 21.7 s and
  3.1 GB as one computation, 17.0 s and 1.2 GB with 25 parts of at most 200; the 25 parts
  give `trieOK_listed`. (12, 2) class (12, 1), 3,936 fields: 83 s and 3.2 GB with 29 parts of
  at most 500, against 12.2 GB as one computation (section 25).
- State: both files pass `lake env lean` without error or warning. They are not yet built by
  Lake, and no class in the repository is written with the option.

**A prototype of rule U with a table: where q is large the roots are not the cost
[measured, unverified code].** In scratch only. For a constant coefficient `a`, the unit
multiples `δ` for which the digit at `p` of `a δ ^ e` is the digit of some listed constant
coefficient; a table gives that list for the constant coefficients that occur, so nothing is
computed for a root that is left out:

```lean
def unitsFor (Bs : Base σ) (e : Nat) (D : List Nat) (a : σ) : List σ :=
  Bs.reps.tail.filter fun δ => D.contains (Bs.digit (Bs.ops.mul a (pw Bs.ops δ e)) 1)

def firstsU [BEq σ] (Bs : Base σ) (e : Nat) (D : List Nat) (tab : List (σ × List σ))
    (phi : List σ) : List σ :=
  match tab.lookup (phi.headD Bs.ops.zero) with
  | some row => row
  | none => unitsFor Bs e D (phi.headD Bs.ops.zero)
```

- (18, 2) class (2, 9): one digit, 48 constant coefficients with their conjugates, and one
  unit multiple (δ = 1) for each. A field then has 9 roots instead of 4,599. (15, 5) class
  (5, 3): one digit, 29 constant coefficients, one unit multiple each.
- Kernel, (18, 2) class (2, 9), a field as one computation with S, C and this rule: field 60
  in 54 s, field 119 in 246 s, field 4 in 27 minutes; 12.3 GB each. Under S and C the field
  timed in section 25 took 400 s in pieces (another field; the same field was not timed both
  ways).
- **So section 25 and section 26 are wrong where they say that after C the cost of a class
  with large f is its roots.** "A root costs at most 29 to 87 ms" divided the whole time of a
  field by its roots. **[inferred]** In this class most of the time is rule C itself: at every
  node that it expands, `kidsC` computes the predicted digit for each of the q = 512
  residues. The estimates of section 25 for S and C stand as measured; what would lower them
  is not rule U alone.
- Where q is smaller and e = p the roots may still be most of a field ((15, 5) class (5, 3):
  a field without children took 10 s for its 372 roots, section 25). The comparison on that
  class was interrupted and has no result.
- The check of the table as one computation took about 10 GB for the 48 rows; it would have
  to be one computation a row.
- What the classes with large q need is the selection of rule C without the loop over the
  residues (section 19: C on a basis), together with a table for the unit multiples. Not
  designed, and for the user to decide.

**What went wrong on the machine.** I ran these tests (kernel computations of 10 to 12 GB,
one for 27 minutes) without a limit on their memory, some beside the two-job build. The swap
filled, and the user lost the connection to the machine. The guard of the build stopped the
build of (15, 3) class (3, 5) after 887 s; I restarted it; the user asked for a pause and I
stopped it. From now on every test runs under a hard limit (`systemd-run --user --scope -p
MemoryMax=…` works here) and none runs beside a build without one.

**How builds are run since then (agreed with the user: "i do want more headroom. sure, install
earlyoom").**
- Everything I run is in one systemd group of the user, `claude.slice`, with at most 6 GB of
  memory and no swap (`MemoryMax=6G`, `MemorySwapMax=0`). A process that would take the group
  above the limit is killed; the rest of the machine keeps 9 GB. The setting does not survive
  a restart of the machine and is set again before a build.
- One command stops everything in the group: `systemctl --user kill --signal=SIGKILL
  claude.slice`. Tested with a dummy.
- No test runs beside a build. The guard of the build stops it when less than 4 GB is
  available on the machine.
- earlyoom is installed and runs with its default settings. The stricter settings I proposed
  are not installed.
- Measured on the build above: one job 2.2 GB; two jobs 4.2 GB of process memory at the peak;
  the machine never had less than 7.4 GB available; no process was killed. The group itself
  did reach 6 GB, but with file cache (the `.olean` files that the processes read), which
  the system gives back; so the peak of the group is not the measure, the memory of the
  processes is.

**Not done.**
- (12, 2) (its class (12, 1) with `--trie-parts`) and (22, 11). Each needs the user's word.
- The six commits of this section are not pushed (the login to GitHub on this machine has
  expired).
- `lake build` of the two files of the trie in parts.
- The sentences of sections 25 and 26 about the roots are corrected here, not there.
- As before: the planner counts a free child like the others; the review by Codex (now also
  rule C and the trie in parts); the tables.

## 28. (12, 2) and (22, 11) in the kernel, 29 November

**Status: IN PROGRESS. Not reviewed by Codex.** The user's word: "Only do the ones where you
think it takes small amount of time + reasonably tame memory to do." I took (12, 2) (3.0 h by
section 25) and (22, 11) (5.2 h), and left (21, 7), (18, 2) and (20, 5) (21 h, 28 h, 45 h).
The rule stands: G4–G6 may not be added to, split, renamed, weakened or replaced without the
user's approval; GPT reviews before COMPLETE; the user handles commits.

**(12, 2): built [Lean, kernel].** In `Enumeration/Cases/Q2E12`, `Q2E6F2`, `Q2E4F3`, `Q2E2F6`.

| class | options after `--traversal sc` | fields | in pieces | part files | file time | section 25 | largest file |
|---|---|---|---|---|---|---|---|
| (12, 1) | `--budget 24 --part 50 --trie-parts 500` | 3,936 | none | 79 | 8,485 s (2.36 h) | 2.0 h | `Check` 2.7 GB; a part 1.8 GB |
| (6, 2) | `--budget 24 --roots 30 --part 60` | 156 | 34, in 68 pieces | 4 | 235 s | 0.1 h | 1.2 GB |
| (4, 3) | `--budget 24 --roots 30 --part 60` | 1,344 | 12, in 24 pieces | 23 | 3,234 s (0.90 h) | 0.8 h | `Check` 1.9 GB; a part 1.7 GB |
| (2, 6) | `--budget 4 --roots 30 --part 60` | 54 | all, in 312 pieces | 6 | 811 s (0.23 h) | 0.2 h | 1.1 GB |

- The pair: 12,765 s (3.55 h) of file time, where section 25 estimated 3.0 h. On the clock:
  100 s and 471 s with one job (the four `Check` files, then the first part file of each
  class, to read their memory), then 6,175 s with two jobs.
- (12, 1) is the first class built with the trie in parts: 29 parts of at most 500
  polynomials, `Check.lean` in 77 s and 2.7 GB, where the trie as one computation took
  12.2 GB (section 25). `Enumeration/TrieParts.lean` and `TriePartsSpec.lean` are now built by
  Lake.

**(22, 11): built [Lean, kernel].** In `Enumeration/Cases/Q11E22`, `Q11E11F2`.

| class | options after `--traversal sc` | fields | in pieces | part files | file time | section 25 | largest file |
|---|---|---|---|---|---|---|---|
| (22, 1) | `--budget 4 --part 50 --trie-parts 300` | 1,562 | 144, in 648 pieces | 42 | 5,966 s (1.66 h) | 1.7 h | a part of pieces 2.9 GB; `Check` 2.0 GB |
| (11, 2) | `--budget 2 --roots 40 --part 60` | 781 | all, in 2,983 pieces | 52 | 19,271 s (5.35 h) | 3.5 h | 2.1 GB |

- The pair: 25,237 s (7.0 h) of file time, where section 25 estimated 5.2 h. Class (11, 2)
  took 1.5 times its estimate. The estimate came from one field, checked as one computation
  with its 240 roots in 16 s; here a field is in pieces of at most 80 roots and takes 24.6 s
  on average. Whether the pieces or the choice of that field make the difference was not
  measured.
- On the clock: 65 s and 646 s with one job (the two `Check` files, then three part files,
  to read their memory); 13,709 s with two jobs for class (11, 2), together with the part
  files of (12, 2) class (12, 1) a second time (below); 5,602 s with one job for class
  (22, 1), because its files of pieces take 2.9 GB each and two of them would be at the limit
  of 6 GB.
- The trie of (22, 1) is in 262 parts, although the bound is 300 polynomials: a part is one
  child of a node, and at `p = 11` a node has many small children. `Check.lean` takes 45 s
  and 2.0 GB, where the trie as one computation took 6.1 GB (section 25). A part that holds
  several children of a node would make fewer parts; `Trie.Parts` does not have it.

**Checked for all six classes.**
- `#print axioms` of `complete`, `sound`, `bound`, `check`: `propext`, `Classical.choice`,
  `Quot.sound`.
- The statements of `complete` and `sound` are those of the native class.
- The polynomials, the automorphism counts and (for f > 1) the conjugates `conjs` are those of
  the native class, in the same order.

**Memory.** Every run was in the group limited to 6 GB (section 27). The processes took at
most 3.0 GB with two jobs for (12, 2), 4.2 GB with two jobs for (22, 11) class (11, 2), and
2.9 GB with one job for class (22, 1). The machine never had less than 7.4 GB available, and
no process was killed.

**A change of the generators, and a second build for a comment.** The record `Generated by …`
of (12, 2) class (12, 1) was a line of 104 characters, and the linter of Mathlib warned about
it in the statement file. `traversal.generated_by` now puts a long command on a line of its
own, in the statement files and in the part files. The files of the class were written again
(only these lines differ; `Check.lean` is the same) and its 79 part files built again:
8,231 s of file time for a comment. No other class in `Enumeration/Cases` has such a line.

**Sizes.**

| pair | fields | the kernel files | the native files |
|---|---|---|---|
| (12, 2) | 5,490 | 22,318 lines, 1.4 MB | 6,276 lines, 169 KB |
| (22, 11) | 2,343 | 20,796 lines, 1.3 MB | 2,817 lines, 128 KB |

The kernel files have one line or more for each field or piece, and the trie as data; these
two pairs are the largest so far. The native files are still there.

**Every native class of eight pairs is now checked by the kernel**: (17, 17), (19, 19),
(23, 23), (14, 7), (15, 5), (15, 3), (12, 2), (22, 11). Each class stands alone: nothing is
in the tables, `Enumeration.lean` does not import the new files, and the native classes are
untouched.

| pair | file time, estimated in section 25 | measured |
|---|---|---|
| (15, 5) | 1.3 h | 1.2 h |
| (15, 3) | 2.5 h | 2.9 h |
| (12, 2) | 3.0 h | 3.55 h |
| (22, 11) | 5.2 h | 7.0 h |

**[inferred]** The estimates of the three other pairs ((21, 7) 21 h, (18, 2) 28 h, (20, 5)
45 h) rest mostly on one field of a class with many roots, as the estimate of (22, 11) class
(11, 2) did; they may be too low by as much.

**Not done.**
- (21, 7), (18, 2), (20, 5): each needs the user's word. (22, 2) and (21, 3) need the design
  for large q (section 27); the pairs (18, 3), (20, 2), (16, 2) are not in reach.
- As before: the planner counts a free child like the others; the review by Codex (now also
  rule C, the trie in parts and these classes); the tables.

## 29. The review by GPT, five classes built again, the table move, and a class with large q measured again, 30 November

**Status: IN PROGRESS.** The user's words: "You can spin a gpt. Sure. Continue as you see fit.
Watch memory", and later "Good! continue as you see fit". Every run was in the group limited to
6 GB (section 27); no build ran beside a test. The rule stands: G4–G6 may not be added to,
split, renamed, weakened or replaced without the user's approval; GPT reviews before COMPLETE;
the user handles commits.

**The review.** `nov-30-review.md`: the note for the reviewer, the report as given, and what was
done about it. Verdict: ACCEPT WITH CORRECTIONS, no blocking finding. The reviewer read the 15
hand-written files, two generated classes and the generators, did not run Lean, and answered
the seven questions without a finding (the conditions on the rules are not vacuous; no class
states less than its native class; a wrong cut or a wrong part of a trie cannot pass; rule C
reads the right node of the trie; no change of the roadmap). Its remarks:

- My note said that a wrong polynomial makes the build fail. Corrected: the theorems are about
  the list as written; another polynomial for the same field would pass, and nothing proves
  that the list is the LMFDB's.
- The header of a statement file said "each field by one computation" also where fields are
  in pieces. Corrected in the generators (`traversal.how_checked`); the statement files of
  the seven classes with pieces were written again (only these lines differ) and built again.
- A remark about `EnumerationNative.lean` was not right: that change is in the commit
  `ed35933` itself, outside the range.

**The five classes built under rule S alone, built again with S and C [Lean, kernel].** Each
needed 5.7 to 6.5 GB for one file (sections 21, 24), which cannot be built under the limit of
6 GB. Same data; smaller pieces.

| class | options after `--traversal sc` | in pieces | file time (under S) | largest file (under S) | lines (before) |
|---|---|---|---|---|---|
| (17, 17), (17, 1) | `--budget 3 --part 50` | 17 fields, 119 pieces | 11 min (21) | 1.1 GB (6.5) | 1,445 (1,163) |
| (19, 19), (19, 1) | `--budget 2 --part 50` | 19 fields, 209 pieces | 21 min (37) | 1.1 GB (5.9) | 1,894 (1,951) |
| (23, 23), (23, 1) | `--budget 1 --part 50` | 23 fields, 552 pieces | 53 min (93) | 1.8 GB, `Check` (5.7) | 3,172 (3,089) |
| (14, 7), (14, 1) | `--budget 6 --part 50` | 64 fields, 224 pieces | 8 min (77) | 1.2 GB (6.4) | 2,296 (2,964) |
| (14, 7), (7, 2) | `--budget 4 --roots 30 --part 60` | 82 fields, 220 pieces | 16 min (111) | 1.0 GB (5.8) | 1,553 (2,574) |

- Together 6,553 s (1.8 h) of file time, where rule S alone took 5.6 h. On the clock: 581 s
  with one job (the five `Check` files and one part file of pieces of each class, to read the
  memory), then 3,102 s with two jobs; the two jobs together took at most 2.3 GB.
- `#print axioms` of `check`, `bound`, `sound`, `complete` of each: `propext`,
  `Classical.choice`, `Quot.sound`; statements, polynomials, automorphism counts and
  conjugates equal to the native classes, in the same order.
- So all 15 classes of the eight pairs are now under S and C: 16.5 hours of file time
  together, no file above 2.9 GB. `Rules.sOnly` is still proved and no class uses it.

**The table move (step 7) is not done: it needs a decision.** `gen_pairs.py --all` would now
take the eight pairs into `table`, because their classes are in `Enumeration/Cases`. But:

- The unramified polynomial of degree n of each pair (`nu12` for 2, `nu15` for 3 and for 5,
  `nu14` for 7, `nu22` for 11, `nu17`, `nu19`, `nu23`) is today in a file of the native
  library. Written into `Enumeration/Unram/Q{p}/Check.lean`, it changes a file that 18 classes
  import (9 of `ℚ_2`, 5 of `ℚ_3`, 2 of `ℚ_5`, 1 of `ℚ_7`, 1 of `ℚ_11`), and all of them would
  be built again: over 10 hours for the classes of sections 26 to 28, and the older ones.
- (A) accept that rebuild; (B) keep the added polynomials in a second file for each prime, as
  the native library does today, so that nothing existing is built again; (C) one file for
  each (p, f), which is the clean form and builds every class with f > 1 again, once. I would
  take (B).
- Also to change: `gen_pairs.py` writes `isCompleteClass_tot … check` for a class with f = 1,
  and the new classes need `isCompleteClass_tot_nb … bound` (and `isCompleteList_prime_nb`);
  `Enumeration/Coverage.lean` lists the 16 native pairs by hand.

**A class with large q, measured again [kernel; scratch; rules without proof].** (18, 2)
class (2, 9): 238 fields, q = 512, a field has 4,599 roots and (for the four fields looked at:
4, 29, 60, 119) 11 children. Field 29; the times are without the 2.5 s that the file takes
with no computation.

| computation | rules | time | memory |
|---|---|---|---|
| a piece of 120 roots that lead nowhere | S and C | 7.2 s (60 ms a root) | 2.5 GB |
| the same | S and "C on a basis" | 7.8 s | 2.5 GB |
| the same | S, no child at all | 7.2 s | 2.5 GB |
| one root that has a child | S and C | 22 s | 5.8 GB |
| the same | S and "C on a basis" | 5 s | 1.6 GB |
| the field with one root for each conjugate, 10 pieces | S and C | stopped by the limit of 6 GB | |
| the same | S and "C on a basis" | 41 s | 2.7 GB |
| the field as section 25 timed it, all roots | S and C | 400 s | 11 GB |

- A root that leads nowhere costs 60 ms and never comes to rule C; a field has 4,590 of
  them, 4.6 minutes. A node that has children costs 22 s and 5.8 GB with rule C, which
  tests all 512 residues there; a field has 11, 4 minutes.
- **So both sections were half right.** Section 25: the roots are a cost (about half).
  Section 27: rule C itself is a cost (the other half); a table of unit multiples alone would
  halve the time and leave pieces of 5.8 GB. The two rules together bring the field to 41 s:
  the class would take about 2.7 hours instead of 26 **[inferred from one field]**.
- "C on a basis" (`kidsCL`, scratch): where every selected term has an exponent that is a
  power of p and valuation at least V / e, the sum `∑ t γ ^ j` is computed for the basis
  `1, t, …, t ^ (f - 1)` only, and each residue then costs f additions; otherwise as `kidsC`.

  ```lean
  def linVal (Bs : Base σ) (p : Nat) : List σ → Nat → σ → σ
    | [], _, acc => acc
    | w :: ws, d, acc =>
      linVal Bs p ws (d / p) (if d % p == 0 then acc else Bs.ops.sub acc (Bs.ops.nsmul (d % p) w))
  -- in `kidsC`, for the residues `g`, where the terms allow it:
  --   ws := (List.range f).map fun k => sumT Bs terms (Bs.reps.getD (p ^ k) Bs.ops.zero)
  --   D.contains (Bs.digit (linVal Bs p ws (Bs.digit g 0) chiI) (V / e))
  ```
- Run as interpreted code: `kidsCL` and `kidsC` give the same children at every node of the
  fields 0, 30, …, 210; with `δ = 1` as the only unit multiple every one of the 238 fields
  passes the check. Neither is a proof.
- A proof would need: (i) `kidsCL = kidsC` under the two conditions
  (`(a + b) ^ (p ^ k) ≡ a ^ (p ^ k) + b ^ (p ^ k)` modulo p, and a representative is the sum of
  its digits times the basis, modulo p); (ii) rule U with a table: `FirstsSound` for the unit
  multiples left out, and the table checked by one computation a row (section 27).
- Not measured: (21, 7) class (7, 3), (20, 5) class (5, 4), (22, 2) class (2, 11), (21, 3)
  class (3, 7).

**Not done.**
- The table move (above): the user's decision between (A), (B), (C). Decided the same day:
  (A), section 30, which also gives the size of the rebuild; not started.
- The proofs of "C on a basis" and of rule U with a table; then (18, 2), (21, 7), (20, 5),
  and perhaps (22, 2) and (21, 3).
- As before: the planner counts a free child like the others; a part of a trie is one child
  of a node.

## 30. The table move: the user chose (A), and what (A) is, 30 November

**Superseded the same day: after seeing the size of the rebuild below, the user chose (B)
("B sounds good"). Section 31. No part of (A) was written or built.**

**Status: IN PROGRESS. The choice is made; nothing of the move is written or built.** The
user's words: "I chose A. Also tell me what that means, write down notes that i chose A and
what that exactly is". The rule stands: G4–G6 may not be added to, split, renamed, weakened or
replaced without the user's approval; GPT reviews before COMPLETE; the user handles commits.

**The choice.** Of the three ways of section 29 to bring the eight pairs (12, 2), (15, 3),
(15, 5), (14, 7), (22, 11), (17, 17), (19, 19), (23, 23) into the kernel table, the user chose
(A): the unramified polynomials of `ℚ_p` stay in one file for each prime,
`Enumeration/Unram/Q{p}/Check.lean`, as for the 1,042 pairs of the table today; the
polynomials that the eight pairs need are written into that file; and every file that imports
it is built again. Not chosen: (B), a second file for each prime, which builds nothing again;
(C), one file for each (p, f).

**What is written** (by `gen_pairs.py --all` and `gen_pairs.py --native`, after the change of
the generator below; no file of a class is written again):

| files | change |
|---|---|
| `Enumeration/Unram/Q{p}/Check.lean`, `Enumeration/Unram/Q{p}.lean`, p = 2, 3, 5, 7, 11, 17, 19, 23 | gain `nu12` and `conj4` (`ℚ_2`), `nu15` (`ℚ_3`), `nu15` (`ℚ_5`), `nu14` and `conj7` (`ℚ_7`), `nu22` and `conj11` (`ℚ_11`), `nu17`, `nu19`, `nu23`: the text and the kernel tests that `EnumerationNative/Unram` has today |
| `Enumeration/TameCases/Q{p}.lean`, p = 2, 3, 5, 7, 11 | gain the tame classes of the pairs: (12, 2) class (3, 4), (15, 3) class (5, 3), (15, 5) class (3, 5), (14, 7) class (2, 7), (22, 11) class (2, 11), with the kernel's power test as today |
| `Enumeration/Pairs/Q{p}.lean` of the eight primes, `Enumeration/Pairs.lean` | `deg n` and `complete n` of the eight pairs, from the 15 classes of sections 21 to 29; `table` has 1,050 rows and 24,677 fields (today 1,042 and 12,818) |
| `Enumeration/Coverage.lean` (by hand) | `nativePairs` is the eight pairs left: (16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3), (20, 5), (21, 7) |
| `Enumeration/tools/gen_pairs.py` | a class with f = 1 under the traversal has `bound`, not `check`: `isCompleteClass_tot_nb`, `isCompleteList_prime_nb`; `NATIVE_PAIRS` is the eight pairs left |
| `EnumerationNative` | written again for the eight pairs left; `nativeTable` has 8 rows and 1,368,609 fields (today 16 and 1,380,468). Its files of the primes 11, 17, 19, 23 and the 15 native classes of the eight pairs are then in no table: to delete (52 of the 229 computations by `native_decide`) |

No statement changes: `table_complete`, `nativeTable_complete`, `fullTable_complete`,
`tableKeys_fullTable` say what they say today of other lists of rows; together still 1,058
pairs and 1,393,286 fields. `Enumeration/Checker.lean`, the roadmap and the files of the
classes are not touched.

**What is built again [inferred from the times recorded when each was built; nothing run].**
The `Check` file and every part file of a class with f > 1 import the file of the prime. A
class with f = 1 does not, and is not built again.

| prime | classes with f > 1 in `Enumeration/Cases`: pair, class, file time | sum |
|---|---|---|
| 2 | (4, 2) (2, 2) seconds; (6, 2) (2, 3) 43 s; (8, 2) (2, 4) 291 s; (8, 2) (4, 2) 4,686 s; (10, 2) (2, 5) 1,443 s; (14, 2) (2, 7) 36,601 s; (12, 2) (2, 6) 811 s; (12, 2) (4, 3) 3,234 s; (12, 2) (6, 2) 235 s | 13.2 h |
| 3 | (6, 3) (3, 2) 144 s; (9, 3) (3, 3) 2,146 s; (12, 3) (3, 4) 25,986 s; (12, 3) (6, 2) 31,047 s; (15, 3) (3, 5) 9,638 s | 19.2 h |
| 5 | (10, 5) (5, 2) 14,299 s; (15, 5) (5, 3) 3,592 s | 5.0 h |
| 7 | (14, 7) (7, 2) 978 s | 0.3 h |
| 11 | (22, 11) (11, 2) 19,271 s | 5.4 h |
| | 18 classes | 42.9 h |

- Of the 42.9 hours of kernel file time, 32.4 are the eleven classes that are in the table
  today, built with the old checker (`nov-19.md`, up to section 24), and 10.5 the seven
  classes of sections 26 to 29. On the clock: between 21 hours (two jobs throughout) and 43
  (one job); the old classes took up to 3.2 GB for a file, so two jobs do not always fit
  under the limit of 6 GB.
- The 16 native classes with f > 1 of the eight pairs left import the same file, and their
  computations by `native_decide` run again: 19.2 hours of CPU as measured on 24 and 25
  November (`nov-19.md`, sections 29 and 30), about 5 hours on the clock with four jobs of
  0.5 to 0.7 GB.
- The files of the tame classes of the eight primes and the small files of the tables are
  built again too; not timed.

**What I had said, and what it left out.** Section 29 and my message gave "over 10 hours for
the recent ones alone, plus the older ones". I had not looked up the older ones: they are 32.4
hours. I had not counted the native classes at all: 19.2 hours of CPU. The user chose (A) on
that figure. So no build is started before the user has seen this section.

**Later moves under (A).** Each further pair of `ℚ_2`, `ℚ_3`, `ℚ_5`, `ℚ_7` that moves
((16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3), (20, 5), (21, 7)) adds its polynomial
to the file of its prime, and the classes with f > 1 of that prime are built again each time: 13.2,
19.2, 5.0, 0.3 hours as of today, more with each class added. This can be avoided inside (A):
write the polynomials of all 16 pairs into the files now (`nu16`, `nu18`, `nu20`, `nu22`,
`conj6` for 2; `nu18`, `nu21`, `conj9` for 3; `nu20`, `conj10` for 5; `nu21` for 7; the kernel
checks them today, in `EnumerationNative/Unram`). Then the rebuild above happens once, the
native library has no file of polynomials left, and no later move builds a class again. I
would do it so; it is the user's to say.

**Open, before anything is built.**
- That the rebuild is accepted at this size: 42.9 hours of kernel file time and 19.2 hours of
  native CPU, one to two days on the clock.
- The polynomials of the eight pairs only, or of all 16 at once (above).
- That the 15 native classes of the eight pairs and the native files of 11, 17, 19, 23 are
  deleted from `EnumerationNative` (they stay in the history of git).
- Not part of (A), and not started without the user's word: the five long old classes
  ((14, 2) class (2, 7), (12, 3) classes (6, 2) and (3, 4), (10, 5) class (5, 2), (8, 2) class
  (4, 2): 31.3 hours together) could be generated again under the rules S and C before the
  rebuild, which would shorten it; that writes again five classes of the reviewed table, and
  how much it saves is not measured.


## 31. The table move done by (B): 1,050 pairs in the kernel table, 30 November

**Status: IN PROGRESS.** Built and checked; not reviewed; not committed. The user's words, after
section 30 and the question what (A) and (B) are: "B sounds good." The rule stands: G4–G6 may
not be added to, split, renamed, weakened or replaced without the user's approval; GPT reviews
before COMPLETE; the user handles commits.

**What (B) is, as built.** `Enumeration/Unram/Q{p}/Check.lean` stays as it was, byte for byte.
What the eight pairs need beyond it is in new files of the kernel library,
`Enumeration/UnramMore/Q{p}/Check.lean` (data and the kernel's tests) and
`Enumeration/UnramMore/Q{p}.lean` (`irred f`), in the same namespace `Enumeration.Unram.Q{p}`:

| p | in `UnramMore` |
|---|---|
| 2 | `nu12`, `conj4` |
| 3, 5 | `nu15` |
| 7 | `nu14`, `conj7` |
| 11 | `nu22`, `conj11` |
| 17, 19, 23 | `nu17`, `nu19`, `nu23` |

16 files, 347 lines. No class imports them: a class with f > 1 has f at most 11, and the first
file of each of these primes has the degrees 1 to 11. The split is by date, not by
mathematics: the first file has what the pairs of the table of 21 November need.

**What changed.**
- `Enumeration/tools/gen_pairs.py`: `LATER_PAIRS`, the 16 pairs that were not in the table of
  21 November, and `NATIVE_PAIRS`, the 8 still native. The first file is written from the pairs
  that are not in `LATER_PAIRS`, the rest goes to `UnramMore` (`write_unram_more`, which was
  `write_unram_native` and still writes the files of `EnumerationNative`). A class with f = 1
  that has `bound` (`has_bound`) gets `isCompleteClass_tot_nb` and `isCompleteList_prime_nb`.
- Kernel library, by `gen_pairs.py --all --date 2026-11-21` with the saved answers of the LMFDB
  of that date: `Pairs.lean`, `Pairs/Q{p}.lean` of the eight primes, `TameCases/Q{p}.lean` of
  2, 3, 5, 7, 11 (the five tame classes of the pairs: 8 fields), the 16 new files. Every other
  generated file of `Enumeration` came out byte for byte. The generator asked the LMFDB today
  for the rows of the 15 wild classes, for its own checks; nothing of them is written.
- Native library, by `gen_pairs.py --native 2:16,18,20,22 3:18,21 5:20 7:21 --date 2026-11-24`:
  17 files written again; its 13 files of the primes 11, 17, 19, 23 (`Unram`, `TameCases`,
  `Pairs`) removed, since it has no pair of these primes any more.
- By hand: `Enumeration/Coverage.lean` (`nativePairs` is the 8 pairs left); the texts and the
  imports of `Enumeration.lean` (the 14 modules of the traversal, the 15 classes) and the text
  of `EnumerationNative.lean`. Both say **IN PROGRESS** now, where they said READY FOR REVIEW
  of the state of 25 November.
- Not touched at first: the 15 native classes of the eight pairs, then still in
  `EnumerationNative/Cases`, in no table, imported by nothing (deleted later the same day, on
  the user's word: below).

**Checked.**
- Before the build, `lake build --no-build` on the 42 classes of `Enumeration/Cases` and on
  the 39 of `EnumerationNative/Cases`: all up to date. So no class is built again.
- `lake build Enumeration EnumerationNative`, two jobs, in the group limited to 6 GB: 170 s on
  the clock, 50 modules built and none of them a class, 2.7 GB at most together. After the
  texts of the two root files: 75 s.
- `#eval`: `table` has 1,050 rows and 24,677 fields; `listTable` 10 rows and 1,570 fields;
  `nativeTable` 8 rows. The eight rows that moved have 5,493, 1,172, 1,012, 654, 2,346, 290,
  362, 530 fields: 11,859.
- `#print axioms`: `table_complete`, `listTable_complete`, `tableKeys_nativeTable`,
  `tableKeys_fullTable`, `Pairs.Q2.complete12`, `Pairs.Q11.complete22`,
  `Pairs.Q23.completeList23`: `propext`, `Classical.choice`, `Quot.sound`. `tableKeys_table`:
  none. `nativeTable_complete`, `fullTable_complete`: these three and 177 of `native_decide`
  (229 before: 24 static checks and 153 ranges are left).
- Not evaluated in Lean this time: the number of fields of `nativeTable`, 1,368,609. It is the
  generator's count, which it compares with the LMFDB's counts.

**The tables now.**

| | pairs | fields |
|---|---|---|
| `table` (kernel alone) | 1,050 | 24,677: 16,793 in 42 classes by trees, 6,834 in 2,363 tame classes, 1,050 unramified |
| `nativeTable` | 8 | 1,368,609: 24 classes by trees, 9 tame classes, 8 unramified |
| together | 1,058 | 1,393,286 |

**Later the same day, on the user's word.** I had asked three things: commit and push; "Delete
the 15 unused native classes, or keep them as a reference for comparison?"; a review of the
move by GPT. The answer: "Yes to all three". I read the second as: delete.

- Committed: `ff9f5c9` (the header of a class in pieces), `58c422d` (the five classes of
  section 29), `99a5e77` (the move), `ed70101` (the deletion), then the notes; pushed.
- Deleted in `ed70101`: the 15 native classes of the eight pairs, 82 files, 14,645 lines.
  `99a5e77` is the last commit that has them; one comes back with
  `git checkout 99a5e77 -- EnumerationNative/Cases/Q17E17 EnumerationNative/Cases/Q17E17.lean`.
  The build after it: 70 s, status 0.
- The review: `nov-30-move-review.md` is the note for the reviewer, with seven questions.

**The review of the move.** By GPT, the same day, on `1b95e84..ed70101`: ACCEPT WITH
CORRECTIONS, no blocking finding (`nov-30-move-review.md`, section 6, with the report as given).
It answered the seven questions without a finding: each of the eight rows has every class with
e f = n, proved about the list and the unramified polynomial that the row shows; the two new
theorems conclude what the old ones conclude; no name is defined twice; the two tables together
still have each of the 1,058 pairs once; nothing refers to a deleted file; no change of the
roadmap. Its remarks, and what was done:

- The generator wrote `Enumeration/Unram/Q{p}/Check.lean` on every run, so a later run with
  another date would have changed the header and made Lake check every class with f > 1 again.
  Corrected: a file of `Enumeration/Unram` that exists is compared below its header and never
  written (`--rewrite-unram` to write it); the script stops before it writes anything if it
  would differ. Tried with another date, with the recorded date, and with pairs that would
  change the file.
- "A wrong polynomial makes the build fail" in `gen_pairs.py`, and "the LMFDB's lists" in the
  two root files: corrected; the theorems are about the lists as written, and that they are
  the LMFDB's is not proved. Built again: 70 s.

The user, on the report of this: "Ok. Fix the hazard as you proposed". The four trials were
run again (also `--native` with another date: no file of `Enumeration` changes), the tree came
back byte for byte, and Lake had nothing to build. The same question was asked of the other
generated files: the classes of both libraries import `Enumeration/Unram/Q{p}` only, never
`Enumeration/UnramMore` or `EnumerationNative/Unram`, so a new date in those costs seconds.
Asked whether to commit them, the user: "Sure. Please commit and push". Committed in three
(the generator, the two root files, the notes).

**Not done.**
- The eight pairs left: (16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3), (20, 5), (21, 7).

## 32. The stop, the audit, the table for the paper, and the review of the whole state, 30 November

**The user's decisions.** Asked what reasonable next steps are, the user took five, in these
words: "1. sounds good. please do that. 2. i think we're dong for now. get GPT to review. i'll
bring this up later at a workshop, to see how we could continue. 3. sure, comparison table for
the paper would be nice. 4. we can skil the C and U rules for now. i want to spend time
digesting what has happened so far. 5. this is a TODO for the future. don't worry about it
yet. Two things: sure, change the paper plan to accurately reflect what actually happened."
The five were: (1) make the result checkable from the repository alone; (2) say what "done"
is, and have the whole state reviewed; (3) a table of native against kernel for the paper;
(4) the proofs of "C on a basis" and of rule U; (5) one build from a clean clone.

**Done.**

- `scripts/EnumerationAudit.lean` **[kernel and interpreter; run]**: the statements of the
  seven theorems on the tables as Lean prints them, the numbers of rows and of fields, and
  the axioms; a check that fails is an error. 109 s; exit 0. On a copy with three checks made
  wrong: three errors, exit 1. **Lean now counts the fields of the native table**: 1,368,609,
  and 1,393,286 with the kernel table, in about a minute and with no more memory than the
  import takes; until today this was the generator's count. By pair: (16, 2) 890,111; (18, 2)
  2,991; (20, 2) 314,543; (22, 2) 8,942; (18, 3) 130,647; (21, 3) 10,004; (20, 5) 7,587;
  (21, 7) 3,784. The 177 axioms of `native_decide` are 24 static checks and 153 ranges, and
  the audit prints the ranges of each class (`Q2E16` has 28).
- `scripts/run_capped.sh`, `scripts/guarded_build.py`: the two tools that were in a temporary
  folder, now in the repository, without a path of this machine; the logs of a guarded build
  go to `.lake/guarded_build/`.
- The saved answers of the LMFDB: copied to `lmfdb_cache/kernel-2026-11-21` (7 MB) and
  `lmfdb_cache/native-2026-11-24` (373 MB), a folder of the project that git ignores.
- `README.md`: a section on the two libraries (what is proved, building, the audit, the
  generators).
- `nov-30-comparison.md`: native against kernel for the eight pairs, by pair and by class,
  and rule S against S and C for the five classes built twice. Sizes counted by an Opus agent
  and again by me (30 rows, no difference); times and memory quoted from the notes. For the
  eight pairs together the kernel has 4.7 times the lines, 8.8 times the source, 71 times the
  compiled files and 9.3 times the time (16.5 h of file time against 1.8 h of CPU).
- `paper_plan.md` (the user's file): its facts corrected in lines marked **[Claude]**. The
  main ones: five groups of pairs, not four; S and C are proved and used, U is not; (17, 17)
  moved under S and C.
- The two root files: READY FOR REVIEW, with the target in the user's words. Built: 65 s,
  status 0, the two root files only.
- `nov-30-whole-review.md`: the note for the review of the whole state, with six questions.

**Not done, and not to be started without the user's word.**
- The proofs of "C on a basis" and of rule U; the pairs (18, 2), (21, 7), (20, 5), (22, 2),
  (21, 3) in the kernel; anything for (16, 2), (20, 2), (18, 3).
- One build of both libraries from a clean clone.

**The review of the whole state.** By GPT, the same day: ACCEPT WITH CORRECTIONS, no blocking
finding (`nov-30-whole-review.md`, section 7, with the report as given). It confirmed the chain
of the reviews, that READY FOR REVIEW fits the contract, that the roadmap files and
`Checker.lean` are unchanged since `f23e6ad`, and eight numbers of the comparison against the
notes. Its remarks, and what was done:

- **Entries and fields (the main point).** `IsCompletePair` says: a field given by an entry has
  degree n, and every extension of degree n is given by exactly one entry. It does not say
  that an entry gives a field, nor that the fields of one entry are all isomorphic. So
  1,393,286 is a number of entries; it is the number of isomorphism classes with those two
  facts, which are true (the polynomials are irreducible) and are not theorems about the
  tables. Done: the wording, in the two root files ("What is counted"), `README.md`, the
  audit, the comparison and the paper plan. Not done: the two facts in Lean. That is new
  work, in new files (`Statement.lean` cannot change without every class being checked
  again), and for the user to decide.
- **The audit took any axiom whose name has `_native`.** Now it asks for exactly one axiom,
  with the name that `native_decide` gives, for each of the 177 theorems that it lists
  (24 classes, 153 ranges), and that each axiom states `decide P = true` for the statement
  `P` of its theorem. 127 s, exit 0; two copies made wrong fail.
- **The generator compared without the imports.** Now with them (`without_comment`); the five
  trials again, with the same results.
- Three points of wording, corrected.

Built after the corrections: 65 s, status 0, the two root files only.
