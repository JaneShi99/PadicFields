# Evidence for the paper

[Outline](README.md) · [Examples](Walkthrough.md) · [Author’s notes](../paper_plan.md)

Snapshot `cc27a382dc86b5d27a7385d2f051a72b3a217513` on `enumeration-prototype`.
The statements below follow the Lean definitions. The November logs supply historical
measurements. This planning pass checked the small [quartic calculation](Quartic.lean),
read the generated row summaries and counted source sizes. It did not rebuild the
libraries. A fresh audit attempt was stopped. For the last recorded successful audit see
[the November review and corrections](../nov-30-whole-review.md), §7.

## Claims and their support

| Claim for the author to check | Evidence and limit |
|---|---|
| An entry (ν, φ) represents E if some root ζ of ν and some root x of φ specialized at ζ generate E over ℚₚ. | [Statement](../Enumeration/Statement.lean), `Entry` and `IsGenerated`. This defines a relation between positions and embedded fields. |
| Every represented field has degree n. For each degree-n intermediate field of the separable closure, there is exactly one representing position (class index, entry index). | [Statement](../Enumeration/Statement.lean), `IsCompletePair.finrank` and `.existsUnique`. The Lean argument order is `p n`. Use `(n, p)` for names in the article. |
| Every row has these properties. Every desired pair occurs once. | [Combined table](../EnumerationNative/Pairs.lean), `fullTable_complete` and `tableKeys_fullTable` respectively. [Coverage](../Enumeration/Coverage.lean), `mem_allPairs`, specifies the range. A completeness theorem alone could hold for an empty table. |
| The tables contain 1,393,286 entries. | [Audit](../scripts/EnumerationAudit.lean), §2, sums list lengths using `#guard`. This is a computed count. The separate `listTable` overlaps the main table. Never add it to the total. |
| The inputs came from the LMFDB table `lf_fields`, chiefly `unram`, `eisen` and `aut`. | [Generators](../Enumeration/tools/) and the file headers record provenance. The proofs concern decoded lists in the repository. An exact match to an external snapshot or to the live site is outside the theorem. |
| In 461 rows, each entry has a corresponding polynomial over the integers that generates the same fields. | [Definition](../Enumeration/Statement.lean) of `IsLinkedPair`, [link proof](../Enumeration/Link.lean) and [pair files](../Enumeration/Pairs/). There are 461 `linkedN` declarations in the kernel rows and zero in the other eight. Degree 1 and the nine prime degrees give 460 rows, with `(4, 2)` the additional example. |

**Extra argument for a count of isomorphism classes.** For each position, check that
the monic polynomials ν and φ have positive degrees whose product is n. In characteristic
zero the separable closure contains roots for both steps. For any such choices,

$$
n=[\mathbb{Q}_p(\zeta,x):\mathbb{Q}_p]
=[\mathbb{Q}_p(\zeta):\mathbb{Q}_p]\,[\mathbb{Q}_p(\zeta,x):\mathbb{Q}_p(\zeta)]
\le (\deg\nu)(\deg_X\varphi)=n.
$$

The first equality uses the row's degree statement. Both degree bounds must be equalities,
so the two polynomials are minimal at their respective steps. Sending one ζ to another
transports the coefficients of φ and extends by sending the first x to the second x.
This gives one isomorphism class per position. Conversely, an isomorphism carries a
generating pair to a generating pair for the same position, so two positions cannot
represent isomorphic fields by uniqueness.

This is a proof plan. The extra table-wide degree check and the resulting bijection
have no separate Lean theorem here. Keep the entry formulation unless these premises
are established for all rows and the text states which steps are formalized. The
`coeffs` link is a different question and is unnecessary for this argument.

## Notes on the first draft of §2

- The [handwritten certificate](../Cases/Q3Deg2/Certificate.lean) checks
  the substitution for X² + 6. The [weight proofs](../Cases/Q3Deg2/Weights.lean)
  use tameness for the two ramified candidates and a unit discriminant for
  the unramified one. The draft gives a short independent discriminant–index
  argument for Table 1. The [classification](../Cases/Q3Deg2/Completeness.lean)
  is up to isomorphism in this example.
- The [historical counts](../roadmap.md#L31-L40) group by e, f and discriminant
  exponent. Read the old table in prime-first order. These are potential
  comparisons. The author’s account of the pause and the suggestion to use
  a trie comes from the 15 December discussion.
- Equation (2) in the [draft](Draft.md) is an illustrative extension of
  the hand calculation. The sign of the linear term follows from 3 = −π².
  For a in ℤ₃, reduction modulo π factors through ℤ₃/3ℤ₃ ≅ 𝔽₃. Thus the
  condition on a fixes the second base-3 digit of the constant term 3a.
  This explains the coefficient order. The actual hand certificate has
  one polynomial and uses no trie.

## Coverage and trust

**Table 2 working data.** The mathematical range stays fixed at 23 degrees and 46 primes.
The change is how Lean verifies the computations. Classify a whole row as native if
any part of its completeness proof depends on `native_decide`.

| Milestone | Kernel-only rows | Entries in those rows | Native rows | Entries in those rows |
|---|---:|---:|---:|---:|
| 25 November 2026 | 1,042 | 12,818 | 16 | 1,380,468 |
| 30 November 2026, still current at `cc27a38` | 1,050 | 24,677 | 8 | 1,368,609 |

**Target in progress.** All 1,058 rows checked by the kernel with zero native dependencies.
Add a dated result once the full-table proof is available. Recount the entries at that
revision. The November totals follow from the [eight-row comparison](../nov-30-comparison.md)
and the [audit counts](../scripts/EnumerationAudit.lean). At the second milestone, 99.24%
of rows used only the kernel, yet they held just 1.77% of the entries.

### Evidence for the final result

Record the revision and the names and statements of the final completeness and coverage
theorems. Check that they concern the same table, cover each required pair once and
preserve the meaning of `IsCompletePair`. Use the audit at that revision to confirm
that both theorems depend only on the standard axioms. The current audit explicitly
expects 177 additional axioms for the combined completeness theorem. Its historical
success cannot establish the new result.

For §6.4, match each optimization used in the final eight pairs to its soundness proof
and the class checks that use it. Compare arithmetic costs for small residue fields
with the cost of testing many residues for large ones. Keep prototype timings separate
from measurements of the completed proof.

### Evidence at the November milestone

- [Kernel table](../Enumeration/Pairs.lean), `table_complete`. The three standard axioms
  are `propext`, `Classical.choice` and `Quot.sound`. The combined coverage theorem also
  needs only these. The proof kernel checks proof terms.
- [Combined result](../EnumerationNative.lean). The eight pairs are `(16, 2)`, `(18, 2)`,
  `(20, 2)`, `(22, 2)`, `(18, 3)`, `(21, 3)`, `(20, 5)` and `(21, 7)`.
  The tactic `native_decide` records the result of each compiled computation as an
  additional axiom. These depend on Lean’s compiler, the C compiler and the runtime.
  The [audit](../scripts/EnumerationAudit.lean), §3, checks 24 static results and
  153 ranges, hence 177 additional axioms. It checks their types and association with
  the named computations. It does not independently recompute the results.
- **Class accounting.** The eight rows include 1,368,582 wild entries and 27 unramified
  or tame entries. The latter checks use the kernel. Across both tables the trees cover
  65 wild classes and one tame class. [The ramified quadratics over ℚ₃](../Enumeration/Pairs/Q3.lean)
  use a tree even though 3 does not divide 2. This explains why the count of tree
  classes is 66. Another 2,372 classes use the tame power test and 1,058 are unramified.

### History for Appendix B

| November workload group | Rows | Entries | Route at this snapshot |
|---|---:|---:|---|
| `.` (no wild class) | 1,027 | 7,843 | Kernel |
| A | 7 | 274 | Kernel |
| B | 8 | 4,701 | Kernel, with checks split as needed |
| C | 13 | 45,167 | Eight moved to the kernel, five still use compiled checks |
| D | 3 | 1,335,301 | Compiled checks for wild classes |

Use [the November chart](../nov-19.md), §6, to identify the groups. They describe expected
costs at the time. Group C and pruning rule C have unrelated names. The original target
of 1,042 kernel rows and 16 using native checks was reached on 25 November. Eight C rows
with 11,859 entries moved on 30 November. Their 15 wild classes contain 11,843 entries.
The earlier [roadmap](../roadmap.md) and [diary](../diary.md) explain the motivation
for sharing work. Older notes order some pairs by prime first. The hand example is
`(2, 3)` and the first complete enumeration example was `(4, 2)` on 20 November.

## Proof map for Appendix A

| Step | Where to verify it |
|---|---|
| Import Serre’s totally ramified formula. Pass to the unramified base, scale discriminants and count embedded copies. | [Transport](../GeneralMassFormula/Transport.lean), `tsum_partition`. [Embedding count](../GeneralMassFormula/EmbeddingCount.lean), `ncard_isoClass_mul_w`. [Partition](../GeneralMassFormula/Partition.lean), `tsum_one_div_w_mul_q_pow_d` and its degree version. |
| Derive completeness from positive weights. | [General criterion](../GeneralMassFormula/Completeness.lean), `existsUnique_of_sum_eq_partition`. [Checker criterion](../Enumeration/Complete.lean), `weightSum_eq_of_massOK` and `existsUnique_of_le_sum_partition`. |
| Interpret the finite arithmetic. | [Checker](../Enumeration/Checker.lean) gives operations on codes. [Model](../Enumeration/Model.lean), [Sound](../Enumeration/Sound.lean) and [GRModel](../Enumeration/GRModel.lean) connect the codes with the rings modulo powers of p. |
| Bound roots and allow all conjugates. | [Valuation](../Enumeration/Valuation.lean), `le_coeff_sub_of_root` → [Lookup](../Enumeration/Lookup.lean), `Trie.lookup_spec` → [Tree](../Enumeration/Tree.lean), `rootLeaves_sound` → [RelIso](../Enumeration/RelIso.lean), `classBound_of_checkTargets`, `relClass_sound`. The totally ramified case has [its own route](../Enumeration/Fields.lean). |
| Handle the easier cases. | [Irreducibility test](../Enumeration/Irreducible.lean) and [unramified uniqueness](../Enumeration/Unramified.lean). For tame binomials Xᵉ + pa, [the power test](../Enumeration/TameChecker.lean) compares the residues of $a^{(q-1)/\gcd(e,q-1)}$ under conjugacy. [Tame](../Enumeration/Tame.lean), `classBound_of_tameOK`, supplies the same type of bounds. |
| Assemble a row. | [Relative discriminant bound](../Enumeration/RelDiscriminant.lean), `d_relField_le` → [RelComplete](../Enumeration/RelComplete.lean), `relComplete` → [CompositeDegree](../Enumeration/CompositeDegree.lean), `isCompletePair_of_classes`. The last step accounts for every divisor f of n exactly once. |
| Reduce work without losing a possible root. | [Rule S](../Enumeration/RuleS.lean), `card_rootsNear_le_one_of_S`. [Rule C](../Enumeration/RuleCSound.lean), `kidsC_sound` and `Rules.sc_sound`. [Traversal](../Enumeration/TraversalSpec.lean), `checkTargetsBy_of_cut`, and [trie checks in parts](../Enumeration/TriePartsSpec.lean), `trieOK_of_parts`, justify smaller computations. |

**Notation.** In the paper specialize the ground field to ℚₚ and use $q=p^f$ for the
residue size of the unramified extension. In the general library `q K` means the
ground field’s residue size. Keep `d` for the absolute discriminant exponent, `D` for
the checker exponent and `c` for working precision. Use `N` for list length, `n` for
field degree and `b` for the size of one comparison group.

## Resource comparisons

**Table 3 working data.** Pair `(17, 17)` has 290 entries. Measurements below cover its
289-entry class `(17, 1)` only. Memory is the reported peak for checking a file.
Source bytes and lines include the class statement and generated submodules.
Compiled bytes count corresponding `.olean` files only.

| Configuration | Time and basis | Peak memory | Source lines | Source bytes | Compiled bytes |
|---|---|---|---:|---:|---:|
| Kernel, S alone | 21 min summed file time | 6.5 GB | 1,163 | 77,919 | Unavailable |
| Kernel, S and C with splitting | 11 min summed file time | 1.1 GB | 1,445 | 95,306 | 6,392,840 |
| Original native traversal | 72 s tree CPU | Under 0.7 GB per range file | 445 | 17,449 | 150,992 |

- **What changed.** The later kernel run took about 48% less summed file time and
  used about 83% less peak memory. Source bytes rose about 22%. The second configuration
  split 17 targets into 119 pieces. Credit the combined change. A disk saving for this
  class is unsupported. No S-only compiled size was recovered.
- **Across five classes**, summed kernel file time went from about 5.6 h to 1.8 h.
  Generated source fell from 768,277 to 696,026 bytes, about 9.4%. Both measures
  improved in aggregate. The [original development goal](../paper_plan.md) was
  to reduce both time and disk use. How to weigh the two when they move in
  opposite directions remains open for §7.2. The historical hardware, job counts
  and splitting policies limit causal conclusions.
- **Across all 15 moved wild classes**, the native version had 516,850 source bytes and
  3,118,720 compiled bytes. The kernel version had 4,537,385 and 220,273,480.
  The native trees took 6,406 CPU seconds. The kernel files took 16.5 h in sum.
  The proof assumptions, traversal and timing boundaries differ. Avoid a speed ratio.
- **Separate experiment to isolate the rules.** [November experiments](../Nov26.md), §18,
  used a compiled prototype on the 289 targets. Original, C alone, S alone and S with C
  took 72.7, 2.76, 0.291 and 0.140 seconds, respectively. Use this as exploratory evidence
  for pruning. It does not measure kernel proof checking.
- **Historical forecast.** The two-day figure for the original kernel traversal in
  [the cost model](../nov-19.md), §6, was extrapolated from small cases. No such timed run
  exists. The 9.8 h elapsed and 37.4 h tree CPU with four jobs in
  [the native notes](../EnumerationNative.lean) describe the earlier 16 rows.

**Recount method.** See [comparison](../nov-30-comparison.md), §§2–5, and
[build notes](../Nov26.md), §§21, 24 and 26–29. For each class X, take the Git blobs
`Cases/X.lean` and `Cases/X/*.lean` within the relevant library. Sum byte counts and
newlines at `99a5e77` (native), `e37b7b1` (S) and `9089c7a` (S and C). For the five-class
comparison use Q17E17, Q19E19, Q23E23, Q7E14 and Q7E7F2. Compiled sizes use matching
module paths in the local build cache, including surviving historical native artifacts.
An unrestricted directory total can include obsolete files. These sizes are snapshot
observations. A fresh build would need its own measurements.

**Complexity.** Count comparison opportunities as a sum of binomial coefficients
over groups. For the new traversal separate trie construction and validation, target
access, twists, visited nodes, residues tested and children constructed. A node follows
at most $\min(V,ec)$ digit levels. The implementation uses lists for children and for
target selection. In particular, repeated `listed.getD t` can itself take quadratic
total list work. The trie avoids scanning every polynomial at every node. A linear
end-to-end running time does not follow. Use [the lookup experiment](../nov-19.md), §3,
as an illustration only. Target 0 of the 1,544-entry class `(8, 1)` of `(8, 2)` took
59 s with filtering and about 1 s with a trie. The trie sample averaged about 10 s over
16 targets.

## Sources and attribution

Use these references where the corresponding idea first appears. Avoid a priority claim
about formal verification until a focused literature review supports it.

1. **Database and range.** Jones and Roberts give the earlier context in
   [A database of local fields](https://doi.org/10.1016/j.jsc.2005.09.003). Guàrdia, Jones, Keating, Pauli, Roberts and Roe,
   [Families of p-adic fields](https://arxiv.org/abs/2507.02360), describe the expansion.
   The LMFDB’s [completeness statement](https://www.lmfdb.org/padicField/Completeness)
   gives the degree and prime limits. The paper should credit the enumeration to its
   builders and identify the present contribution as certification of supplied lists.
2. **Pairwise baseline.** Pauli and Roblot,
   [On the computation of all extensions of a p-adic field of a given degree](https://doi.org/10.1090/S0025-5718-01-01306-0),
   §8, pp. 1651 ff., describe Panayi's root-finding approach. Cite their account
   explicitly if relying on it for Panayi’s method. The project formalizes a finite
   root-exclusion certificate for the opening example.
3. **Mass.** J.-P. Serre, *Une « formule de masse » pour les extensions totalement
   ramifiées de degré donné d’un corps local*, C. R. Acad. Sci. Paris A 286 (1978),
   1031–1036, Theorem 1 ([bibliographical record](https://www.college-de-france.fr/sites/default/files/media/document/2023-03/1977-1978_serre.pdf#page=4)).
   Credit the Lean formalization in [MassFormula at the pinned revision](https://github.com/0stellensatz/MassFormula/tree/e9c4983120f9c3477c28acd0dd03d38fdad57fec).
   The local Git history credits Hyeon Seung-Hyeon. Check preferred citation before
   publication. Identify the transport, partition and completeness results in
   [GeneralMassFormula](../GeneralMassFormula/README.md) separately. For the broader
   étale setting see [Bhargava](https://doi.org/10.1093/imrn/rnm052).
4. **Digits.** [Monge’s work on Eisenstein polynomials](https://arxiv.org/abs/1109.4617)
   gives background. See Guàrdia, Jones, Keating, Pauli, Roberts and Roe,
   [Distinguished defining polynomials for extensions of p-adic fields](https://doi.org/10.1007/s40993-026-00812-4),
   Proposition 6.6(1), for prefix agreement. Compare part (2)
   with the digit prediction in rule C. Describe the actual valuation and Taylor proofs
   in Lean. The project does not require a formalization of their entire reduction algorithm.
5. **Software and contributions.** Cite Lean 4 and mathlib at the versions used, the
   [MassFormula patch](../dependency-notes.md) and the Tau Ceti adaptation credited in
   [LocalFieldExtension](../GeneralMassFormula/LocalFieldExtension.lean). Separate
   David Roe’s [December experiments](../kernel-lab/README.md) from the production
   results. Confirm authorship, individual contributions and any AI-use disclosure
   with the authors and intended venue.

## Reproducibility for the eventual article

- Record the release commit, Lean and mathlib 4.34.0, the pinned dependencies and the
  compatibility patch. Link the [repository instructions](../README.md) from the
  artifact appendix. After setup, checking committed sources and regenerating them
  from database responses are separate tasks.
- For regeneration, retain the retrieval dates, SQL, response hashes, label order and
  transformations for `gen_case.py`, `gen_rel.py`, `gen_link.py` and `gen_pairs.py`.
  [The fetcher](../Enumeration/tools/native.py) checks counts and label uniqueness.
  The local `lmfdb_cache` is ignored by Git. Document what can be redistributed and
  how a snapshot can be identified before promising identical regeneration.
- Use a recorded audit result with the same revision as the article. A clean-clone
  build of both libraries remains unreported. Do not infer one from incremental builds.
  Leave resource-intensive runs to the coordinated verification effort. If new logs
  arrive, record hardware, memory limit, job count, cold or warm cache, exact file set,
  CPU and elapsed time separately, and the memory metric and units.
- The December work tests packed arithmetic, tables and search reductions. Its dry
  run and sample-based estimates do not change the theorem dependencies. Rule U and
  the basis variant of C remain outside the production proof. Update the trust table
  only after revised theorems and an audit support a change.
