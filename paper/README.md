# Paper plan for PadicFields

Planning notes for the author · 15 December 2026 · repository snapshot `cc27a38`

**Working manuscript** — Read [the PDF](Draft.pdf) or the [offline HTML edition](Draft.html).
Edit [Draft.md](Draft.md) and [Figure 1](quartic-search.svg). The first draft
includes the abstract, §§1–8, both appendices, acknowledgments and references.
It describes the proof at `cc27a38`. The historical results in §7 and Appendix B
come from the November records. The author deferred the discussion of
certificate efficiency in §7.2. Keep the example below in these notes.

**Start with the [two worked examples](Walkthrough.md).** The first fits on a scrap of paper.
The second follows one calculation in Lean, with all the results printed in the notes.
Neither requires running software. The [evidence and references](Evidence.md) are for checking
claims while drafting. The [original author notes](../paper_plan.md) remain the record of intent.

**Working title** — Certifying completeness of lists of p-adic fields in Lean 4

**Authors** — David Roe and Jia Shi

**Main contribution** — Lead with the algorithm for sharing root searches across
candidate polynomials. Use the LMFDB lists to show what the method can certify at scale.

**Verification goal** — The eventual goal is kernel verification for all 1,058 pairs.
The current draft reports 1,050 kernel rows and the eight rows that still rely on
`native_decide`. The [verification milestones](Evidence.md#coverage-and-trust)
describe the evidence needed to update that result.

**Central question** — In a fixed target field, how can one calculation on a region
exclude roots of many candidate polynomials at once?

**Scope** — Explain how a search for roots, a shared index of polynomials and a mass formula certify
lists derived from the L-functions and Modular Forms Database (LMFDB) for degrees 1 through
23 and primes below 200, and account for the cost and trust assumptions of that verification.

**Reader** — Assume familiarity with field extensions and modular arithmetic. Introduce local-field
notation through the examples. Assume no experience with Lean. Give the mathematical reason
for each check before naming the code that implements it.

## Decisions about the argument

1. **Begin with one certificate.** Use the two ramified quadratics over ℚ₃ to make
   non-isomorphism concrete. Add the unramified quadratic and ask what excludes a fourth
   possibility. That question gives the mass formula a purpose.
   At its first use, credit Serre for the totally ramified formula and Hyeon Seung-Hyeon
   for the Lean proof imported from [MassFormula](https://github.com/0stellensatz/MassFormula/tree/e9c4983120f9c3477c28acd0dd03d38fdad57fec).
   Explain how [GeneralMassFormula](../GeneralMassFormula/README.md) derives the sums
   by ramification index and residue degree, then the sum for a fixed degree.
2. **Give the central idea the most space.** Many candidate polynomials share initial
   digits. A single search inside a target field can exclude many of them at once.
   Show why this is safe and how surviving labels also bound automorphisms.
3. **State the exact result.** Every degree-`n` subextension in a fixed separable closure
   has one representing position in its row. Every field represented has degree `n`.
   Count **1,393,286 entries** in **1,058 rows**. Keep the extra argument for a count of
   isomorphism classes separate. Report the assumptions of the full-table theorem at
   the revision used for the paper.
4. **Use the development history to explain decisions.** Keep the original generator
   ambition, the comparison bottleneck and the reason for measuring both space and time.
   Put the five historical groups in one compact appendix. Use the transition from
   compiled checks to kernel proofs to explain why the largest cases needed new methods.
   Reserve space in the methods section for David Roe’s ongoing work.

### From pairwise comparisons to a shared search (§§1, 5.1)

**Author’s recollection, 15 December.** The projected cost of separate Panayi
checks seemed so high that the author nearly gave up. On returning to the
problem, the author noticed repeated work and suggested using a trie.
The author recalls leaving the details of how to use it to Claude. Preserve
that distinction when describing the development and disclosing AI assistance.

The [September diary](../diary.md#L23-L28) raises the question of reusing work.
The [6 November roadmap](../roadmap.md#L8-L46) records the pause and counts
1,346,264 possible comparisons for `(n, p) = (12, 2)` after grouping by invariants.
Use this count to explain the concern. It measures neither time nor memory.

Distinguish two ways the algorithm shares work. For a fixed target and twist,
the tree computes a necessary condition once per region for all candidates.
The trie indexes their coefficient digits so that a single lookup finds the
candidates meeting that condition. The [November experiment](../nov-19.md#L52-L84)
compared filtering the list with trie lookup within the shared search. It
does not measure the cost of the original pairwise approach.

## Proposed layout

Allow roughly 16 pages for the body before venue formatting. The headings below are
working headings. The last column gives a question the reader should be able to answer.

| Section | Pages | Order of treatment and exhibit | Reader check |
|---|---:|---|---|
| 1. From pairwise tests to a shared search | 1 | Motivate the algorithm with the cost of repeated Panayi checks. Preview the tree and trie, then give the database application, prior enumeration, range and trust assumptions. | What work can be shared across candidates? |
| 2. Quadratic extensions of ℚ₃ | 2 | **2.1 Root exclusion** by reduction and substitution. **2.2 The full mass** with Table 1 and the duplicate. **2.3 Shared work** with the author’s recollection and the first three coefficient digits. | How can the calculation for one polynomial exclude a whole family? |
| 3. Entries and theorems | 1.5 | **3.1 Two generators** and the classes of the quartic row. **3.2 Scope of the result** with the two quantifiers, coverage, proof assumptions and the distinction between entries and classes. | Which direction of uniqueness is proved? |
| 4. Completeness from bounds | 2 | **4.1 Partition mass** from the imported proof of Serre’s formula over the unramified base and the embedding count. **4.2 Certification criterion** from lower bounds on weights, pairwise non-isomorphism and positivity. | Where does the argument fail if two candidates are isomorphic? |
| 5. Simultaneous root bounds | 4 | **5.1 Pairwise cost** and 298 possible comparisons. **5.2 Regions and coefficient digits** with the valuation argument. **5.3 Trie lookup** with Figure 1. **5.4 Twists and automorphisms** followed by the ten-entry mass check. | What would be missed by using only the identity on the base? |
| 6. Verification in Lean | 3 | **6.1 Class checks** for the unramified, tame and wild cases. **6.2 Soundness and assembly** from finite arithmetic to a row. **6.3 Search reductions** S, C and splitting. **6.4 Kernel verification of the largest cases** reserved for the methods and soundness proofs that reach the final theorem. | What can compiled code supply without its results being trusted? |
| 7. Coverage and resource costs | 2 | **7.1 Verification milestones** with Table 2 tracking the move from 16 native rows to eight and the work toward zero. **7.2 Time, storage and memory** with Table 3, the pooled five-class results and final measurements when available. | Why did the last eight pairs matter so much? |
| 8. Limitations and conclusions | 1 | **8.1 Limits** on provenance, single polynomials and reproducibility. **8.2 Conclusions** on what the full-table proof certifies and which assumptions it uses. | Which claims still need separate evidence even after kernel verification? |

**Appendix A** should map mathematical statements to Lean definitions and record the
version, setup, patch, input provenance and audit procedure. **Appendix B** should carry
the five groups, detailed resource comparisons and any cost model retained after review.
Keep essential proof steps in the body. Reserve space for references, software credits,
funding and an accurate account of assistance with code and writing.

### DEFERRED — Counting isomorphism classes (§3.2)

Report **1,393,286 entries**. The [15 December proposal](../improvement-dec-15.md)
explains how the tower law could give one ℚₚ-isomorphism class per position.
The degree conditions across all rows and the resulting bijection remain to
be formalized. Mention this as future work in §8.1 if it remains open.

### TO DISCUSS — Certificate efficiency (§7.2)

Suppose two formats certify the same result under the same trust assumptions.
One takes **one hundredth of the verification time** and requires **ten times
the storage**. When would we prefer it? These figures are hypothetical.

Consider someone who downloads and checks the certificate once and someone
who stores it locally and checks it often. How large are the files in each
case? Does either format exceed the available disk space or memory?

For now, [Table 3](Evidence.md#resource-comparisons) should report kernel time,
source bytes, compiled `.olean` bytes and peak memory separately. Leave open
how to weigh those costs. Use the degree-17 example to show why the distinction
matters. Checking took less time and peak memory fell, while source size grew.

## Exhibit plan

| Exhibit | What to show | What to make explicit |
|---|---|---|
| Table 1 | [Three quadratics](Walkthrough.md#three-quadratics-over-the-3-adic-numbers), with invariants, weights and total | A duplicate entry can hide an omission. |
| Table 2 | [Verification milestones](Evidence.md#coverage-and-trust) by pairs and entries | Keep the November results as baselines. Add the final row when the full-table audit confirms it. |
| Figure 1 | [One target in a class of ten](Walkthrough.md#one-target-in-a-class-of-ten). Put the search on the left and the matching index sets on the right. | Label the two final branches separately. A label counts a possible root. Repeat for the second twist. |
| Table 3 | [The three configurations for degree 17](Evidence.md#resource-comparisons), followed by the five-class aggregate | Group the two kernel rows together. Separate memory from bytes on disk. Mark missing observations. |

## Preparation and review

Use Carol Vidoli’s [Technical Report Writing](https://ntrs.nasa.gov/citations/19930013813),
chapters 1–2 and 4–7, for the sequence of work. Use the
[NASA Publications Guide for Authors](https://ntrs.nasa.gov/citations/20150013303),
§§4.2, 4.4 and 5, for organization and presentation. Apply the writing guidance to a
mathematics article. A journal can determine the eventual layout.

- **Before prose**, explain the two examples aloud using the questions in the walkthrough.
  Check the intended scope against the [claim list](Evidence.md#claims-and-their-support).
  The recommended baseline is the existing entry theorem. Choose a stronger headline only
  if its extra argument and verification status will be included.
- **First drafting pass**, start with the examples, then the criterion and root argument.
  Follow with the formal statement, implementation, measurements and limitations.
  Write the introduction, self-contained conclusion and abstract after the evidence is fixed.
  The abstract needs the problem, method, main result and its trust qualification.
- **Mathematical review**, check every quantifier, normalization and bound. Match each
  claim to a theorem, a measurement or an explicit argument. Reconcile any changes from
  David Roe’s work against a named revision before changing numbers.
- **Reader review**, have a reader unfamiliar with Lean explain the prefix search and the
  trust table. Replace any unexplained code name with its mathematical role. Start each
  paragraph with a complete thought, use short active sentences, define symbols at first
  use and put each exhibit near its first mention. Recheck references and units after edits.
- **Release review**, confirm the venue, byline, contributor credits and software versions.
  Record exactly which builds or audits were completed. A future clean build is a separate
  project task. The paper plan requires no build.
