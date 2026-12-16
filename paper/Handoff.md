# Resume the paper discussion

Working snapshot `cc27a38` on `enumeration-prototype`, 15 December 2026.
The [paper plan](README.md), [examples](Walkthrough.md) and [evidence](Evidence.md)
are in place. The [first draft](Draft.md) includes the abstract, §§1–8,
[Figure 1](quartic-search.svg), Tables 1–3, Appendices A and B, acknowledgments
and references. The [20-page PDF](Draft.pdf) is also linked from
`~/Documents/PadicFields-Draft.pdf`.
The [offline HTML](Draft.html) embeds the equations, fonts and figure.

## Pick up here

The author has worked through the examples, tree and trie, pruning, twists,
automorphism bounds, mass argument, verification and cost discussion. Ask one
short question at a time and use plain text or Unicode for mathematics in chat.

[`IsCompletePair`](../Enumeration/Statement.lean#L101-L110) says that every field
represented by an entry has degree n, and that each degree-n subfield of a fixed
separable closure of ℚₚ has exactly one representing position in its row.

On 15 December the author worked through the empty position, the product of
two quadratics, conjugate roots and the tower law in the quartic example.
The author asked to [record the stronger result](../improvement-dec-15.md)
and defer implementation. Keep **1,393,286 entries** as the current count in
§3.2.

The author chose the **algorithm** as the paper’s main contribution. The
[paper plan](README.md#decisions-about-the-argument) records the author’s
recollection of nearly abandoning pairwise Panayi checks. The author suggested
using a trie to reuse work and left the details to Claude. The question about
what the author originally imagined storing in the trie has been answered.

The author has already explained that scanning for the same digits gives
the same survivors and that scanning N candidates at each of k nodes for N
targets costs kN² tests. Do not repeat these questions.

**Next pass.** The author deferred the discussion of certificate efficiency
in §7.2 on page 14. Leave the placeholder in the draft. The hypothetical
example remains in the [paper plan](README.md#to-discuss--certificate-efficiency-72).
The byline is **David Roe and Jia Shi**. Review contributor
roles, the AI-use statement, funding and venue before submission.

The author wants both mathematics and the story of the
algorithm, in a slightly more formal register. Section 2.3 now describes the
pause in terms of projected certificate costs. Keep the narrative concise.
Sections 3–5 give the exact theorem, mass criterion and quartic search.
The generalization in §2.3 illustrates the trie and is separate from the
[handwritten Lean certificate](../Cases/Q3Deg2/Certificate.lean).

Section 6 explains the tame power test, how to check the child polynomial
in (14), rules S and C and the current verification assumptions. Rule C
is illustrated on Figure 1. The quartic proof uses the original traversal.
Sections 7–8 report the measured costs, limits and conclusions. Appendix A
maps the mathematics to the Lean statements. Appendix B includes the five
groups of rows and the five-class comparison. The draft uses existing
measurements and records, without a new Lean build or audit.

Follow the author's [Lifting L-polynomials of genus 3 curves](https://arxiv.org/html/2602.00965v2)
for the style of the mathematical exposition, together with the two NASA
guides linked in the plan. Use first-person plural to explain what we compute
and why. Give the main idea before the proof, then return to the example.
Keep references to
Theorem 3.1, Proposition 4.1 and Lemma 5.1 consistent as the paper grows.
Refresh the reading copies after editing. The current render helpers are
temporary files under `/tmp/padic-article/`.
The PDF page breaks are specific to this draft and will need adjustment as it grows.

## Decisions to carry forward

- Follow [the author’s notes](../paper_plan.md) and the NASA writing guidance
  linked in [the plan](README.md#preparation-and-review). Credit Hyeon Seung-Hyeon
  for the imported Lean proof of Serre’s mass formula. Explain how this project
  uses it.
- At this snapshot, 1,050 of 1,058 pairs use kernel proofs alone. Eight still
  depend on `native_decide`. David Roe’s work toward kernel verification is
  ongoing. Check the revision and audit evidence before updating those claims.
- Keep certificate efficiency marked **TO DISCUSS** in §7.2. The 100-fold
  speedup and tenfold storage increase are hypothetical. Report kernel time,
  source size, compiled size and peak memory separately.
- Keep this work to reading, discussion and writing. Leave builds, benchmarks
  and other memory-intensive runs to David Roe’s coordinated effort. The
  lookup proposal in `GPT_suggested_improvement.md` is a separate local note for Claude.
