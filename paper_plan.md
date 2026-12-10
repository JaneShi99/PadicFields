### Paper plans

Human written, except the lines marked **[Claude]**: on 30 November 2026, at the user's
request, Claude corrected the facts to what happened and added where the numbers are. Three
lines were changed in place and say so.

Here are some ideas for writing a paper about this project

- originally wanted to create a program that deterministaically generate certfiicate, but that might be too much
- Formalization of Mass formula is done by smoeone
  - **[Claude]** It is the dependency `MassFormula` of `lakefile.toml`, used with a local patch
    for Lean 4.34 (`dependency-notes.md`).
- Start with what I did, with one certificate for (2,2) or (3,2) was it?
  - **[Claude]** (n, p) = (3, 2): the quadratic extensions of ℚ_3, complete by the mass 5/6
    (`Cases/Q3Deg2`). The first pair of the enumeration done end to end was (4, 2), on 20
    November.
- Panayi tree compairson. At one point i thought panayi tree comparison would be O(n^2) many ops, so gave up
- Then realized one can use the Trie + Tree idea. This worked really really well
- divided into .,A,B,C,D, five groups of pairs **[Claude: was "four different classes"]**
  - **[Claude]** `.`: 1,027 pairs, 7,843 fields, no wild class. A: 7 pairs, 274 fields. B: 8
    pairs, 4,701 fields. C: 13 pairs, 45,167 fields. D: 3 pairs, 1,335,301 fields. Together
    1,058 pairs, 1,393,286 fields. The chart is in `nov-19.md`, section 6.
- original goal is to prove .,A,B in kernel and C, D with native decide
- and this step was done.
  - **[Claude]** `.`, A, B in the kernel: 1,042 pairs, finished 24 November. C and D by
    `native_decide`: 16 pairs, finished 25 November.
- in multiple sessions, it did A,B,C,D together. for native decide, used parallel cores.
  - **[Claude]** A and B are in the kernel, C and D were native. The native build ran with 4
    jobs: 9.8 hours on the clock, 37.4 hours of CPU.

- Then as it was getting done, i asked it about resources. which is important: the criteria on metrices to evaluate the efficiency of a certificate involves the following:
Disk space (lean files), compiled files .olean, and memory (peak memory).
  - **[Claude]** And kernel time. The rule the user set for a new method: go ahead only if it
    improves both disk space and kernel time.

- Then it suggested S, U, and C optimizations. S and C were proved and are used; U was only tried. **[Claude: was "It's been working on right now."]**
  - **[Claude]** Rule S is proved in `Enumeration/RuleS.lean` and rule C in
    `Enumeration/RuleCSound.lean`; the search that uses them is `Enumeration/Traversal.lean`.
    Rule U is a prototype: not proved, used by no class. The same holds for "C on a basis".
    Both would be needed for the classes with large q, such as (18, 2) class (2, 9).
  - **[Claude]** With S and C, eight of the 13 C pairs moved from `native_decide` to the kernel
    on 30 November: (12, 2), (14, 7), (15, 3), (15, 5), (17, 17), (19, 19), (22, 11), (23, 23).
    Now 1,050 pairs (24,677 fields) are checked by the kernel alone, and 8 pairs (1,368,609
    fields) by `native_decide`: five C pairs, (18, 2), (20, 5), (21, 3), (21, 7), (22, 2), and
    the three D pairs, (16, 2), (20, 2), (18, 3). By fields the kernel has 1.8 %.
  - **[Claude]** The user's decision of 30 November: stop here for now; C on a basis and U are
    not started.
  - **[Claude]** What the theorem says, for the paper: every extension of degree n of ℚ_p is
    given by exactly one entry of the list, and an entry only gives fields of degree n. That
    each entry gives one isomorphism class, so that 1,393,286 is a number of fields and not
    only of entries, is true (the polynomials are irreducible) but is not a Lean theorem about
    the tables. Found by the GPT review of 30 November; a candidate for later.


- Eventually, we'd like to export a githue repo where you can run everything properly.
  - **[Claude]** `README.md` has the build commands and `scripts/EnumerationAudit.lean` checks
    the statements, the counts and the axioms. One build from a clean clone has not been run
    yet (about 90 hours of one core for the kernel library, about 36 hours of CPU for the
    native one): a TODO.
- There are also some complexity estimates there
  - **[Claude]** The cost model is in `nov-19.md`, section 6; the estimates for the rules are
    in `Nov26.md`, sections 18 to 25.

- (17,17) finished for the S and C, successfully moved from native decide to kernel. (write down the practical speedup in space and time) **[Claude: was "S, U, C"]**
  - **[Claude]** (17, 17), 290 fields. Native: 72 s of CPU, 445 lines. Kernel under S alone
    (28 November): 21 minutes, 6.5 GB for the largest file. Kernel under S and C (30
    November): 11 minutes, 1.1 GB, 1,445 lines. The model for the kernel without the rules
    gave 2 days; that was never run.
  - **[Claude]** The table for all eight pairs is `nov-30-comparison.md`. The kernel costs more
    than native on every count (4.7 times the lines, 71 times the compiled files, 9 times the
    time); what it buys is that nothing is trusted beyond the kernel.

- the files in `PadicFields/Enumeration` generate the verification lean files
  - **[Claude]** The generators are the Python scripts in `Enumeration/tools`. The checker and
    its theorems (`Enumeration/*.lean`) are written by hand; the files under `Cases`, `Unram`,
    `TameCases` and `Pairs` are generated.


- Nov 30: realized the eisne+unram route is not fully closed:

 /btw i thought the eisen+unram is already proven?

     Yes, the main theorem is proven for the unram + eisen presentation. What I called "the eisen+unram route" in the last
     two answers is a small addition on top of it, and I named it badly.

     Already proven (for all 1,058 pairs, 8 of them with native_decide):
     - every field given by an entry (ν, φ) has degree n;
     - every extension of degree n of ℚ_p is given by exactly one entry.

     Not proven in Lean, though true:
     - each entry gives at least one field;
     - all fields given by one entry are isomorphic.

     Without these two, "N entries" is proven but "N fields up to isomorphism" is not quite.

     The two ways to add them:
     - Directly from ν and φ (what I meant by "eisen+unram"): use their degrees f and e with e·f = n. My estimate was two to
       four days, with no long computation.
     - Through the link to LMFDB's coeffs polynomial: this also gives the match to the displayed polynomials, but the link
       exists for only 461 of the 1,050 kernel pairs and none of the 8 native ones, so it is the larger job.

     So nothing about the existing result is in doubt. The question is only whether to add the last step that turns "exactly
     one entry" into "exactly one field".
