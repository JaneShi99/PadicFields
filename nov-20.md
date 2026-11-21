# Questions for the user: 20 November 2026

Claude needs answers to the seven questions below before going on. Each has the options, Claude's
recommendation and a line for the answer. Background is in `nov-19.md`; section numbers refer to
it. Estimates are labelled **[estimated]** as there.

**Where things stand.** (n, p) = (4, 2) is proved end to end: theorem
`Enumeration.Pairs.Q2.complete4`, 59 fields, kernel-checked, standard axioms only (section 13).
The work builds and was committed on 20 November. The whole effort is **IN PROGRESS**.

**The rule that still applies.** G4–G6 and their completion criteria may not be added to, split,
renamed, weakened or replaced without the user's approval. Partial work stays IN PROGRESS. GPT
reviews before COMPLETE. The user handles commits.

## 1. Commit

The (4, 2) step was 25 uncommitted paths. This file and `notes.md` were new as well.

- a. One commit with everything, both notes files included. **(recommended)**
- b. Commit the Lean work only; leave `nov-20.md` and `notes.md` uncommitted.
- c. Do not commit yet.

**Your answer:** "commit now" (the user, 20 November). Claude took this as option a: one commit
with everything, both notes files included. Answered; nothing more is needed here.

## 2. The statement: one form or two

Today there are two forms.

- Prime n: `IsCompleteList p n polys`. One polynomial over ℚ_p per field, the LMFDB's defining
  polynomial. Four pairs, all rows of one table.
- Composite n: `IsCompletePair p n classes`. One entry per field, an unramified polynomial ν and
  an Eisenstein polynomial φ over it. Only (4, 2), outside the table.

Options:

- a. Every pair in the entry form, in one table. For prime n the one-polynomial form stays as a
  second theorem. **(recommended)**
- b. Every pair in the entry form only; the one-polynomial form is dropped.
- c. Keep both forms as they are, with two tables.

**[estimated]** (a) costs under 150 lines and a change to the generator. The class theorems it
needs exist already.

**Your answer:**

## 3. The statement: signs of the coefficients

Coefficients are natural numbers today. So the unramified entry of (4, 2) reads x + 2 where the
LMFDB has x − 2. Both describe the same field.

- a. Integer coefficients in the entries, so the Lean text matches the LMFDB's columns `unram`
  and `eisen` exactly. **(recommended)**
- b. Keep natural numbers and say so in the documentation.
- c. Give an unramified field by ν alone, without the polynomial of degree 1.

**[estimated]** (a) costs 100–200 lines; the checker does not change. Not yet checked: whether
the LMFDB's Eisenstein polynomials have negative coefficients in other pairs. In (4, 2) only
x − 2 has one. If they do, (b) cannot express those polynomials at all.

**Your answer:**

## 4. The LMFDB's single defining polynomial for composite n

Nothing links an entry (ν, φ) to the one polynomial over ℚ_p in the LMFDB's column `coeffs`. By
decision 6 this is a separate later target, to be costed first.

- a. Cost it now, by reading and small experiments only, before the statement is fixed. It may
  change what an entry should contain. **(recommended)**
- b. Cost it after the pairs coded `.` and A are done.
- c. Drop it: the entry form is the result.

**Your answer:**

## 5. The roadmap files

Facts:

- `roadmap.md` is marked human-written and says "paused (2026-11-06)".
- `current-milestone.md` holds the refactor milestone, READY FOR REVIEW since 20 October. Its
  workflow says the next milestone becomes current only after the current one is accepted.
- The `Enumeration/` library appears in neither file.

**5a.** Has GPT accepted the refactor milestone? (yes / no / not yet reviewed)

**Your answer:**

**5b.** How should the new work be cut into milestones?

- a. One milestone per stage of decision 6: stage 1 is (4, 2); stage 2 is the 1,034 pairs coded
  `.` and A; stage 3 is B in the kernel and C, D by `native_decide`. GPT reviews after each
  stage. **(recommended)**
- b. One milestone for all 1,058 pairs. It stays IN PROGRESS until the end.
- c. Leave the roadmap files alone for now.

**Your answer:**

**5c.** Draft text for stage 1. Edit freely.

> **Enumeration, stage 1: (n, p) = (4, 2).** A checker verified in Lean counts roots field by
> field and closes with the mass formula. It proves `Enumeration.Pairs.Q2.complete4`: every
> extension of ℚ₂ of degree 4 is ℚ₂(ζ, x) for exactly one of the 59 LMFDB entries (unramified
> polynomial, Eisenstein polynomial). Kernel-checked; axioms `propext`, `Classical.choice` and
> `Quot.sound` only; no generated per-case proofs. **Status: IN PROGRESS** until the statement is
> settled (questions 2 and 3); then READY FOR REVIEW.

A correction: the draft Claude gave in the chat said READY FOR REVIEW. The statement is still to
be adapted, so IN PROGRESS is the accurate label.

**Your answer (accept / edit / reject):**

**5d.** Who writes it into the files, you or Claude? Should Claude also write a review note for
GPT for stage 1 (the statement, the file list, how it was checked)?

**Your answer:**

## 6. The next step

Claude's proposed order:

1. Adapt the statement (questions 2 to 4).
2. The power test for tame classes and the packed irreducibility test (section 4, method 5).
   **[estimated]** 900–1,350 lines of proofs, written once.
3. Generate the 1,027 pairs coded `.` and the three remaining A pairs, (n, p) = (6, 2), (6, 3)
   and (7, 7). Claude reports sizes and times first. **[estimated]** under 1 MB of data in all.

After that: memory splitting for B. Claude tells the user before anything for C or D.

**Your answer (go ahead / other order / wait):**

## 7. The D pairs: partial results on a subset

Your note is recorded in `notes.md`, with three readings of "subset".

**7a.** Is this instead of `native_decide` for the D pairs (decision 5), or in addition to it?

**Your answer:**

**7b.** Which partial result would you count as worth having?

- i. Whole classes (e, f) of a D pair, each proved complete. Works with today's theorems.
  **(Claude would start here.)**
- ii. All fields of one class with a given discriminant, proved complete. Needs Krasner's count
  by discriminant, which the repository states but does not prove.
- iii. For chosen fields only: the field lies in its class, has at most the listed number of
  automorphisms, and is isomorphic to no other listed field. No completeness.

**Your answer:**

**7c.** When? Claude's suggestion: cost the three readings by estimates only, after step 2 of
question 6, and run nothing before reporting to you.

**Your answer:**

## 8. Anything else

**Your notes:**

## Draft reply to Claude for user approval

The choices below are proposed. Use this reply once I confirm it.

**2 and 3. Use one entry table with signed coefficients.** Give every completed pair a row in a
common table of `IsCompletePair` results. Preserve the existing prime-degree `IsCompleteList`
theorems as additional results. The main theorem should use the actual integer coefficients
from the LMFDB's `unram` and `eisen` columns. For example, the degree-one Eisenstein polynomial
in the unramified quartic entry is `x − 2`. The checker can continue to use its existing
representation where appropriate. Prove the connection to the signed statement wherever a
different representation is used. Report any source rows the generator cannot express or
verify as written.

**4. Prove completeness in the `(ν, φ)` presentation first and pilot the link to `coeffs`.**
Confirmed by the user. Use the unramified and Eisenstein polynomials for the intermediate
completeness result. Pilot the row-by-row link on `(n, p) = (4, 2)`: show in Lean that the
exact defining polynomial in the LMFDB's `coeffs` column gives a field ℚ₂-isomorphic to
the field from the same row's `(ν, φ)` entry. Aim to cover all 59 rows in the pilot. Report
the proof method, coverage, checking cost and any data worth retaining, such as row labels.
Extending this link across the dataset is a future goal.

**5a–d. Keep the stages as review checkpoints.** The recorded refactor status is READY FOR
REVIEW. GPT acceptance has not been established here. Leave `roadmap.md` and
`current-milestone.md` alone while that review is pending. Keep the agreed 1,058-pair enumeration
target intact, with the existing stages as checkpoints. The `(4, 2)` proof for 59 entries is
the first checkpoint. Its signed statement and table integration are IN PROGRESS. Once those
are Lean-checked, Claude should write a short GPT review note covering the theorem statement,
changed files, generator and checker connection, reported checks and axioms, and remaining
work. The user handles commits.

**6. Proposed order, subject to the existing review and scale-up gates.** Adapt the statement
and generator, and check the five existing pairs, including `(4, 2)`. Run the quartic
`coeffs` pilot and report it with the checkpoint for GPT review before scaling up. Next
prove the shared packed irreducibility and tame power tests. Report expected output sizes
and run times before bulk generation for the 1,027 `.` pairs and the three remaining A pairs
`(6, 2)`, `(6, 3)` and `(7, 7)`. The 1,034 total for `.` and A includes the four A pairs
already proved in some form. Freeze the checker before any long run. Ask before very large
files or long computations and check in before starting C or D.

**7a–c. Prioritize full D coverage via `native_decide`.** Confirmed by the user. Use whole
ramification classes `(e, f)` as units of proof where useful. A class proved complete using
the existing class mass formula can be reported as a partial result while other classes
remain open. Prefer class proofs that can be reused in the full-pair theorem. In the D
scale-up report, identify the proposed class split, estimated costs and trust assumptions
before starting D runs. Track which classes are complete and which remain open. The
enumeration stays IN PROGRESS until the full target is met.

**Indivisible-milestone rule.** G4–G6 and their completion criteria are fixed. Adding,
splitting, renaming, weakening or replacing a milestone requires my explicit approval.
Helper work and checkpoint reviews can span sessions within the goal. Partial work stays
IN PROGRESS. Claude implements and reports Lean checks. GPT reviews the proofs and roadmap
before COMPLETE. The user handles commits.
