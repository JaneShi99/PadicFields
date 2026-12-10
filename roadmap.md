> **Outdated (note of 2026-12-10, added by Claude at the author's request).** This file is the
> earlier roadmap, paused since 2026-11-06. It says nothing of the enumeration libraries, where
> the work has been since November 2026. For the current state read `debrief.md`, then the
> docstrings of `Enumeration.lean` and `EnumerationNative.lean`.

### This is human written

### Status: paused (2026-11-06)

The user has paused the project and is not moving forward with the generalization. (Section
written by Claude at the user's request; the reasons are the user's.)

Reasons:

1. **A deterministic program that generates certificates for every $(n,p)$ is too ambitious.**
   The plan below ("use sage program to generalize part 1 and part 2") would need a generator
   that produces, for every grid point $(n,p)$, the candidate fields, their invariants, their
   automorphism counts and all Panayi trees, together with Lean proofs that each one is valid.
2. **One long certificate file per $(n,p)$ would be a massive amount of slop**, especially in the
   ramified cases, because the number of Panayi certificates grows quadratically in the number of
   fields that share the same invariants.

Supporting numbers at the time of pausing:

- Reusable library: 4,287 lines (`PadicFields/` 853 and `GeneralMassFormula/` 3,434), plus the
  external `MassFormula` dependency (8,606 lines).
- The single case $(p,n)=(3,2)$, the easiest nontrivial one (3 fields, 1 Panayi pair):
  `Cases/Q3Deg2/` is 1,435 lines, of which 913 are on the route to the final classification;
  `Certificate.lean` alone is 150 lines for one depth-2 Panayi tree, written by hand. The
  per-field invariants and weights cost about 210 lines per field.
- Panayi pairs (pairs of fields with equal $e$, $f$ and discriminant exponent $c$, from LMFDB):

  | $(p,n)$ | fields | Panayi pairs |
  | --- | --- | --- |
  | $(3,2)$ | 3 | 1 |
  | $(2,4)$ | 59 | 298 |
  | $(3,6)$ | 75 | 432 |
  | $(3,9)$ | 795 | 28,150 |
  | $(2,8)$ | 1,823 | 121,548 |
  | $(2,12)$ | 5,493 | 1,346,264 |

  At 30–150 lines per pair this is roughly 9k–45k lines for $(2,4)$ and millions of lines for
  $(2,8)$, before the per-field proofs, and the wildly ramified cases need deeper trees than
  degree 2.

Where the work stopped: the $\mathbb Q_3$ quadratic classification is proved from the general
mass formula through $5/6$ (`Q3Deg2.Completeness.existsUnique_algEquiv_of_mass`), with the
reusable libraries separated from the case library. The Sage generalization milestones at the
end of "Milestones for generalizing part 1 and part 2" were not started.

### Part 1 non-isomorphism work over $\mathbb Q_p$:

- partition candidate fields by ramification indices and residue field degrees $(e,f)$; a difference in either invariant implies non-isomorphism
- within each partition, use Panayi's algorithm to prove pairwise non-isomorphism.

- To develop Panayi's algorithm, we need to branch by residue field at each branch. Reduction is modulo $\pi$ in the target field, whose residue field is $\mathbb F_{p^f}$. Each branch is $x=a+\pi y$ for a residue representative $a$; when $f=1$, these are $\pi y$, $1+\pi y$, $\ldots$, $(p-1)+\pi y$. This makes it easier to expand out the branches, rather than expanding on factors.

- To do this, we need to define a finite recursive structure that resembles a tree, and certify that every integral root belongs to a branch, substitution and normalization preserve the root question, and rejected leaves have no integral root. Prove by induction that all of the tree's children being false implies no integral root at the parent. Non-isomorphism is a separate final deduction.

- The information will be computed by Sage and parsed into a JSON file: a finite certificate with residue representatives, substitutions, normalization powers, and leaf rejection evidence. Lean checks the certificate; approximate numerical output alone is insufficient.

- Here's a snippet:

We compared \(K=\mathbb Q_3(\sqrt{-3})\) (with defining polynomial $x^2+3$) and \(L=\mathbb Q_3(\sqrt{-6})\) (with defining polynomial $x^2+6$), both with \(e=2,f=1\).
Panayi tests whether \(x^2+6\) has a root in \(K\). Any root is integral because the polynomial is monic. With uniformizer \(\pi=\sqrt{-3}\):

- Reduce modulo \(\pi\): \(x^2\). Of residues \(0,1,2\), only \(0\) survives.
- Substitute \(x=\pi y\) and divide by \(\pi^2\), obtaining \(y^2-2\).
- Try \(y=0,1,2\) in \(\mathbb F_3\): none gives zero.

All branches fail, so \(x^2+6\) has no root in \(K\). An isomorphism $L\to K$ would supply such a root. Therefore the fields are non-isomorphic.

### Part 2:

- Mass formula (already included in this repo)
- computing automorphisms
- show satisfaction of Mass formula

The logic of part 1 and part 2 can be entirely separated. We 
can start with $x^2+3$ and $x^2+6$. Certify this finite example first; general algorithm termination can wait. Any final completeness argument combines the mass calculation with Part 1's distinctness and membership in the class being counted.

Milestones for part 1:

- define p-adic field extensions using polynomials, starting with Eisenstein irreducibility for the two defining polynomials
- certify ramification degree and residue field degree
- prove that non-equal ramification degrees or non-equal residue field degrees imply non-isomorphism
- define structures of panayi algorithm
- prove that the pair satisfy the structure
- prove that the tree having all False children implies no integral root, and use this soundness theorem for the example
- justify integrality of candidate roots and prove that no root implies non-isomorphism

Milestones for part 2:

Progress for our $p=3$, $n=2$ example: the existing quadratic classification,
the general mass formula, and the three certified weights summing to $5/6$
are reviewed and complete (G1–G6, accepted through 2026-10-07).
`Example15.existsUnique_algEquiv` proves the classification using the
ramified mass argument and unramified uniqueness. G6 uses that classification
to compare the weights with the general formula; it does not derive the
classification from the full $5/6$ mass.

**Current: the existing Part 2 completeness requirement below.** Prove the
reusable implication from matching mass to completeness, then apply it to our
three fields using $5/6$, without assuming their earlier classification.
This remains pending before Sage automation. G4–G6 retain their accepted scope;
the goal and natural-language proof are in the current handoff in
[current-milestone.md](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/current-milestone.md).

- use a statement from imported mass formula, specifying its hypotheses, summation class, and weights. Check what is already proved in the repo and what assumptions we still need to establish.
- specialize the formula to our chosen example ($p=3$, $n=2$), including any required ramification or discriminant restrictions, and calculate the predicted total mass.
- identify the weight contributed by each candidate field and certify the invariants used in that weight, including membership in the class being counted.
- assuming the automorphism-group orders, write out the candidate fields' weighted sum and simplify it exactly; keep this calculation conditional until the orders are proved.
- then figure out automorphism-group orders. For $x^2+3$ and $x^2+6$, start by showing that identity and conjugation are the only $\mathbb Q_3$-automorphisms, so each group has order $2$. Check existing Lean results before proving anything new.
- substitute the proved orders into the sum and compare it with the predicted total mass. Use the theorem's full weights, not just reciprocal automorphism-group orders unless those are the prescribed weights.
- once the masses agree, combine this with Part 1's pairwise non-isomorphism, class membership, and positivity of the weights to conclude completeness in that class. **CURRENT — pending for the full three-field list via $5/6$:** the completeness implication and its application are one goal; the candidate list must not already be assumed complete.

Milestones for generalizing part 1 and part 2:

- first prove the general mass formula once: for a local field K with residue size q, the discriminant mass over K-isomorphism classes in an $(e,f)$ partition is $1/(f q^{f(e-1)})$. Prove the unramified-base reduction and the counting factor within this theorem; future certificates remain over K, with no per-certificate Frobenius-twist lists.
- order (revised 2026-10-01): the embedding count (G1) first, then immediately a feasibility spike (G2a) on the local-field structure of a finite extension of a local field, which is the dominant risk — Tau Ceti appears to have it (PRs #7058, #5491; verify merge state and Mathlib pin against our v4.34.0); the alternatives are porting those files or refactoring MassFormula to a complete-DVR base. Only then: ef = degree in general, the unramified tower K_f, compatibility of the two structures on K_f, the general discriminant characterization (discIdeal = discriminant of an integral basis, also useful for d-certificates), discriminant scaling, and the reduction to imported Serre. Keep one bounded step current at a time; the step table is in current-milestone.md. This work lives in the separate library `GeneralMassFormula/` (one file per step, see its README), not in the `PadicFields/exampleN.lean` chain.
- test the general theorem on our three quadratic fields over $\mathbb Q_3$: the partition targets are $1/3$ and $1/2$, and the candidate weights are $1/6$, $1/6$, and $1/2$.
- use sage program to generalize part 1 and part 2 into more general inputs. Do it one at a time, and perform testing.
- then put the sage program together

### Workflow: one milestone at a time

- G4–G6 may not be added to, split, renamed, weakened, or replaced without the user's explicit approval. Helper lemmas and multiple sessions remain within the current milestone; partial work stays IN PROGRESS. Every handoff repeats this rule.
- GPT prepares the current goal, assumptions, natural-language proof, and useful references. Claude chooses the Lean implementation.
- Claude implements one current step and reports its Lean-check result. The user brings the result back to GPT for review.
- GPT checks the proof and roadmap diff against the fixed targets; unauthorized subdivisions or weakened targets must be corrected before acceptance. Only after the full milestone is accepted does the next existing milestone become current. Require reported Lean checking without `sorry` or added axioms before moving on.
