### This is human written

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

Progress for our $p=3$, $n=2$ example: Part 1 for the ramified pair and
Part 2 for the totally ramified partition are reviewed and complete.
`Example11` proves that our two fields exhaust that partition. `Example12`
constructs the third field, and `Example13` certifies $(e,f)=(1,2)$
and non-isomorphism with both ramified fields. All three candidates are
now pairwise non-isomorphic. `Example14` completes Step 7a: every
quadratic extension with residue degree two is isomorphic to the third
field. **Current (Step 7b):** establish that the two partitions exhaust
all quadratic extensions and prove that our three fields are a complete
set of representatives. Step 8 then certifies the unramified contribution
and the full discriminant mass $5/6$. The active goal and natural-language
proof are in
[current-milestone.md](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/current-milestone.md).

- use a statement from imported mass formula, specifying its hypotheses, summation class, and weights. Check what is already proved in the repo and what assumptions we still need to establish.
- specialize the formula to our chosen example ($p=3$, $n=2$), including any required ramification or discriminant restrictions, and calculate the predicted total mass.
- identify the weight contributed by each candidate field and certify the invariants used in that weight, including membership in the class being counted.
- assuming the automorphism-group orders, write out the candidate fields' weighted sum and simplify it exactly; keep this calculation conditional until the orders are proved.
- then figure out automorphism-group orders. For $x^2+3$ and $x^2+6$, start by showing that identity and conjugation are the only $\mathbb Q_3$-automorphisms, so each group has order $2$. Check existing Lean results before proving anything new.
- substitute the proved orders into the sum and compare it with the predicted total mass. Use the theorem's full weights, not just reciprocal automorphism-group orders unless those are the prescribed weights.
- once the masses agree, combine this with Part 1's pairwise non-isomorphism, class membership, and positivity of the weights to conclude completeness in that class.

Milestones for generalizing part 1 and part 2:

- use sage program to generalize part 1 and part 2 into more general inputs. Do it one at a time, and perform testing.
- then put the sage program together

### Workflow: one milestone at a time

- For now, agree on each statement, assumptions, and proof outline in natural language. Start with the first Part 1 milestone.
- GPT drafts and Claude independently reviews, or vice versa. Keep one shared specification and resolve gaps before implementation.
- Later, after approval, one model implements one lemma and the other reviews it. Avoid simultaneous edits to the same files. Require Lean checking without `sorry` and check that the statement matches the intended mathematics before moving on.
