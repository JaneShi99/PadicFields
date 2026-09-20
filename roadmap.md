### This is human written


### Part 1:
- non-isomorphism work
- partition values by ramification indices and residue field extensions
- within each partition, use Panayi's algorithm to prove pairwise non-isomorphism.
- To develop Panayi's algorithm, we need to branch by residue field at each branch, i.e. if we're looking at modulo p, then each branch is $\pi y$, $1+\pi y$, $\ldots$, $p-1+\pi y$. This makes it easier to expand out the branches, rather than expanding on factors.
- To do this, we need to define a recursive structure that resembles a tree, and prove 1. all of tree's children is false implies non-isomorphism and 2. certify the tree works.
- The information will be computed by sage and parsed into a JSON file.
- Here's a snippet:


We compared \(K=\mathbb Q_3(\sqrt{-3})\) (with defining polynomial $x^2+3$) and \(L=\mathbb Q_3(\sqrt{-6})\) (with defining polynomial $x^2+6$), both with \(e=2,f=1\).
Panayi tests whether \(x^2+6\) has a root in \(K\). With uniformizer \(\pi=\sqrt{-3}\):
- Reduce modulo \(\pi\): \(x^2\). Of residues \(0,1,2\), only \(0\) survives.
- Substitute \(x=\pi y\) and divide by \(\pi^2\), obtaining \(y^2-2\).
- Try \(y=0,1,2\) in \(\mathbb F_3\): none gives zero.
All branches fail, so \(x^2+6\) has no root in \(K\). Therefore the fields are non-isomorphic.

### Part 2:
- Mass formula (already included in this repo)
- computing automorphisms
- show satisfaction of Mass formula



The logic of part 1 and part 2 can be entirely separated. We 
can start with $x^2+3$ and $x^2+6$

Milestones for part 1:
- define p-adic field extensions using polynomials
- certify ramification degree and residue field degree
- prove non-equal ramification degrees and residue field degrees imply non-isomorphism
- define structures of panayi algorithm
- prove that the pair satisfy the structure
- prove that the tree has all False children imply no root
- prove that no root imply non-isomorphism

Milestones for part 2:
- 
- 
- 


Milestones for generalizing part 1 and part 2:
- use sage program to generalize part 1 and part 2 into more general inputs. Do it one at a time, and perform testing.
- then put the sage program together