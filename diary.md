#### Sept 19

- had some difficulty using massformula library because it was based on mathlib v32 whereas this mathlib is v34
- but got GPT to figure out all the changes of the variable names/theorem names and applied the differences
- also wrote notes on it


#### Sept 20

- Started roadmap, which focuses on implementing small changes at times.
- example1, example2 are very long files. 

- design choice: should we partition by $(e,f)$ then Panayi? Or do pairwise comparison with Panayi's right off the bat?

- We will partition fields by \((e,f)\) and use Panayi’s algorithm only within each partition. The theorem that differing invariants imply non-isomorphism is a one-time cost that reduces pairwise comparisons and certificates. Comparing every pair would avoid explicit invariant calculations for this step, but would still require certified field constructions and residue branching. To reduce field-specific proof code, we will prioritize reusable general lemmas and small certificates for each example.

- 