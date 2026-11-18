#### Sept 19

- had some difficulty using massformula library because it was based on mathlib v32 whereas this mathlib is v34
- but got GPT to figure out all the changes of the variable names/theorem names and applied the differences
- also wrote notes on it


#### Sept 20

- Started roadmap, which focuses on implementing small changes at times.
- example1, example2 are very long files. 

- design choice: should we partition by $(e,f)$ then Panayi? Or do pairwise comparison with Panayi's right off the bat?

- We will partition fields by \((e,f)\) and use Panayi’s algorithm only within each partition. The theorem that differing invariants imply non-isomorphism is a one-time cost that reduces pairwise comparisons and certificates. Comparing every pair would avoid explicit invariant calculations for this step, but would still require certified field constructions and residue branching. To reduce field-specific proof code, we will prioritize reusable general lemmas and small certificates for each example.

#### Sept 22
- My Fable ran out, so example 5 and example 6 were both written by Opus.
It would be valuable to ask 



#### Sept 22
- Meeting with David:
- Who would find this project useful? - formalizing completeness statements in the LMFDB. For example, nobody has looked at those fields. So it serves as a way to know for sure these are all representatives of n-dimensional field extensions of Q_p.
- The real bottleneck is those wildly ramified ones. The smaller wildly ramified ones are ok - but the really large ones contains thousands of fields. So the pairwise panayi will be the bottleneck. It will be O(n^2)
- (Idea:) is there a way to pre-compute some data per Panayi tree and then reuse that data and speed up the pairwise computation? (This is worth exploring)
- Another idea to speed up Panayi: use derivative/Hensel lifting, explicitly? 
- Certifying factorization is correct, this saves all the branching. i.e. when the residue field is big, this saves the many residue field branches.
- Factoring: if we can certify the factoring of the polynomials, it would just come down to certifying the factorization is correct. So it reduces to the irreducibility checks. For example, check out `rabin's irreudcibility test over finite field`
- For a peace of mind, to check whether my opus did good quality coding, use Chris's mathlib quality check.
- For now it's fine, but in the future, it would be useful to formalize David's ANTS paper, so it would take linear time. 


#### Sept 29
We considered two options: **(1)** prove the general mass formula once, then certify each \((e,f)\) partition over \(\mathbb Q_p\); or **(2)** apply the totally ramified formula over each unramified base \(K_f\), carrying Frobenius-twist bookkeeping in the certificates. In this case the total mass would be 1. We only deal with the totally ramified sum.

We chose **Option 1** because LMFDB lists \(\mathbb Q_p\)-isomorphism classes. It puts the relative-to-absolute counting argument into one reusable theorem, leaving certificates to verify candidate invariants, pairwise non-isomorphism, and a mass equality. This requires more initial formalization but makes automation simpler and more uniform.

### Oct 20th
- instead of O(n^2) Panayi's algorithm, maybe we could do O(n) or have some symbolic stuff going on... So this precomputes some aspects of the Panayi tree?



### David also suggested something else

This was his original response:

1. Formalize the proof of a mass formula (I think there are links in our Lucant paper).
2. Now you need to either formalize our ANTS paper (showing that if two fields have different chosen defining polynomials then they are not isomorphic) or formalize other invariants and then do pairwise isomorphism tests using Panayi's algorithm (this might be easier to formalize, but won't scale as well for p=2, n=16).

https://antsmath.org/ANTSXVII/papers/antsxvii-guardia-i-rubies_jones_keating_pauli_roberts_roe-paper.pdf