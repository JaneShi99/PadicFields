# General mass formula — G1–G6 complete; current goal: completeness from mass (READY FOR REVIEW)

## Fixed roadmap contract — user instruction (2026-10-02)

- G4, G5, and G6 are fixed. Neither Claude nor GPT may add, split, rename, weaken, or
  replace these milestones without the user's explicit approval. This contract may not be
  relaxed by an agent; a blocker or an agent's recommendation is not approval.
- Helper lemmas, files, internal task lists, and multiple coding sessions are allowed within
  the current milestone. They do not become new roadmap milestones or substitute endpoints.
- Preserve each final theorem's assumptions and summation class. Do not replace its proof
  with an unproved hypothesis or move unfinished obligations into another milestone.
- Partial work stays **IN PROGRESS**. Use **READY FOR REVIEW** only when the entire target
  is implemented and Lean checking is reported clean; use **COMPLETE** only after review
  accepts the full target. A session ending or a helper theorem compiling is not completion.
- Report blockers with what is proved, what remains, and the precise obstacle. Keep the
  original milestone and continue useful work within it; request a scope change only if needed.
- Every Claude handoff must repeat that the current milestone is indivisible. GPT reviews
  both the proof and the roadmap diff against these fixed endpoints. Unauthorized subdivisions
  or weakened targets must be corrected before acceptance.

The existing goals and hypotheses below remain binding. Completion requires:

- **G4:** transport Serre's formula, including the stated field correspondence and invariant
  transport, and prove the embedded partition sum
  \(\sum_{E\subseteq K^{\mathrm{sep}},\,(e(E/K),f(E/K))=(e,f)} q^{-d(E/K)}
  = e/q^{f(e-1)}\), over finite subextensions.
- **G5:** regroup into K-isomorphism classes and prove the partition mass
  \(1/(f q^{f(e-1)})\) and its degree-n sum \(\sum_{f\mid n}1/(f q^{n-f})\).
- **G6:** specialize the general theorem to the three quadratic fields over Q₃, with certified
  weights 1/6, 1/6, 1/2, partition totals 1/3 and 1/2, and total 5/6.

## Overall goal

For a nonarchimedean local field K with residue field of size q, and positive
integers e and f, prove

\[
\sum_{[E/K]\,:\,(e(E/K),f(E/K))=(e,f)}
\frac{1}{w_K(E)q^{d_K(E)}}
=\frac{1}{f\,q^{f(e-1)}}.
\]

The sum is over K-isomorphism classes of finite separable **field** extensions.
Here w is the number of K-automorphisms and d is the discriminant exponent.
Equivalently, sum over any complete set of representatives in a fixed
separable closure. For degree n > 0, summing the partitions gives

\[
M_K(n)=\sum_{f\mid n}\frac{1}{f\,q^{n-f}}.
\]

This is the agreed design: prove the reduction once, then certify each
(e,f) partition over K. Candidate certificates will not carry individual
Frobenius-twist lists. The embedded-field counting argument below accounts
for the same factor 1/f as the Frobenius-orbit argument.

The existing quadratic classification, general theorem, and quadratic mass test
are complete. G6 also certifies d(U′) = 0 and w(U′) = 2. Its representative-set
proof uses `Example15.existsUnique_algEquiv`, so its mass comparison does not
establish completeness from the full 5/6 mass. That implication is the outstanding
Part 2 requirement of `roadmap.md`, recorded as the current handoff below.

## Current handoff — completeness from matching mass (existing roadmap goal)

**Status: READY FOR REVIEW (Claude, 2026-10-07).** G1–G6 are accepted as written. The final Part 2
bullet of [roadmap.md](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/roadmap.md)
already requires matching mass, membership, distinctness, and positive weights
to imply completeness. This handoff records that unfinished requirement; it does
not reopen or subdivide G4–G6. Sage automation follows this goal.

### Implementation — READY FOR REVIEW (Claude, 2026-10-07)

The completeness implication and its `5/6` application are one indivisible goal; no
replacement or subsidiary roadmap milestones were created.

**Deliverable** [Completeness.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/Completeness.lean).

- **The criterion** (section "The criterion", for a local field `K`):
  - `mem_of_sum_eq_tsum`: in `ℝ≥0∞`, if every term of a family is positive, the total is finite,
    and a finite subfamily already has the total as its sum, then the subfamily is the whole
    family (a missing term would make a finite subsum exceed the total:
    `ENNReal.sum_le_tsum`, `ENNReal.add_le_add_iff_right`). No finiteness of the family is
    assumed.
  - `weight_pos`: `0 < 1 / (w E · q^{d E})` for every subextension (the denominator is a finite
    natural number; no finite-dimensionality is needed); `weight_eq_of_algEquiv`: the weight is
    a `K`-isomorphism invariant (G5's `w_eq_of_algEquiv`, G3a's `d_eq_of_algEquiv`).
  - **`existsUnique_of_sum_eq_tsum`**: for a class `S` with a set `R` of representatives
    (`∀ E ∈ S, ∃! M, M ∈ R ∧ Nonempty (E ≃ₐ[K] M)`) of total mass `T ≠ ⊤`, and a finite set
    `C ⊆ S` of pairwise non-isomorphic candidates whose weights sum to `T`: every `E ∈ S` is
    `K`-isomorphic to exactly one member of `C`. Proof: the candidates map injectively into `R`
    (pairwise non-isomorphism), preserving weights, so the image has mass `T` and is all of `R`
    by `mem_of_sum_eq_tsum`; uniqueness is pairwise non-isomorphism.
  - With the masses of G5: `existsUnique_of_sum_eq_degree` (degree `n`, mass
    `∑_{f ∣ n} 1 / (f q^{n − f})`) and `existsUnique_of_sum_eq_partition` (the `(e, f)`
    partition, mass `1 / (f q^{f (e − 1)})`), the representative set being chosen independently
    of the candidates (`exists_representativeSet` for any class closed under isomorphism, hence
    `exists_isDegreeRepresentativeSet`; G5's `exists_isPartitionRepresentativeSet`); the mass is
    finite since `f ≠ 0` and `q ≠ 0`.
- **The application** (namespace `GeneralMassFormula.QuadraticTest`): `K', L', U'` are quadratic
  (`finrank_eq_two`: Examples 2 and 12) and pairwise non-isomorphic (`eq_of_nonempty_algEquiv`:
  Part 1's `Example7.isEmpty_algEquiv_K'_L'`/`L'_K'` by Panayi's algorithm, and `Example13`'s
  ramification-index arguments for `U'`); their certified weights equal the degree-`2` mass
  (`sum_discWeight_eq_sum_divisors`: G6's `sum_discWeight = 5/6` and `sum_divisors_two = 5/6`,
  with `q ℚ₃ = 3`). Hence
  **`existsUnique_algEquiv_of_mass (E) (hE : finrank ℚ₃ E = 2) : ∃! F, F ∈ {K', L', U'} ∧
  Nonempty (E ≃ₐ[ℚ₃] F)`**, the classification of the quadratic extensions of `ℚ₃` from the
  mass `5/6`, in the same form as `Example15.existsUnique_algEquiv`. Also the partition
  versions: `existsUnique_algEquiv_of_mass_ramified` (`{K', L'}` from `1/6 + 1/6 = 1/3`) and
  `existsUnique_algEquiv_of_mass_unramified` (`{U'}` from `1/2`).

**Proof dependence** (audited mechanically; script `scripts/DependencyAudit.lean`, result
`scripts/dependency-audit.md`, run with `lake env lean scripts/DependencyAudit.lean` after
`lake build`). The walk follows every constant reachable from the statement and the proof of a
theorem, transitively through theorem proofs, definitions, instances and auxiliary lemmas
(about 56,000 constants for `existsUnique_algEquiv_of_mass`); no constant without a readable
body was met, other than axioms.

- *Forbidden, none reachable* from `existsUnique_algEquiv_of_mass`, its two partition versions,
  and the general criteria: `Example15.existsUnique_algEquiv`, `Example14.nonempty_algEquiv_U'`,
  `Example11.sigma_eq`, and G6's `isDegreeRepresentativeSet`,
  `isPartitionRepresentativeSet_*`, `tsum_degree_two`, `tsum_ramified`, `tsum_unramified`,
  `sum_discWeight_eq_tsum`, `sum_discWeight_ramified_eq_tsum`. No constant of `Example11` is
  reachable.
- *Permitted general lemmas that are reachable* (through the degree formula
  `ramificationIdx_mul_inertiaDeg` of `DegreeFormula.lean` and G5's mass theorems):
  `Example14.isPrecomplete_of_basis`, `Example14.mem_smul_top_iff_of_basis`, the
  `Finite (𝒪[ℚ₃] ⧸ 𝓂[ℚ₃])` instance of Example 14, and `Example15.isLocalRing_of_isIdempotentElem`,
  `isLocalRing_of_quotient`, `eq_zero_or_eq_one_of_isIdempotentElem`, `isUnit_of_isUnit_mk` —
  the base-independent completeness and locality lemmas behind `IsLocalRing (B E)`.
- What is used from G6: `sum_discWeight` (through `d_U'`, `w_U'`, `discWeight_U'`, `K'_ne_U'`,
  `L'_ne_U'`), `sum_divisors_two`, `K'_mem_partition`, `L'_mem_partition`, `U'_mem_partition`;
  from Example 10: `sum_discWeight`, `discWeight_K'`, `discWeight_L'`, `K'_ne_L'`.

An earlier version of this note claimed that no constant of Examples 14 and 15 was used; that
was wrong. The first audit read bodies with `ConstantInfo.value?`, which in Lean v4.34 returns
`none` for theorems, so it followed statements and definitions only and missed every dependency
that goes through a proof. The corrected walk reads theorem proofs.

Lean check: `lake build` passes with no `sorry`; `#print axioms` on every declaration of the
file shows only `propext`, `Classical.choice`, `Quot.sound`.

### Goal

For a local field K, let C be a finite set of finite separable extensions in the
class being counted (a fixed positive degree n, or a fixed positive (e,f) partition).
Write m(E) = 1/(w_K(E) q^{d_K(E)}). If the candidates are pairwise non-isomorphic
and their certified weights sum to the expected mass T, prove that every extension
in the class is K-isomorphic to exactly one member of C. T is supplied by G5:
\(\sum_{f\mid n}1/(f q^{n-f})\) for degree n, or \(1/(f q^{f(e-1)})\) for a partition.
Candidate completeness is a conclusion, not a hypothesis.

Apply this criterion to C = {K′, L′, U′}: the certified weights sum to 5/6, so every
quadratic subextension of the separable closure of Q₃ is isomorphic to exactly one
of them. The reusable implication and this application form one indivisible goal.

### Natural-language proof

1. Choose a complete set R of representatives of the counted isomorphism classes,
   independently of C. The general mass theorem gives total mass T over R, with T finite.
2. Match each candidate to its representative in R. Pairwise non-isomorphism makes
   this map injective, and invariance of w and d preserves weights. Its finite image
   therefore has mass T.
3. A missing class would have a representative r outside that image. Its weight is
   strictly positive: w(r) is a positive finite automorphism count, q > 1, and d(r)
   is a natural number. Adding r gives a finite subsum strictly greater than T,
   contradicting that the full sum over R is T. This needs no finiteness assumption
   on the whole set of classes.
4. Thus C is complete; pairwise non-isomorphism gives uniqueness. For Q₃, use the
   already certified candidate sum 1/6 + 1/6 + 1/2 and the independently specialized
   degree-2 target 1/3 + 1/2 = 5/6.

### Proof boundary and useful references

The new completeness proof must not depend on `Example15.existsUnique_algEquiv`,
`Example14.nonempty_algEquiv_U'`, `Example11.sigma_eq`, or G6's representative-set
and mass-total lemmas that use that classification. In particular,
`QuadraticTest.tsum_degree_two` already assumes the list is complete through
`isDegreeRepresentativeSet`; it cannot establish that completeness. Reusing the
proved general mass formula, including its general unramified-field theory, is
intended. This concerns theorem dependencies, not merely importing a file.

- `GeneralMassFormula/Partition.lean`: representative-set definitions, existence
  for partition representatives, invariance of w, and both G5 mass formulas.
  Representatives for the degree-n class can likewise be chosen independently of C.
- `GeneralMassFormula/EmbeddingCount.lean`: positive finite automorphism counts;
  `GeneralMassFormula/Discriminant.lean`: invariance of d under K-isomorphism.
- `GeneralMassFormula/QuadraticTest.lean`: the independent candidate calculation
  `sum_discWeight`, the arithmetic target `sum_divisors_two`, and the certified
  unramified invariants. Earlier examples supply candidate degrees and pairwise
  non-isomorphism.

Completion requires the reusable implication and the quadratic classification via
5/6 with the stated proof dependence. Lean organization and proof choices are left
to Claude. The existing embedded-field setting suffices; an abstract-extension
wrapper and Sage work are outside this current goal.

## Steps and status

G1 is COMPLETE (accepted 2026-10-01, `GeneralMassFormula/EmbeddingCount.lean`); G2a, G2b and G2d are COMPLETE (accepted 2026-10-01); G2c is COMPLETE (accepted 2026-10-01, `GeneralMassFormula/Unramified.lean`); G2e is COMPLETE (accepted 2026-10-02, `GeneralMassFormula/Tower.lean`); G3a is COMPLETE (accepted 2026-10-02, `GeneralMassFormula/Discriminant.lean`); G3b is COMPLETE (accepted 2026-10-02, `GeneralMassFormula/DiscriminantTower.lean` and `DiscriminantScaling.lean`); G4 is COMPLETE (accepted 2026-10-06, `GeneralMassFormula/Transport.lean`); G5 is COMPLETE (accepted 2026-10-07, `GeneralMassFormula/Partition.lean`); G6 is COMPLETE (accepted 2026-10-07, `GeneralMassFormula/QuadraticTest.lean`). The ordering below follows the risk assessment of
2026-10-01 (see "Revised ordering and risk notes"): the one item that can
sink the approach — a local-field structure on the unramified base K_f —
is spiked immediately after G1 instead of being left inside G2.

| Step | Status | Goal |
| --- | --- | --- |
| G1 | COMPLETE | Count the embedded copies of any finite separable extension: number of copies times number of automorphisms equals degree. |
| G2a | COMPLETE | Feasibility spike: a local-field structure (`ValuativeRel`, `UniformSpace`, `IsNonarchimedeanLocalField`) on a finite extension of a local field, so that imported Serre can be applied over K_f. Decide between adopting Tau Ceti, porting its files, or refactoring MassFormula to a complete-DVR base. Deliverable: a decision note plus a proof of concept on one extension (e.g. U′/Q₃). |
| G2b | COMPLETE | ef = [E : K] for any finite E over any local field K: generalize the Q₃-specific instances of example14/15 (the locality and idempotent lemmas are already base-independent). |
| G2c | COMPLETE | The unique embedded unramified field K_f of degree f; every E with residue degree f contains it (`unramifiedField_le`), and it is unique (`eq_unramifiedField`). The relative statement “E is totally ramified over K_f, and conversely” needs the local-field tower K ⊆ K_f ⊆ E and is split off as G2e (see the G2c note). |
| G2d | COMPLETE | Compatibility of the two structures on K_f: 𝒪[K_f] = integers K_f, 𝓂[K_f], q(K_f) = q^f. Depends on G2a. Done before G2c (see the G2d note): G2c's Hensel arguments want Mathlib's local-field structure on the integers of E, which this step provides. |
| G2e | COMPLETE | Towers: for K_f ≤ E, the spectral structure on E extends that of K_f (`ValuativeExtension K_f E` by uniqueness), the algebra tower 𝒪[K] → 𝒪[K_f] → 𝒪[E], and `f(E/K) = f(K_f/K) · f(E/K_f)` (Mathlib's `Ideal.inertiaDeg_tower`); hence f(E/K) = f ⟺ E/K_f is totally ramified; under these equivalent conditions, [E : K_f] = e(E/K). |
| G3a | COMPLETE | General discriminant: discIdeal L is generated by the discriminant of any 𝒪[K]-basis of integers L (all finite L, not only totally ramified), and is invariant under K-isomorphism. Reusable for d-certificates. |
| G3b | COMPLETE | Scaling: d(E/K) = f d(E/K_f) via the tower formula and v_K ∘ N_{K_f/K} = f v_{K_f} for unramified K_f/K. |
| G4 | COMPLETE | Transport the embedded-field version of Serre over K_f to the (e,f) partition over K, including the correspondence between the ambient separable closures and invariance of c, d, w. Depends on G2a–G2e. |
| G5 | COMPLETE | Regroup embedded fields into K-isomorphism classes via G1 and deduce the partition formula and its degree-n sum. |
| G6 | COMPLETE | Specialize to Q₃, n = 2: w(U′) = 2 is `Example9.natCard_algEquiv_eq_two`; d(U′) = 0 follows directly from the definition since discIdeal U′ contains the unit −4; recover 1/6 + 1/6 + 1/2 = 5/6. |

## G6 — COMPLETE: the test on the quadratic extensions of `ℚ₃` (Claude, accepted 2026-10-07)

G6 is indivisible; no replacement or subsidiary roadmap milestones were created.

**Deliverable** [QuadraticTest.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/QuadraticTest.lean)
(namespace `GeneralMassFormula.QuadraticTest`), on the three fields `K' = ℚ₃(√−3)`,
`L' = ℚ₃(√−6)`, `U' = ℚ₃(√−1)` of `PadicFields` (Examples 2 and 12).

- **Certified invariants.** `K'`, `L'`: `e = 2, f = 1` (Example 2), `d = 1` (Example 8),
  `w = 2` (Example 9), weights `1/6` (`Example10.discWeight_K'`, `discWeight_L'`). `U'`:
  `e = 1, f = 2` (Example 13); new here, `w_U' : w U' = 2` (`Example9.natCard_algEquiv_eq_two`)
  and **`d_U' : d U' = 0`**: by G3a `discIdeal U'` is generated by the discriminant of an integral
  basis, which is a unit by G3b's `isUnit_discr_of_isMaximal_map` because `𝓂 B` is maximal
  (`Example13.isMaximal_I`); so `discIdeal U' = ⊤` (`discIdeal_U'`) and the multiplicity is `0`.
  Hence the weight `discWeight_U' : 1 / (w U' · 3^{d U'}) = 1/2`.
- **Membership and representatives.** `K', L' ∈ partition ℚ₃ 2 1`, `U' ∈ partition ℚ₃ 1 2`;
  `isDegreeRepresentativeSet : IsDegreeRepresentativeSet ℚ₃ 2 {K', L', U'}` (this is
  `Example15.existsUnique_algEquiv`); `isPartitionRepresentativeSet_ramified` for `{K', L'}` and
  the `(2, 1)` partition and `isPartitionRepresentativeSet_unramified` for `{U'}` and the
  `(1, 2)` partition (a quadratic extension is isomorphic to exactly one of the three, and the
  residue degree, a `ℚ₃`-isomorphism invariant, excludes the wrong partition).
- **Partition totals from the general theorem (G5).** `tsum_ramified : ∑' M : {K', L'},
  1 / (w M · q^{d M}) = 1/3` and `tsum_unramified : ∑' M : {U'}, … = 1/2`, with `q ℚ₃ = 3`
  (`Example8.q_eq`); these match the certified weights `1/6 + 1/6` (`Example10.sum_discWeight`,
  `sum_discWeight_ramified_eq_tsum`) and `1/2` (`discWeight_U'`).
- **Total `5/6`.** From the general theorem: **`tsum_degree_two : ∑' M : {K', L', U'},
  1 / (w M · q^{d M}) = 5/6`**, the degree-2 sum `∑_{f ∣ 2} 1 / (f · 3^{2 − f}) = 1/3 + 1/2`
  (`sum_divisors_two`). From the certified weights: **`sum_discWeight : ∑ E ∈ {K', L', U'},
  1 / (w E · 3^{d E}) = 1/6 + 1/6 + 1/2 = 5/6`**. And the two are the same sum
  (`sum_discWeight_eq_tsum`), so the general theorem is confirmed on the quadratic
  extensions of `ℚ₃`.

Lean check: `lake build` passes with no `sorry`; `#print axioms` on every declaration of the
file shows only `propext`, `Classical.choice`, `Quot.sound`.

G1–G6 are implemented and accepted. The broader roadmap still requires completeness
from matching mass; see the current handoff above.

## G5 — COMPLETE: the partition mass over `K`-isomorphism classes and the degree-`n` sum (Claude, accepted 2026-10-07)

G5 is indivisible; no replacement or subsidiary roadmap milestones were created.

**Deliverable** [Partition.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/Partition.lean),
for a nonarchimedean local field `K`, in `ℝ≥0∞` as in `MassFormula`.

- **Invariance.** The `(e, f)` partition is closed under `K`-isomorphism
  (`mem_partition_of_algEquiv`: the degree and, by `PadicFields.Example3.inertiaDeg_eq`, the
  residue degree are invariants), so the class of a member lies in the partition
  (`isoClass_subset_partition`); `w` is invariant (`w_eq_of_algEquiv`), `d` is (G3a).
- **Representatives.** `IsPartitionRepresentativeSet K e f R` (`R ⊆ partition K e f` and every
  member of the partition is `K`-isomorphic to exactly one element of `R`) and
  `IsDegreeRepresentativeSet K n R` (the same for all extensions of degree `n`), modelled on
  `MassFormula.IsRepresentativeSet`; summing over such an `R` is summing over the
  `K`-isomorphism classes, as in the overall goal. Such sets exist
  (`exists_isPartitionRepresentativeSet`: one representative per class, through the quotient by
  `K`-isomorphism).
- **The partition mass.** For `0 < e`, `f ≠ 0` and any such `R`:
  **`tsum_one_div_w_mul_q_pow_d : ∑' M : R, 1 / (w M · q^{d M}) = 1 / (f · q^{f (e − 1)})`**.
  Proof as in `MassFormula/Second.lean`: the embedded sum `∑_{E ∈ partition} 1 / q^{d E} =
  e / q^{f(e−1)}` of G4 (`tsum_partition'`) is regrouped along the fibers of the map sending a
  member of the partition to its representative (`ENNReal.tsum_fiberwise`); the fiber over `M`
  is the isomorphism class of `M`, finite (G1's `isoClass_finite`) of cardinality
  `e f / w M` (G1's `ncard_isoClass_mul_w`), on which `d` is constant (`d_eq_of_algEquiv`); so
  the fiber contributes `(e f / w M) · (1 / q^{d M})`, and cancelling `e f` gives the claim.
- **The degree-`n` sum.** For `0 < n` and any set `R` of representatives of the classes of
  degree `n`: **`tsum_one_div_w_mul_q_pow_d_degree : ∑' M : R, 1 / (w M · q^{d M}) =
  ∑ f ∈ n.divisors, 1 / (f · q^{n − f})`**. The residue degree of a representative divides `n`
  (G2b's `ramificationIdx_mul_inertiaDeg`); the representatives of residue degree `f` form a
  set of representatives of the `(n / f, f)` partition (`isPartitionRepresentativeSet_sep`);
  the sum over `R` is the sum of the sums over these fibers (`ENNReal.tsum_fiberwise`, then
  `tsum_eq_sum` since the fibers over non-divisors are empty), and `f (n / f − 1) = n − f`.

Lean check: `lake build` passes with no `sorry`; `#print axioms` on every declaration of the
file shows only `propext`, `Classical.choice`, `Quot.sound`.

Remaining for G6 (unchanged): specialize to `ℚ₃`, `n = 2`: the three fields `K′, L′, U′` are a
set of representatives of the degree-2 classes (`Example15.existsUnique_algEquiv`), with
`w = 2, 2, 2` and `d = 1, 1, 0` certified, so the partition totals are `1/3` (for `(2, 1)`) and
`1/2` (for `(1, 2)`) and the degree-2 sum is `1/(1 · 3) + 1/(2 · 1) = 5/6`.

## G4 — COMPLETE: Serre over `K_f`, transported to the `(e, f)` partition (Claude, accepted 2026-10-06)

**Deliverable** [Transport.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/Transport.lean).
Throughout, `K_f = unramifiedField K f` with any compatible local-field structure
(`[ValuativeRel K_f] [UniformSpace K_f] [IsUniformAddGroup K_f] [IsNonarchimedeanLocalField K_f]
[ValuativeExtension K K_f]`); the final statement `tsum_partition'` carries no such hypothesis
(the spectral structure of G2a is built in).

- **Transport of the invariants along an isomorphism** (section `AlgEquivTransport`, for a local
  field `L`, a finite separable `E'` with compatible structure, and `ψ : E' ≃ₐ[L] M` onto a
  subextension `M` of `SeparableClosure L`): `integerEquivOfAlgEquiv ψ : 𝒪[E'] ≃ₐ[𝒪[L]] integers M`
  (G2d's `integerEquivIntegralClosure` composed with the image of the integral closure), hence
  `d_of_algEquiv : d M = relD L E'` (through G3a/G3b), `inertiaDeg_maximalIdealAbove_of_algEquiv :
  (maximalIdealAbove M).inertiaDeg 𝒪[L] = 𝓂[E'].inertiaDeg 𝒪[L]`, and the purely algebraic
  `finrank_of_algEquiv`, `w_of_algEquiv : w M = Nat.card (E' ≃ₐ[L] E')`,
  `finiteDimensional_of_algEquiv`.
- **The correspondence between the separable closures** (section `Correspondence`):
  `SeparableClosure K` is a separable closure of `K_f` (`isSepClosure_unramifiedField`), so
  Mathlib's `IsSepClosure.equiv` gives `sepClosureEquiv K f : SeparableClosure K ≃ₐ[K_f]
  SeparableClosure K_f`. For `h : K_f ≤ E`, `transport f h := (E.extendScalars h).map
  (sepClosureEquiv K f)` is a subextension of `SeparableClosure K_f`, with inverse `transportInv`
  (`transportInv_transport`, `transport_transportInv`, `unramifiedField_le_transportInv`), and
  `transportAlgEquiv f h : E ≃ₐ[K_f] transport f h` for the structure of `E` over `K_f` given by
  the inclusion (`inclusionAlgebra h`, as in G2e).
- **The invariants of the transport** (section `Invariants`): `finrank_transport : f · [transport :
  K_f] = [E : K]`, `w_transport : w (transport f h) = Nat.card (E ≃ₐ[K_f] E)`,
  `d_transport : d (transport f h) = relDUnramified f E h` and hence
  **`d_eq_mul_d_transport : d E = f · d (transport f h)`** (G3b), `inertiaDeg_transport` (the
  residue degree of the transport over `K_f` is `relInertiaDeg h`) and hence
  **`isTotallyRamified_transport_iff : IsTotallyRamified (transport f h) ↔ f(E/K) = f`** (G2e).
- **The partition and the transported mass formula** (section `Partition`):
  `partition K e f := {E | [E : K] = e f ∧ f(E/K) = f}`; its members contain `K_f` (G2c's
  `unramifiedField_le`); `transport_mem_sigma_iff : transport f h ∈ sigma K_f e ↔ E ∈ partition K
  e f`; **`partitionEquiv : partition K e f ≃ sigma K_f e`**; the exponent identity
  `d_eq_add_mul_c_transport : d E = f (e − 1) + f c(transport)` (from `d = f d(transport)` and
  `c = d + 1 − e` with `e − 1 ≤ d` by Serre's `sub_one_le_d` over `K_f`); and
  **`tsum_partition : ∑' E : partition K e f, 1 / q^{d E} = e / q^{f (e − 1)}`** in `ℝ≥0∞`, from
  MassFormula's `tsum_one_div_q_pow_c` over `K_f` reindexed by `partitionEquiv`, with
  `q(K_f) = q^f` (G2d's `q_eq_pow`). `tsum_partition'` is the same with no hypothesis on `K_f`.

This is the embedded-field form of the `(e, f)` mass formula over `K`. Remaining for G5: regroup
`partition K e f` into `K`-isomorphism classes (G1's `ncard_isoClass_mul_w`, after checking that
`partition K e f` is closed under `K`-isomorphism, which follows from G3a's `d_eq_of_algEquiv`
pattern for the degree and the residue degree) to get `∑ 1 / (w q^d) = 1 / (f q^{f(e−1)})` over
classes, and the degree-`n` sum.

Implementation note (the dominant cost of this file): instance search on
`SeparableClosure K_f` and its subextensions does not terminate in reasonable time, because
Mathlib's instances `Algebra S T`, `Module S T`, `SMul S T` for `T : IntermediateField S E` ask
for a structure on `E` over the ambient field `SeparableClosure K` of `S = K_f`. The canonical
instances are therefore recorded for a generic field in the section `GenericInstances` and
registered for `K_f` in `Correspondence`, so that they are found first and coincide with the
terms of the generic statements of `MassFormula`. Identifying the generic structures on `K_f`
(projections of its field structure) with the concrete ones (subsemiring of
`SeparableClosure K`) is what the `maxHeartbeats 1000000` options pay for; `lake build` of the
file takes about four minutes.

Lean check: `lake build` passes with no `sorry`; `#print axioms` on every declaration shows only
`propext`, `Classical.choice`, `Quot.sound`.

## G3b — COMPLETE: discriminant scaling along `K_f` (Claude, accepted 2026-10-02)

**Deliverables** [DiscriminantTower.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/DiscriminantTower.lean)
(general algebra, no local fields) and
[DiscriminantScaling.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/DiscriminantScaling.lean).

General algebra (`DiscriminantTower.lean`):
- **The tower formula for discriminants** `discr_smulTower`: for rings `R → S → A`, an `R`-basis
  `b` of `S` and an `S`-basis `c` of `A`,
  `discr R (b.smulTower c) = N_{S/R}(discr S c) · (discr R b)^{rank_S A}`. Mathlib did not have it.
  Proof: the trace matrix of the tower basis factors as `(1 ⊗ traceMatrix R b) · B`, where `B` is
  the block matrix of the regular representations (`Algebra.leftMulMatrix b`) of the entries of
  `traceMatrix S c` (`traceMatrix_smulTower'`, an entrywise computation through
  `Algebra.trace_trace_of_basis`); `det B = N_{S/R}(det (traceMatrix S c))` is Silvester's theorem
  on block determinants, which Mathlib has as `Matrix.det_det`, and the Kronecker factor has
  determinant `(discr R b)^{rank}` (`Matrix.det_kronecker`).
- `span_discr_eq_span_discr`: two bases generate the same discriminant ideal (change of basis by
  an invertible matrix, `Algebra.discr_of_matrix_vecMul`).
- `mk_discr`, `isUnit_discr_of_isMaximal_map`: over a local ring `R` with finite residue field,
  `discr R b` reduces to the discriminant of the induced basis of `S ⧸ 𝔪S`
  (`Algebra.trace_quotient_mk`, `IsLocalRing.basisQuotient`); if `𝔪S` is maximal, `S ⧸ 𝔪S` is a
  finite, hence separable, extension of the residue field, so the reduction is nonzero
  (`Algebra.discr_not_zero_of_basis`) and `discr R b` is a unit.
- `multiplicity_maximalIdeal_span`: in a DVR, `multiplicity 𝔪 (u ϖ^k) = k`;
  `map_eq_maximalIdeal_of_ramificationIdx'_eq_one`: ramification index `1` into a DVR means
  `𝔪_A R = 𝔪_R`.

Local fields (`DiscriminantScaling.lean`), for `M` a finite separable extension of a local field
`K` with a compatible local-field structure (`[ValuativeExtension K M]`):
- `isIntegralClosure_integer : IsIntegralClosure 𝒪[M] 𝒪[K] M` (from G2d's
  `isIntegral_iff_valuation_le_one`), hence `𝒪[M]` is finite free over `𝒪[K]`, `E` is its
  localization, `finrank_integer : finrank 𝒪[K] 𝒪[M] = [M : K]`, `algebraMap_integer_injective`,
  `discr_integer_ne_zero`. Separability (`[Algebra.IsSeparable K M]`) is required by Mathlib's
  `IsIntegralClosure.finite`/`module_free`; it is automatic inside the separable closure.
- The relative discriminant: `relDiscIdeal K M := (discr 𝒪[K] β)` for a chosen basis, equal to the
  span of the discriminant of any integral basis (`relDiscIdeal_eq_span`), and
  `relD K M := multiplicity 𝓂[K] (relDiscIdeal K M)` (`relD_eq`). For a finite subextension `E`
  of the separable closure, `discIdeal_eq_relDiscIdeal : discIdeal E = relDiscIdeal K E` and
  **`d_eq_relD : d E = relD K E`** (G3a's `discIdeal_eq_span_discr` transported by G2d's
  `integerEquiv`).
- **Scaling** `relD_eq_mul_relD`: in an abstract tower `K ⊆ L ⊆ E` of compatible local-field
  structures with `L / K` unramified (hypothesis `𝓂[K] 𝒪[L] = 𝓂[L]`),
  `relD K E = [L : K] · relD L E`. Proof: with `ω` an `𝒪[K]`-basis of `𝒪[L]` and `θ` an
  `𝒪[L]`-basis of `𝒪[E]`, `ω.smulTower θ` is an `𝒪[K]`-basis of `𝒪[E]` (Mathlib's
  `Basis.smulTower`, through G2e's `isScalarTower_integer`); the tower formula gives
  `discr(ω.smulTower θ) = N_{L/K}(discr θ) · (discr ω)^{[E:L]}`; `discr ω` is a unit
  (`isUnit_discr_of_map_eq`); a uniformizer `ϖ` of `K` is one of `L`
  (`irreducible_algebraMap_of_map_eq`), so `discr θ = u ϖ^k` with `k = relD L E`, and
  `N_{L/K}(u ϖ^k) = N(u) ϖ^{k [L:K]}` (`Algebra.norm_algebraMap`) has multiplicity `k [L : K]`.
- **The unramified base**: `map_maximalIdeal_unramifiedField : 𝓂[K] 𝒪[K_f] = 𝓂[K_f]` (from G2c's
  `ramificationIdx_unramifiedField = 1` and G2d's `ramificationIdx'_maximalIdeal`);
  `relDUnramified f E h := relD K_f E` for `h : K_f ≤ E` with the structure of `E` over `K_f`
  given by the inclusion (as `relInertiaDeg` in `Tower.lean`); and
  **`d_eq_mul_relDUnramified : d E = f * relDUnramified f E h`** — the G3b statement
  `d(E/K) = f · d(E/K_f)`, for every finite subextension `E ⊇ K_f` (no total-ramification
  hypothesis is needed).

Lean check: `lake build` passes with no `sorry`; `#print axioms` on every declaration of both
files shows only `propext`, `Classical.choice`, `Quot.sound`. Notes for G4: `relD K_f E` is the
quantity that MassFormula's `d` over the base `K_f` must be identified with once `E` is
transported to `IntermediateField K_f (SeparableClosure K_f)` — by `d_eq_relD` applied over
`K_f` plus invariance of the relative discriminant under a `K_f`-isomorphism carrying `𝒪[E']`
to `𝒪[E]` (G3a's `discr_eq_discr_of_algEquiv` argument). The `K_f` sections take
`[IsUniformAddGroup K_f]`, which the spectral structure provides (`ext_isUniformAddGroup`).

## G3a — COMPLETE: the general discriminant (Claude, accepted 2026-10-02)

**Deliverable** [Discriminant.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/Discriminant.lean).
Throughout, `E` is a subextension of the separable closure of `K` and `B E = integers E`.

- Invariance, for every subextension (finite or not) and `K` any valued field: a `K`-isomorphism
  carries integral `K`-bases to integral `K`-bases with the same discriminant
  (`Algebra.discr_eq_discr_of_algEquiv`), so `discIdeal_le_of_algEquiv`,
  **`discIdeal_eq_of_algEquiv : discIdeal E = discIdeal E'`** and `d_eq_of_algEquiv : d E = d E'`.
  This is the argument of `MassFormula/Second.lean`, where it is private.
- The localized basis: `E` is the localization of `B E` at `𝒪[K]⁰` (`isLocalization_B`, Mathlib's
  `IsIntegralClosure.isLocalization`; `E` is algebraic over `K` as a subfield of the separable
  closure, so no finiteness is needed). An `𝒪[K]`-basis `β` of `B E` induces the `K`-basis
  `localizedBasis E β` of `E` (`Basis.localizationLocalization`) with integral entries
  (`isIntegral_localizedBasis`) and the same discriminant,
  `algebraMap_discr : algebraMap 𝒪[K] K (discr 𝒪[K] β) = discr K (localizedBasis E β)`
  (`Algebra.discr_localizationLocalization`); the coordinates of integral elements in it are the
  images of their `𝒪[K]`-coordinates (`toMatrix_localizedBasis`).
- **`discIdeal_eq_span_discr_fin`** (`β` indexed by `Fin [E : K]`, `K` any valued field, no
  finiteness hypothesis) and **`discIdeal_eq_span_discr`** (`K` local, `E` finite, `β` indexed by
  any finite type, by reindexing with `IsIntegralClosure.rank`): `discIdeal E = (discr 𝒪[K] β)`.
  `⊇`: the localized basis is an integral `K`-basis with discriminant `discr β`. `⊆`: an integral
  `K`-basis `c` of `E` lies in `B E`, so `c = localizedBasis β ᵥ* P` with `P = β.toMatrix c` over
  `𝒪[K]` (`Basis.toMatrix_map_vecMul`); then `discr K c = (det P)² · discr K (localizedBasis β)`
  (`Algebra.discr_of_matrix_vecMul`, `RingHom.map_det`), and injectivity of `𝒪[K] → K` gives
  `x = discr β · (det P)²` in `𝒪[K]`.
- For `d`-certificates: `d_eq_multiplicity : d E = multiplicity 𝓂[K] (span {discr 𝒪[K] β})` for
  any integral basis `β`, a chosen basis `integralBasis E : Basis (Fin [E : K]) 𝒪[K] (B E)`, and
  `discr_ne_zero` / `discIdeal_ne_bot` (separability, `Algebra.discr_not_zero_of_basis`), so `d E`
  is a genuine multiplicity rather than the junk value at `⊥`.

Lean check: `lake build` passes with no `sorry`; `#print axioms` on every declaration shows only
`propext`, `Classical.choice`, `Quot.sound`. `IsUniformAddGroup K` is not needed anywhere in the
file. Note for G3b: Mathlib has no discriminant tower formula
`disc(E/K) = N_{K_f/K}(disc(E/K_f)) · disc(K_f/K)^{[E:K_f]}` (only trace/norm transitivity and
`Basis.smulTower`); it will have to be proved for the bases `ω_i π^j`, or G3b should instead go
through `Algebra.discr_powerBasis_eq_norm` for the Eisenstein power basis of `E` over `K_f`.

## G2e — COMPLETE: the relative tower (Claude, 2026-10-02)

**Deliverable** [Tower.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/Tower.lean):
- Abstract tower `K ⊆ L ⊆ E` (any finite extensions with local-field structures extending `K`,
  `[Algebra L E] [IsScalarTower K L E]`): `valuativeExtension_of_isScalarTower : ValuativeExtension L E`
  (uniqueness of G2d), instance `isScalarTower_integer : IsScalarTower 𝒪[K] 𝒪[L] 𝒪[E]`, instance
  `liesOver_maximalIdeal_integer : 𝓂[E].LiesOver 𝓂[L]`, and
  `inertiaDeg_maximalIdeal_tower : 𝓂[E].inertiaDeg 𝒪[K] = 𝓂[L].inertiaDeg 𝒪[K] * 𝓂[E].inertiaDeg 𝒪[L]`
  (Mathlib's `Ideal.inertiaDeg_tower`).
- Subextensions `L ≤ E` of the separable closure: `inclusionAlgebra h : Algebra L E` through the
  inclusion, `isScalarTower_inclusion`, the relative residue degree `relInertiaDeg h :=
  𝓂[E].inertiaDeg 𝒪[L]`, and `inertiaDeg_eq_mul_relInertiaDeg : f(E/K) = f(L/K) · relInertiaDeg h`
  in MassFormula's invariants (via G2d's `inertiaDeg_maximalIdeal`).
- Over `K_f`: `inertiaDeg_eq_mul_relInertiaDeg_unramified : f(E/K) = f · f(E/K_f)`,
  **`inertiaDeg_eq_iff_relInertiaDeg_eq_one : f(E/K) = f ↔ relInertiaDeg h = 1`** (the partition
  statement: `E` has residue degree `f` iff it is totally ramified over `K_f`), and
  `finrank_eq_ramificationIdx : f(E/K) = f → [E : K_f] = e(E/K)`.

Relative total ramification is expressed by the residue degree `relInertiaDeg h = 1`; by G2b over
the base `K_f` this is MassFormula's `IsTotallyRamified` once `E` is transported to
`IntermediateField K_f (SeparableClosure K_f)`, which is G4's job. The ramification-index tower
(`Ideal.ramificationIdx_tower`, needing `Module.Flat 𝒪[K_f] 𝒪[E]`) was not needed and is not
included.

## G2e — specification (GPT)

**Goal.** For a finite subextension E/K with K_f ≤ E, establish compatible local-field
structures and the tower 𝒪[K] → 𝒪[K_f] → 𝒪[E]. Prove that f(E/K) = f if and only if
E/K_f is totally ramified, and under these conditions [E : K_f] = e(E/K).

**Natural-language proof.** Uniqueness of the extended valuation makes the structures
compatible. Inertia degrees multiply, so f(E/K) = f · f(E/K_f). Since f > 0, the left
side equals f exactly when f(E/K_f) = 1. The degree tower and ef = degree then give
[E : K_f] = e(E/K) · f(E/K_f), which equals e(E/K) under these equivalent conditions.

**Useful references.** G2d's valuation uniqueness and compatibility results in
`BaseCompatibility.lean`, Mathlib's `Ideal.inertiaDeg_tower`, and the degree formula in
`DegreeFormula.lean`. The same tower compatibility is needed by G4.

## G2c — COMPLETE: the unramified extension of degree f (Claude, accepted 2026-10-01)

**Deliverable** [Unramified.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/Unramified.lean),
for a local field `K` and `f ≥ 1` (`[NeZero f]`):
- `residuePoly K f`: a monic irreducible polynomial of degree `f` over `𝓀[K]` (minimal
  polynomial of a primitive element of `FiniteField.Extension`); `liftPoly K f`: a monic lift to
  `𝒪[K]`, irreducible and separable over `K` (`irreducible_liftPolyK`, `separable_liftPolyK`;
  separability from the derivative of the reduction, valid in any characteristic).
- `unramifiedField K f := K⟮x⟯` for a root `x` of the lift in the separable closure:
  `finrank_unramifiedField : [K_f : K] = f`, `inertiaDeg_unramifiedField : f(K_f) = f`,
  `ramificationIdx_unramifiedField : e(K_f) = 1`. The lower bound `f ≤ f(K_f)` embeds
  `𝓀[K][X]/(residuePoly)` into the residue field (`le_inertiaDeg_unramifiedField`), using
  G2d's `natCard_residueField`; the upper bound is `e f = [K_f : K]` (G2b).
- Hensel on the integers of any finite extension `E` with a compatible local-field structure:
  `exists_eval_eq_zero_of_residue` (a simple root modulo `𝓂[E]` of a monic polynomial over
  `𝒪[K]` lifts to `𝒪[E]`, via Mathlib's `HenselianRing` from `IsAdicComplete 𝓂[E] 𝒪[E]`), and
  `exists_aeval_eq_zero_of_natCard` (an irreducible polynomial of degree `f` over `𝓀[K]` has a
  root in every extension with `q ^ f` elements, since it divides `X ^ (q ^ f) − X`).
- **Normality** `mem_unramifiedField_of_aeval_eq_zero`: every root of the lift in the separable
  closure lies in `K_f` — the `f` roots of the residue polynomial in `𝓀[K_f]` lift to `f`
  distinct roots in `K_f`, which are all the roots.
- **Inclusion and uniqueness**: `unramifiedField_le E (hE : f(E) = f) : K_f ≤ E` (a root of the
  residue polynomial in `𝓀[E]` lifts to a root of the lift in `E`, which generates `K_f` by
  normality and degree), and `eq_unramifiedField : [L : K] = f → f(L) = f → L = K_f`.

**Split off as G2e.** Relative total ramification and the compatible tower remain the
current step above; G2c is complete for construction, containment, and embedded uniqueness.

## G2d — COMPLETE: the two structures agree (Claude, 2026-10-01)

**Why before G2c.** Uniqueness of the unramified field and the inclusion `K_f ≤ E` are proved
by Hensel's lemma for roots modulo the maximal ideal of the integers of `E`. With G2a + G2d, the
integers of `E` are `𝒪[E]` for the local-field structure supplied by G2a. With its compatible
uniform structure, Mathlib provides `IsDiscreteValuationRing 𝒪[E]`, `Finite 𝓀[E]` and
`IsAdicComplete 𝓂[E] 𝒪[E]`. Adic completeness supplies `HenselianRing 𝒪[E] 𝓂[E]` via
`IsAdicComplete.henselianRing`, so G2c can use `HenselianRing.is_henselian` directly.
`HenselianLocalRing 𝒪[E]` is not installed automatically; that interface would need a short
bridge if required.

**Deliverable** [BaseCompatibility.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/BaseCompatibility.lean)
(port of the second half of Tau Ceti's `FiniteExtension/Basic.lean`, with Mathlib's
`Valuation.HasExtension` replacing `RootMonic.lean`):
- Uniqueness of the extended valuation, for a finite extension `M` of `K` and any valuation `w`
  of `M` restricting to the valuation class of `K`: `spectralNorm_le_one_iff_valuation`,
  `spectralNorm_le_iff_valuation`, `valuation_isEquiv`; for any `[ValuativeRel M]
  [ValuativeExtension K M]`: `extValuativeRel_eq : extValuativeRel K M = ‹ValuativeRel M›`.
- Rings of integers: `isIntegral_iff_valuation_le_one`, `integer_eq_integralClosure :
  𝒪[M] = (integralClosure 𝒪[K] M).toSubring`, `integerEquivIntegralClosure :
  𝒪[M] ≃ₐ[𝒪[K]] integralClosure 𝒪[K] M` (the `𝒪[K]`-algebra structure on `𝒪[M]` is Mathlib's
  `Valuation.HasExtension.instAlgebraInteger`, via the new instance `hasExtension_valuation`).
- For a finite subextension `E` with any compatible local-field structure
  (`[IsNonarchimedeanLocalField E] [ValuativeExtension K E]`): `integerEquiv : 𝒪[E] ≃ₐ[𝒪[K]]
  integers E`, `map_maximalIdeal : Ideal.map (integerEquiv E) 𝓂[E] = maximalIdealAbove E`,
  `inertiaDeg_maximalIdeal`, `ramificationIdx'_maximalIdeal` (the valuation-theoretic `e`, `f`
  of `𝓂[E]` are MassFormula's), `natCard_residueField` and `q_eq_pow : q E = q K ^ f(E/K)`.
- `integer_eq_integralClosure_spectral` checks that the G2a structures satisfy the hypotheses.
- Added to `DegreeFormula.lean`: instances `isMaximal_maximalIdealAbove`,
  `liesOver_maximalIdealAbove`, `finrank_quotient_maximalIdealAbove` and finiteness of the
  residue field of `E` over `𝓀[K]`.

All three obligations of GPT's corrected G2d row (ring of integers, maximal ideal, `q(K_f) = q^f`)
are covered, for arbitrary finite `E`, not only `K_f`.

## G2a — COMPLETE: decision note (Claude, 2026-10-01)

**Findings.**
- Our Mathlib is v4.34.0 (commit `5ed2965`, 2026-09-15); Tau Ceti pins Mathlib master at
  `b63f6e8` (2026-09-27) with `warningAsError = true`. The two are 12 days apart.
- Tau Ceti already has B1: `TauCeti/NumberTheory/LocalField/FiniteExtension/Basic.lean`
  (PR #7058, merged 2026-09-17; PR #5491 was closed as a duplicate of it). It gives, for a
  finite extension `M` of a local field `K`: the spectral-norm normed field, its valuative
  relation, `finiteExtension_valuativeExtension`, `finiteExtension_isValuativeTopology`,
  `finiteExtension_isNonarchimedeanLocalField`, uniqueness of the extended valuation, Galois
  invariance of the valuation, and `integerRing_eq_integralClosure` (`𝒪[M]` is the integral
  closure of `𝒪[K]`) — this covers the ring-of-integers identification in G2d.
  Maximal-ideal compatibility and `q(K_f) = q^f` remain separate obligations.
  It depends on Tau Ceti's own
  `NormalizedValuation.lean` (557 lines), `ValuativeRel/Extension.lean`, `RootMonic.lean`.
  Tau Ceti also has `LocalField/InertiaDegree.lean`, `RamificationIndex.lean`,
  `FiniteExtension/IntermediateField.lean`, `FiniteExtension/Tower.lean` (relevant to G2b–G2c).
- The MassFormula author's TauCetiRoadmap PR #226 (open, awaiting review) restates the mass
  formula inside Tau Ceti, depending on roadmap #189 (local fields and ramification); it cites
  the MassFormula repository as a source and does not plan to upstream its code.

**Decision: (B) port, with the dependency shrunk to Mathlib.** Depending on Tau Ceti (A) would
force Mathlib master, re-porting the MassFormula compatibility patch, and `warningAsError`; the
refactor (C) is unnecessary because (B) works. The port
[LocalFieldExtension.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/GeneralMassFormula/LocalFieldExtension.lean)
replaces Tau Ceti's normalized absolute value by Mathlib's `Valued.toNormedField` of the rank-one
valuation, so it needs no Tau Ceti helper file: ~240 lines, builds in 19 s, standard axioms.

**Deliverable (the proof of concept is general, not only `U'/ℚ₃`).** For any local field `K`
and finite extension `M`: `nontriviallyNormedField K`, `extNormedField K M` (spectral norm),
`extNormedField_norm_algebraMap`, `ext_completeSpace`, `ext_isUniformAddGroup`,
`extValuativeRel K M`, `ext_valuativeExtension : ValuativeExtension K M`,
`ext_isValuativeTopology`, `ext_isNontrivial`, and
`ext_isNonarchimedeanLocalField : @IsNonarchimedeanLocalField M _ (extValuativeRel K M)
(extTopology K M)`; `isNonarchimedeanLocalField_intermediateField` instantiates it for every
finite subextension of `SeparableClosure K`, checked on `ℚ₃`. Usage in G4:
`letI := extValuativeRel K K_f; letI := extUniformSpace K K_f; haveI := ext_isUniformAddGroup K K_f;
haveI := ext_isNonarchimedeanLocalField K K_f`, after which MassFormula's theorems apply over `K_f`.

**Consequences for the plan.** The ring-of-integers part of G2d can use a port of the second
half of the same Tau Ceti file (`finiteExtensionNormedField_norm_le_one_iff` …
`integerRing_eq_integralClosure`), plus `Valuation.le_one_of_root_monic` from `RootMonic.lean`.
G2d must also identify `𝓂[K_f]` with the maximal ideal used by MassFormula and prove
`q(K_f) = q^f` from residue degree f. The ring-of-integers identification alone does not
complete G2d. G2b–G2c should start by checking the Tau Ceti files named above.

## Revised ordering and risk notes (Claude, 2026-10-01)

**What the general formula takes from the imported theorem.** Exactly one
input: Serre's first (embedded-field) formula over the base K_f,
`tsum_one_div_q_pow_c K_f e : ∑' L : sigma K_f e, 1 / q(K_f)^{c L} = e`.
Everything else is bridging: (B1) K_f must literally satisfy
`IsNonarchimedeanLocalField` with compatible `𝒪[K_f]`, `𝓂[K_f]`,
q(K_f) = q^f; (B2) `sigma K_f e` lives in
`IntermediateField K_f (SeparableClosure K_f)`, a different type from ours,
so transport along `SeparableClosure K_f ≃ₐ[K_f] SeparableClosure K`
(Mathlib: `IsSepClosure.equiv`) and show c, d, w are preserved; (B3)
embedded E with (e,f) ⟷ totally ramified degree-e extensions of K_f;
(B4) d(E/K) = f d(E/K_f); (B5) ef / w_K(E) embedded copies per class (G1).
The arithmetic (e q^{−f(e−1)}) / (ef) = 1/(f q^{f(e−1)}) and the degree-n
sum ∑_{f ∣ n} 1/(f q^{n−f}) are checked.

**Where the risk is.** B1 is the dominant cost and was hidden in one clause
of the old G2. Mathlib v4.34.0 has `IsNonarchimedeanLocalField` only for
ℚ_p; the valuation on a finite extension exists only as `spectralNorm`
(a norm, not a `ValuativeRel` instance on an intermediate field), and no
transfer of discreteness, local compactness or finite residue field is
formalized. Hence G2a is spiked right after G1.

**Leads for G2a (from a web search on 2026-10-01; not yet verified by
reading the sources).** The Tau Ceti project appears to have exactly this:
TauCeti PR #7058 "finite extensions of a local field are local fields via
the spectral norm" (`finiteExtension_isNonarchimedeanLocalField`, built
from `NormedField.toValued` and `FiniteDimensional.proper`), PR #5491 "the
local-field structure on a finite extension", PR #7082 "the ramification
index of an extension of local fields", and the roadmap
`LocalFieldsRamification` (progress report of 2026-09-30). The MassFormula
author (0stellensatz) opened TauCetiRoadmap PR #226 "counting totally
ramified extensions of a local field", so MassFormula itself may be
migrating there. G2a should: (1) read these PRs and check their merge state
and Mathlib pin against ours (v4.34.0 with the MassFormula patch);
(2) choose between (A) depending on Tau Ceti / upgrading Mathlib,
(B) porting the few needed files, (C) refactoring MassFormula to take a
complete DVR with finite residue field as base (no topology on K_f; our
Example15 results give `integers K_f` that structure) — (C) touches the
Haar-measure core of `First.lean`, so scope it before choosing;
(3) produce a proof of concept: `IsNonarchimedeanLocalField` for one
explicit finite extension.

**Implementation location.** The general theory lives in its own Lean
library `GeneralMassFormula` (directory `GeneralMassFormula/`, root module
`GeneralMassFormula.lean`, registered in `lakefile.toml`, namespace
`GeneralMassFormula`), one file per step as listed in
`GeneralMassFormula/README.md` (G1 = `EmbeddingCount.lean`, …). It imports
the base-independent lemmas of `PadicFields` where needed; the numbered
`PadicFields/exampleN.lean` chain stays the `ℚ₃` example and is not touched
except as the G6 test case.

**Other adjustments.** G3 is split because `MassFormula` characterizes d
only for totally ramified L via an Eisenstein generator
(`discIdeal_eq_span`, `associated_pow_d`); the general "discIdeal =
discriminant of an integral basis" statement is new work needed on both
the K and K_f sides, and is independently useful for certificates.
Isomorphism invariance of discIdeal exists privately in
`MassFormula/Second.lean`. G6's d(U′) = 0 needs no general theory. Effort
estimates: G1 one session; G2b small; G2c 2–3 milestones; G2a unknown (the
dominant item); G2d, G3a, G3b 1–3 milestones each; G4–G6 one each.

## Overall proof in natural language

Fix the unique unramified degree-f subfield K_f of K's separable closure.
Every embedded E in the (e,f) partition contains K_f and is totally
ramified of degree e over it; conversely, these totally ramified extensions
give that partition. This correspondence and the compatible local-field
structures must be proved.

Serre's **first**, embedded-field formula over K_f says that the sum of
1/q(K_f)^c over those extensions is e. Since q(K_f) = q^f,
d(E/K) = f d(E/K_f), and d(E/K_f) = c(E/K_f) + e - 1, it follows that

\[
\sum_{\substack{E\subseteq K^{\mathrm{sep}}\\(e,f)}}q^{-d(E/K)}
=\frac{e}{q^{f(e-1)}}.
\]

By G1, each K-isomorphism class contributes ef/w_K(E) embedded fields,
and all have the same discriminant exponent. The left side is therefore
ef times the desired mass. Dividing by ef gives 1/(f q^{f(e-1)}).
The total degree-n formula then follows from ef = n.

For comparison, the partition formula appears in
[Kedlaya, Section 4, equation (4.0.1)](https://arxiv.org/pdf/math/0511135).
That paper writes c for the discriminant exponent, which is our d;
the imported MassFormula.c is the normalized totally ramified exponent.

## G1 — COMPLETE: the general embedding count

### Mathematical goal

Let K be a field and L an intermediate field of its separable closure,
finite-dimensional over K.
Let C_K(L) be the set of intermediate fields M that are K-isomorphic to L.
Prove that this set is finite and

\[
\#C_K(L)\;\bigl|\operatorname{Aut}_K(L)\bigr|=[L:K].
\]

In particular, the number of embedded copies is [L:K]/w_K(L).
The multiplied identity is the main goal. There is no total-ramification
or quadratic hypothesis; this is a field-theoretic counting statement.
Finiteness of the automorphism group and its positive cardinality also
justify the later division.

### Natural-language proof

1. L/K is finite and separable, so it has exactly [L:K] K-embeddings into
   the separable closure.
2. Send each embedding to its image. Every image belongs to C_K(L), and
   every member of C_K(L) arises this way by composing an isomorphism
   L → M with the inclusion of M. Thus C_K(L) is finite.
3. For each M, choose one K-isomorphism j_M : L → M. Every embedding with
   image M is uniquely the inclusion of M composed with j_M and a
   K-automorphism of L. Therefore the embeddings are in bijection with
   C_K(L) × Aut_K(L).
4. Count the two sides. The identity automorphism ensures w_K(L) > 0.

This is the existing imported orbit count with its restriction to the
set of totally ramified fields removed. The image automatically belongs
to C_K(L), so this step needs no Eisenstein or valuation argument.

### Useful references

- The existing proof of `MassFormula.ncard_isomorphic_mul_w` already
  constructs the required bijection. Its preceding private
  `natCard_algHom` gives the embedding count:
  [Orbit.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/MassFormula/MassFormula/Orbit.lean:99).
- `Field.finSepDegree_eq_of_adjoin_splits` and
  `Field.finSepDegree_eq_finrank_of_isSeparable` connect the number of
  embeddings with degree:
  [SeparableDegree.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/FieldTheory/SeparableDegree.lean:223).
- `AlgEquiv.ofInjectiveField` identifies a field with the image of an
  embedding:
  [Subalgebra/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean:639).
- `Nat.card_eq_of_bijective` and `Nat.card_prod` provide the final counting
  identities:
  [Cardinal/Finite.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/SetTheory/Cardinal/Finite.lean:103).

### Completion criterion

The finite-class statement and multiplied counting identity hold for any
intermediate field of finite degree in a separable closure. No assumption of total
ramification, normality, or a particular base field is introduced. The proof
has no `sorry` or added axioms. Names, file organization, and Lean proof
choices are left to Claude.

## Coordination

The current handoff is the outstanding Part 2 requirement: completeness from matching
mass, followed by its application to the three quadratic fields via 5/6. G1–G6 stay COMPLETE.
Every handoff must include: “The completeness implication and its 5/6 application are one
indivisible goal; do not create replacement or subsidiary roadmap milestones. Partial work
stays IN PROGRESS until both are proved without assuming the candidate list is complete.”

Claude reports the statements added, changed files, remaining obligations, proof dependencies,
and Lean-check result. GPT reviews the full goal and roadmap changes, taking the reported
compilation as given. This requirement remains open until that review accepts it; Sage
automation follows afterward. The user handles commits.

## Completed quadratic example — reference

The earlier calculations and proof outlines below are retained as context.
Steps 1–7b are complete; the former Step 8 calculation is now part of G6.

### The two calculations, in natural language

Write d(E) for the discriminant exponent and w(E) for the number of
Q₃-automorphisms. For totally ramified degree-two fields, the imported
exponent is c(E) = d(E) − 1. Its weight is

\[
\widetilde m(E)=\frac{1}{w(E)3^{c(E)}}.
\]

**Expected total, independently of our list.** The imported representative-set
formula says that the sum of these weights over all totally ramified
quadratic isomorphism classes is 1. It does not require identifying those
classes with our candidates first.

**Our contribution, independently of the total.** Each candidate is tame,
because 3 does not divide 2, so d = 1 and c = 0. Its only automorphisms are
identity and conjugation, so w = 2. Hence the candidate sum is

\[
\frac{1}{2\cdot3^0}+\frac{1}{2\cdot3^0}=1.
\]

The automorphism counts, candidate sums, and completeness of this partition
are proved. Steps 5 and 6 construct the unramified candidate and certify
its invariants; Step 7a proves uniqueness in that partition. Step 7b
proves that these partitions exhaust all quadratic extensions.

### How the third field fits the full calculation

For a common weight valid across both partitions, use the discriminant weight

\[
m(E)=\frac{1}{w(E)3^{d(E)}}.
\]

For our totally ramified quadratics, this is one third of the imported
normalized weight. Thus the formula predicts total discriminant mass 1/3
for that partition. Separately, the unique unramified quadratic extension
has d = 0 and w = 2, giving mass 1/2. Every quadratic extension has ef = 2,
so these are the only two partitions. The expected mass of all quadratic
fields is therefore 1/3 + 1/2 = 5/6.

The three explicit fields give the same answer:

| Defining polynomial | (e, f) | Polynomial discriminant | d | w | Discriminant weight |
| --- | --- | --- | --- | --- | --- |
| X² + 3 | (2, 1) | −12 | 1 | 2 | 1/6 |
| X² + 6 | (2, 1) | −24 | 1 | 2 | 1/6 |
| X² + 2X + 2 | (1, 2) | −4 | 0 | 2 | 1/2 |

These polynomials give integral power bases locally: the first two are
Eisenstein, and the third has irreducible reduction modulo 3. Thus their
polynomial discriminants give the field discriminant exponents shown.
The explicit sum is 1/6 + 1/6 + 1/2 = 5/6.

This full calculation is context for later work. It uses uniqueness of the
unramified extension in addition to the imported mass formula. Also, the
LMFDB's discriminant exponent called c is our d; it is not the imported
normalized c. The normalized c = d − 1 identity is used only in the
totally ramified degree-two class.

## Step 1 — COMPLETE: the expected mass

The reviewed implementation is in
[example8.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example8.lean).
It proves:

- `Example8.q_eq` and `Example8.ringChar_residueField`: the base residue
  cardinality and characteristic are both 3.
- `Example8.c_eq_zero` and `Example8.d_eq_one`: every member of
  `MassFormula.sigma ℚ_[3] 2` has c = 0 and d = 1. These apply to K′ and L′
  through their existing membership theorems.
- `Example8.tsum_one_div_w_mul_three_pow_c` and `Example8.tsum_one_div_w`:
  the normalized mass over any complete representative set is 1.
- `Example8.tsum_one_div_w_mul_three_pow_d`: the corresponding
  discriminant-weighted mass is 1/3.

The proof of d = 1 includes the lower bound d ≥ 1, so the natural-number
subtraction in c is handled correctly. The representative set remains
abstract: completeness of {K′, L′} and their automorphism counts are not
assumed. The user's successful Lean check is accepted; this review concerns
the statements and mathematical argument.

## Step 2 — COMPLETE: the automorphism counts

The reviewed implementation in
[example9.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example9.lean:22)
proves `Example9.natCard_algEquiv_eq_two`: any separable quadratic field
extension has exactly two base-field automorphisms. It obtains finite
dimensionality from degree 2, uses the quadratic Galois instance, and applies
`IsGalois.card_aut_eq_finrank`.

`Example9.w_K'` and `Example9.w_L'` specialize this result to our two
intermediate-field models. Their degree comes from the existing membership
certificates; separability is available because they lie in the separable
closure. No ramification condition is needed by the general counting lemma.
The review found no substantive issues, and the user's successful Lean check
is accepted.

## Step 3 — COMPLETE: the candidate weights and their sum

The reviewed implementation in
[example10.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example10.lean)
proves:

- `Example10.K'_ne_L'`: the intermediate-field models are distinct, using
  the existing non-isomorphism theorem.
- `Example10.weight_K'`, `weight_L'`, `discWeight_K'`, and `discWeight_L'`:
  the individual normalized weights are 1/2 and the discriminant weights
  are 1/6.
- `Example10.sum_weight` and `sum_discWeight`: the finite candidate sums
  are 1 and 1/3, using distinctness to count both fields once.
- `Example10.sum_weight_eq_tsum` and `sum_discWeight_eq_tsum`: these agree
  with the totals over any abstract complete representative set.

The candidate calculation uses only the certified invariants. The mass
formula enters only in the final comparison, with its representative-set
hypothesis explicit. No completeness assumption about the candidates has
been introduced. The review found no substantive issues, and the user's
successful Lean check is accepted.

## Step 4 — COMPLETE: completeness of the totally ramified partition

The reviewed implementation in
[example11.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example11.lean)
proves:

- `Example11.tsum_one`: the first mass formula becomes a sum of ones equal
  to 2 over `MassFormula.sigma ℚ_[3] 2`.
- `Example11.encard_sigma`: this set has extended cardinality 2.
- `Example11.sigma_eq`: as embedded intermediate fields, its members are
  exactly K′ and L′.
- `Example11.isRepresentativeSet`: {K′, L′} is a complete set of
  representatives for the totally ramified quadratic isomorphism classes.

The proof is short: every field in this class has c = 0, so each contributes
1 to the first mass formula, whose total is 2. Our two distinct fields
belong to the class; equality of cardinalities proves that they exhaust it.
Non-isomorphism then gives uniqueness of the representative. This counts
representative fields, not isomorphisms between them.

The argument assumes neither completeness nor the LMFDB count. It uses the
first mass formula over embedded fields, with total 2; the representative-set
formula still has normalized total 1. The review found no substantive issues,
and the user's successful Lean check is accepted. This completes the
ramified partition.

## Step 5 — COMPLETE: construct the unramified quadratic candidate

The reviewed implementation in
[example12.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example12.lean)
proves:

- `Example12.irreducible_map_toZMod` and `irreducible_g`: g = X² + 2X + 2
  is irreducible modulo 3 and over Q₃, using the three residue checks,
  monic lifting, and Gauss's lemma.
- `Example12.finrank_U`: the quotient U = Q₃[X]/(g) is a quadratic field.
- `Example12.aeval_rootU`, `minpoly_rootU`, and `isIntegral_rootU`: the
  chosen root satisfies g, has minimal polynomial g, and is integral over
  the base valuation ring.
- `Example12.finrank_U'` and `equiv_U`: the embedded field U′ = Q₃(rootU)
  also has degree two and is Q₃-isomorphic to U.

The statements match the milestone, with no additional mathematical
assumptions or proof gaps found. The user's successful Lean check is accepted.
Step 6 also certifies e = 1 and f = 2 and separates this field from the ramified pair.

## Step 6 — COMPLETE: e = 1, f = 2 and non-isomorphism

The reviewed implementation in
[example13.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example13.lean)
proves:

- `Example13.finrank_B` and `finrank_quotient`: the integral closure is
  finite free of rank two, and its reduction modulo 3 has dimension two.
- `Example13.resEquiv`: that reduction is the quadratic field defined by
  `gRes = X² + 2X + 2` over the base residue field.
- `Example13.maximalIdealAbove_eq_span`, `inertiaDeg_U'`, and
  `ramificationIdx_U'`: the maximal ideal is generated by 3, with f = 2
  and e = 1.
- The `Example13.isEmpty_algEquiv_*` results separate U′ from K′ and L′
  in both directions and transfer the results to U, K, and L.

The proof establishes maximality of 3B from the residue-field equivalence
before reading off either invariant. Its non-isomorphism statements use
`Example3` and the existing model equivalences. No substantive issues or
proof gaps were found; the user's successful Lean check is accepted.
All three explicit candidates are now certified pairwise non-isomorphic.

## Step 7a — COMPLETE: uniqueness of the unramified quadratic field

The reviewed implementation in
[example14.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example14.lean)
proves:

- `isPrecomplete_of_basis`: precompleteness passes to any module with
  a finite basis. For finite E/Q₃, `isAdicComplete_I` gives completeness
  of its integral closure at I = 3B.
- `maximalIdealAbove_eq`: for quadratic E with f = 2, the surjection
  B/I → B/M has equally sized finite source and target, so M = I.
- `exists_sq_add_one_eq_zero`: Hensel's lemma lifts a square root of −1
  from the nine-element residue field. Subtracting 1 gives a root of
  X² + 2X + 2.
- `nonempty_algEquiv_U'`: [E:Q₃] = 2 and f(E/Q₃) = 2 imply
  `Nonempty (E ≃ₐ[ℚ_[3]] Example12.U')`, with no extra hypotheses.

The cardinality argument and change of root preserve the intended proof.
Review of the shortened version found no substantive mathematical issues.
Compilation was not rerun; the user's reported Lean checks are accepted.

## Step 7b — COMPLETE: completeness of the three-field list

The reviewed implementation is in
[example15.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example15.lean).
`ramificationIdx_mul_inertiaDeg` and `ramificationIdx_inertiaDeg` prove
the degree formula and the two possible partitions.
`existsUnique_algEquiv` proves that every quadratic extension is
isomorphic to exactly one of K′, L′, U′, from its degree alone.
The locality and idempotent lemmas provide reusable infrastructure.
The review found no substantive issues; the user’s successful Lean
check is accepted. The completed proof outline follows.

### Mathematical goal

Let E be any intermediate field of the fixed separable closure of Q₃,
with [E:Q₃] = 2. Prove the partition statement

\[
(e(E/Q₃),f(E/Q₃))=(2,1)\quad\text{or}\quad(1,2).
\]

Then, for R = {K′, L′, U′}, prove

\[
\forall E,\ [E:Q₃]=2\ \Longrightarrow\
\exists!\,F,\quad F\in R\ \land\ E\cong_{Q₃}F.
\]

Every member of R already has certified degree two. Here e is
`MassFormula.ramificationIdx`, f is the existing `Ideal.inertiaDeg`
of `MassFormula.maximalIdealAbove E`, and the representatives are
`Example2.K'`, `Example2.L'`, and `Example12.U'`.
Uniqueness concerns the representative, not the isomorphism.

The imported `MassFormula.IsRepresentativeSet` concerns only totally
ramified fields; the displayed statement is the goal for all quadratic
extensions.

### Natural-language proof

Write A = 𝒪[Q₃], m = (3), B = `MassFormula.integers E`, I = mB,
C = B/I, and M = `MassFormula.maximalIdealAbove E` = √I.

1. **Use the infrastructure from 7a.** B is a Dedekind domain, finite
   free of rank two over A, and complete at I. The ideal I is nonzero
   and proper, and C is a finite nonzero ring. These facts hold without
   assuming a value of f.

2. **Lift idempotents.** If ā² = ā in C, it is a simple root of X² − X:
   the derivative 2ā − 1 is a unit because (2ā − 1)² = 1. Hensel's lemma
   lifts ā to b in B with b² = b. Since B is a domain, b = 0 or b = 1,
   so ā = 0 or ā = 1. Hensel's lemma here applies at I without assuming
   I is maximal.

3. **Deduce locality and identify M.** A finite commutative nonzero ring
   is a finite product of local rings. Two or more factors would give
   an idempotent other than 0 and 1, so C has a unique maximal ideal.
   Completeness puts I inside the Jacobson radical of B; hence every
   maximal ideal of B contains I. The quotient correspondence gives a
   unique maximal ideal of B. Every prime containing the nonzero ideal
   I is maximal because B is Dedekind, so √I is precisely this maximal
   ideal. Its contraction to A is m.

4. **Apply the degree formula.** The fundamental identity sums e(Q)f(Q)
   over all primes Q of B above m and gives rank_A(B) = 2. There is only
   one such prime, M, so e(E/Q₃)f(E/Q₃) = 2. The only pairs of natural
   factors are (2,1) and (1,2). Mathlib's modern formula has a comparison
   theorem identifying its ramification index with the older definition
   used by MassFormula in this Dedekind-domain setting.

5. **Combine the classifications.** In the (2,1) case, E belongs to
   `MassFormula.sigma ℚ_[3] 2`, so `Example11.sigma_eq` places it in
   {K′, L′}. In the (1,2) case, `Example14.nonempty_algEquiv_U'` gives
   E ≅ U′. Two isomorphisms from E to different candidates would compose
   to an isomorphism between those candidates, contradicting their
   already proved pairwise non-isomorphism.

The new ingredient is locality of the integral closure, which turns the
degree formula into a single product. The idempotent argument uses only
completeness, the domain property, and a finite nonzero quotient, so it
can be reused beyond the quadratic case. The finite-ring decomposition
is an auxiliary argument to justify, not an extra assumption.
Lean names and implementation choices are left to Claude.

### Completion criterion

Both the partition and unique-representative statements are proved from
[E:Q₃] = 2 alone. Locality, maximality of M, and ef = 2 are established
within the proof; no positive-residue-degree hypothesis is left over.
This proves completeness independently of the LMFDB count.

The remaining d(U′) = 0, w(U′) = 2, and full mass 5/6 calculation
will be the G6 test of the general theorem.

### Useful references

- **Existing infrastructure:** `Example14` provides finite freeness,
  finiteness of B/I, `I_ne_bot`, `I_ne_top`, and `isAdicComplete_I` for
  arbitrary finite E/Q₃. Its final `nonempty_algEquiv_U'` is the f = 2
  classification:
  [example14.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example14.lean:139).

- **Idempotent lifting:** `HenselianRing.is_henselian` works at a general
  ideal, and `IsAdicComplete.henselianRing` supplies its hypotheses:
  [Henselian.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Henselian.lean:94).
  `IsIdempotentElem.iff_eq_zero_or_one` treats idempotents in a domain:
  [Idempotent.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/Algebra/GroupWithZero/Idempotent.lean:37).

- **Finite-ring decomposition:** `IsArtinianRing.quotNilradicalPowEquivPi`
  decomposes a quotient by a power of the nilradical into factors indexed
  by maximal ideals:
  [Artinian/Module.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Artinian/Module.lean:616).
  `IsArtinianRing.isNilpotent_nilradical` makes a sufficiently high power
  zero, giving a decomposition of C itself:
  [Artinian/Ring.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/Artinian/Ring.lean:61).
  A coordinate idempotent rules out two distinct maximal ideals.

- **Pass from C to B:** `IsAdicComplete.le_jacobson_bot` ensures all
  maximal ideals contain I:
  [AdicCompletion/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/AdicCompletion/Basic.lean:880).
  `IsLocalRing.of_unique_max_ideal` gives locality:
  [LocalRing/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/LocalRing/Basic.lean:73).
  `Ideal.radical_eq_sInf` and `Ideal.IsPrime.isMaximal_of_ne_bot` identify
  √I with the unique maximal ideal; the latter is in
  [KrullDimension/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/KrullDimension/Basic.lean:182).

- **Degree formula:** `Ideal.sum_ramification_inertia_eq_finrank` applies
  to a finite flat algebra:
  [RamificationInertia/Basic.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/RamificationInertia/Basic.lean:72).
  Freeness provides flatness; `IsIntegralClosure.rank` identifies
  rank_A(B) with [E:Q₃]. The comparison
  `Ideal.ramificationIdx'_eq_ramificationIdx'` uses the nonzero ideal I
  to match MassFormula's old ramification index:
  [Ramification.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/.lake/packages/mathlib/Mathlib/RingTheory/RamificationInertia/Ramification.lean:138).
  The inertia degree in the modern formula is already the project's one.

- **Final classification:** `Example11.sigma_eq` gives the ramified case:
  [example11.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example11.lean:41).
  Pairwise non-isomorphism is in
  [example7.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example7.lean:43)
  and
  [example13.lean](/Users/Janes99/Desktop/LEAN-stuff/PadicFields/PadicFields/example13.lean:203).
