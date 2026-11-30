import Enumeration.Checker
import Enumeration.Valuation
import Enumeration.Primes
import Enumeration.Semantics
import Enumeration.Spec
import Enumeration.Model
import Enumeration.Sound
import Enumeration.Lookup
import Enumeration.Tree
import Enumeration.Target
import Enumeration.SplitChecker
import Enumeration.Split
import Enumeration.Ranges
import Enumeration.Rows
import Enumeration.NatBase
import Enumeration.Irreducible
import Enumeration.Packed
import Enumeration.GRBase
import Enumeration.GRModel
import Enumeration.Fields
import Enumeration.Discriminant
import Enumeration.Complete
import Enumeration.UnramifiedBase
import Enumeration.RelSetting
import Enumeration.RelFields
import Enumeration.Unramified
import Enumeration.Conjugates
import Enumeration.RelIso
import Enumeration.RelDiscriminant
import Enumeration.RelComplete
import Enumeration.Statement
import Enumeration.PrimeDegree
import Enumeration.CompositeDegree
import Enumeration.LinkChecker
import Enumeration.Link
import Enumeration.TameChecker
import Enumeration.Tame
import Enumeration.Traversal
import Enumeration.RuleS
import Enumeration.TraversalTree
import Enumeration.TraversalSpec
import Enumeration.TraversalCut
import Enumeration.TraversalNat
import Enumeration.TraversalRel
import Enumeration.DigitRing
import Enumeration.RuleC
import Enumeration.RuleCSpec
import Enumeration.RuleCTrie
import Enumeration.RuleCSound
import Enumeration.TrieParts
import Enumeration.TriePartsSpec
import Enumeration.Cases.Q2E2
import Enumeration.Cases.Q2E4
import Enumeration.Cases.Q2E6
import Enumeration.Cases.Q3E2
import Enumeration.Cases.Q3E3
import Enumeration.Cases.Q3E6
import Enumeration.Cases.Q5E5
import Enumeration.Cases.Q7E7
import Enumeration.Cases.Q2E10
import Enumeration.Cases.Q3E9
import Enumeration.Cases.Q5E10
import Enumeration.Cases.Q11E11
import Enumeration.Cases.Q2E8
import Enumeration.Cases.Q2E14
import Enumeration.Cases.Q3E12
import Enumeration.Cases.Q13E13
import Enumeration.Cases.Q2E2F2
import Enumeration.Cases.Q2E2F2.Link
import Enumeration.Cases.Q2E2F3
import Enumeration.Cases.Q2E2F4
import Enumeration.Cases.Q2E2F5
import Enumeration.Cases.Q2E2F7
import Enumeration.Cases.Q2E4F2
import Enumeration.Cases.Q3E3F2
import Enumeration.Cases.Q3E3F3
import Enumeration.Cases.Q3E3F4
import Enumeration.Cases.Q3E6F2
import Enumeration.Cases.Q5E5F2
import Enumeration.Cases.Q2E12
import Enumeration.Cases.Q2E2F6
import Enumeration.Cases.Q2E4F3
import Enumeration.Cases.Q2E6F2
import Enumeration.Cases.Q3E15
import Enumeration.Cases.Q3E3F5
import Enumeration.Cases.Q5E15
import Enumeration.Cases.Q5E5F3
import Enumeration.Cases.Q7E14
import Enumeration.Cases.Q7E7F2
import Enumeration.Cases.Q11E22
import Enumeration.Cases.Q11E11F2
import Enumeration.Cases.Q17E17
import Enumeration.Cases.Q19E19
import Enumeration.Cases.Q23E23
import Enumeration.Pairs
import Enumeration.Coverage

/-!
# Enumeration

Exploratory library (started 2026-11-18, kept apart from the reviewed libraries; not a default
Lake target, build it with `lake build Enumeration`). Its aim is to verify the completeness of the
LMFDB's lists of `p`-adic fields without one certificate per pair of fields.

For an Eisenstein polynomial `φ` over `ℚ_p` with root `π`, the checker walks the tree of the
uniformizers `δ π`, `π' + γ π' ^ (m + 1)`, … of `ℚ_p(π)` and keeps, at each node, the polynomials
of a given list that can still have a root there. These are looked up in a trie of the listed
polynomials keyed by their `p`-adic digits, so that the cost of a node does not depend on the
length of the list. One run per field bounds the number of roots in
that field of every listed polynomial: this gives pairwise non-isomorphism and an upper bound for
the number of automorphisms, and with the mass formula of `GeneralMassFormula` it gives
completeness. The mathematical input is one lemma (Krasner; Monge; Proposition 6.6 (1) of
Guàrdia–Jones–Keating–Pauli–Roberts–Roe, *Distinguished defining polynomials for extensions of
p-adic fields*, ANTS XVII), `Enumeration.le_coeff_sub_of_root`.

## Modules

* `Enumeration.Checker`: the computation (natural numbers and lists only, kernel-evaluable), over
  an abstract ring of coefficients: `Ops` (ring operations on codes), `Base` (what is used of
  `A / p ^ c`, `A` the ring of integers of the unramified base), with `natBase` for residue
  degree `1` and `grBase` for `f > 1`; the certificates `irredOK`, `conjOK` for the base. The
  residue field `𝔽_p[t] / (ν)` is used through an implementation `ResImpl`: `listRes` (lists of
  coefficients) and `packedRes` (one natural number for each element, which the kernel
  multiplies in one step). `irredOK` is Rabin's test, with the inverses it needs given as data.
* `Enumeration.Primes`: the instances `Fact (Nat.Prime p)` for the primes `5 ≤ p < 200`.
* `Enumeration.Valuation`: valuations of power-basis expansions in a ramified extension of
  discrete valuation rings (the lemma above, the level bound, roots of Eisenstein polynomials).
* `Enumeration.Semantics`: interpretations of rings of codes (`Ops.Sem`); `Ops.Sem.ext`, the
  quotient ring `R[X] / (χ)`, which serves for the base `ℤ_p[t] / (ν)` and for the ring of a
  node; the checker's arithmetic computes in `B / p ^ c B`.
* `Enumeration.Spec`: what the checker's bookkeeping (valuations, binomials, level bound) computes.
* `Enumeration.Model`: `Base.Model` (the codes are codes of `A / p ^ c`) and `Setting` (the
  hypotheses of the soundness theorem); polynomials of lists of codes.
* `Enumeration.Sound`: the level bound and the agreement test are sound.
* `Enumeration.Lookup`: `Trie.lookup_spec`, the trie lookup finds every listed polynomial that
  passes the agreement test.
* `Enumeration.Tree`: `explore_sound`, `rootLeaves_sound`, the soundness of the tree of one
  field, started from any polynomial with a root modulo `p ^ c` at a uniformizer.
* `Enumeration.Target`: what a successful `checkTarget` means; `checkTarget_sound_id` (no twists).
* `Enumeration.SplitChecker`: the trees of a field in pieces. `exploreTop` is `explore` cut at a
  given depth; a plan (`Level`) says where the trees are cut and lists the nodes at the cuts;
  `pieceOK` is the computation of one piece, started from written-out polynomials, and `planOK`
  the bookkeeping. A level can also be cut by children (`childTop`, `childTasks`): a piece then
  computes some of the children of a node, so that it can be smaller than a node with all its
  children. The kernel needs far less memory for the pieces than for the whole tree.
* `Enumeration.Split`: `checkTargets_of_plan`: a plan whose bookkeeping is right and whose
  pieces all hold gives the checker's verdict `checkTargets` on the field, so nothing else
  changes. `checkTargets_of_allIn`: the fields of a class, checked one by one, give
  `checkTargets` for the class. Pieces and fields are listed as balanced trees of ranges
  (`AllIn`), so that a long list is not a deep term.
* `Enumeration.Ranges`: `checkTargets_drop_of_take`: the check of the fields `t, …, t + k - 1`
  and the check from `t + k` on give the check from `t` on, with no fact about the length of the
  list. `Enumeration.Rows`: `decodeRows`, a list of polynomials read from text. Both serve the
  library `EnumerationNative` only, where a class is checked by `native_decide`, in ranges of
  fields, on a list that is too long for a literal.
  `Enumeration.SplitPlan` (not imported here) finds the plans by running the checker
  as compiled code; it proves nothing and nothing depends on it. It also counts the nodes of
  the trees of a class (`Enumeration/tools/tree_size.py`), which is the size of the kernel's
  work, before anything is generated.
* `Enumeration.NatBase`: `natBase_model`, the base `ℤ_p`.
* `Enumeration.Irreducible`: `ResImpl.Sound`, the specification of an implementation of the
  residue field, and `listRes_sound`; `irreducible_of_irredOK`: the checker's test `irredOK`, on
  a sound implementation, implies that `ν` is irreducible modulo `p`.
* `Enumeration.Packed`: `packedRes_sound`, the packed numbers meet the specification (no digit
  reaches the base, so no carry occurs); `irreducible_of_irredOK_packed`.
* `Enumeration.GRBase`: `dvd_of_pow_dvd_evalR`, the powers of a root `ζ` of `ν` are linearly
  independent modulo every power of `p`.
* `Enumeration.GRModel`: `irreducible_p_of_card`, `grBase_model`: for a discrete valuation ring
  `A` with a root `ζ` of `ν` in which `p` is not a unit and `A / p` has `p ^ f` elements, `p` is
  a uniformizer and `grBase p c nuR` is a `Base.Model` of `A / p ^ c`.
* `Enumeration.Fields`: the rings of integers of the fields `ℚ_[p]⟮x⟯` are instances of the
  setting; `class_sound`, the checker's verdict on a class of totally ramified fields.
* `Enumeration.Discriminant`: `d_le_discExp`, the discriminant exponent of a listed field.
* `Enumeration.Complete`: `complete`, `complete_sigma`: a list accepted by the checker represents
  every totally ramified extension of `ℚ_[p]` of degree `e` exactly once.
* `Enumeration.UnramifiedBase`: `unramifiedBase_model`: for a root `ζ` of `ν` in the separable
  closure of `ℚ_[p]`, the ring of integers of `ℚ_[p]⟮ζ⟯` is a discrete valuation ring with
  uniformizer `p`, of which `grBase p c nuR` is a `Base.Model`; `finrank_adjoin_zeta`.
* `Enumeration.RelSetting`: `setting_of_card`: discrete valuation rings `A → B` with a root in
  `B` of a listed polynomial of degree `e`, `p ^ f` elements in `A / p` and `p ^ n` elements in
  `B / p` with `n ≤ e f`, form a `Setting`, `n = e f`, and the residue field of `B` has `p ^ f`
  elements.
* `Enumeration.RelFields`: for a root `x` in the separable closure of a listed polynomial over the
  ring of integers `A` of `ℚ_[p]⟮ζ⟯`: the field `relField ζ x = ℚ_[p]⟮ζ⟯⟮x⟯`, the map `toIntegers`
  from `A` to its ring of integers `B`, and `exists_relSetting`: `A → B` is a `Setting` for
  `grBase`, `[ℚ_[p]⟮ζ, x⟯ : ℚ_[p]] = e f`, and the residue field of `B` has `p ^ f` elements.
* `Enumeration.Unramified`: the class `(e, f) = (1, f)`: `adjoin_zeta_eq_unramifiedField`
  (`ℚ_[p]⟮ζ⟯` is `GeneralMassFormula.unramifiedField ℚ_[p] f`, through `inertiaDeg_adjoin_zeta`)
  and `eq_adjoin_zeta_of_mem_partition` (an extension of degree and residue degree `f` is
  `ℚ_[p]⟮ζ⟯`).
* `Enumeration.Conjugates`: the roots of `ν` in the unramified base: `twist_spec` (`twist` is
  the automorphism on codes), `eq_of_root_of_dvd` (roots congruent modulo `p` are equal),
  `exists_conj_of_root` (every root is congruent modulo `p ^ c` to a code accepted by `conjOK`).
* `Enumeration.RelIso`: isomorphisms between the fields `ℚ_[p]⟮ζ, x⟯`, and the interface
  between the methods and the assembly of a class. An isomorphism `σ` makes the ring of integers
  of its target an algebra over that of `ℚ_[p]⟮ζ'⟯` (`exists_twistSetting`, the common start of
  the methods). `TwistBound`: a bound for the roots of the listed polynomials for one conjugate
  of `ζ`; `ClassBound`: such bounds for every field, vanishing at the other fields and adding
  up to the claimed number of automorphisms. `relClass_sound`: the fields of a class with
  `classOK` and `ClassBound` are in `partition ℚ_[p] e f`, pairwise non-isomorphic, and have at
  most the claimed numbers of automorphisms. `classBound_of_checkTargets`: the trees give a
  `ClassBound` (`card_le_count_of_twist`, from `rootLeaves_sound`).
* `Enumeration.RelDiscriminant`: `d_relField_le`, `d ≤ f * discExp` for `ℚ_[p]⟮ζ, x⟯`, from the
  discriminant of the basis `ζ ^ i x ^ j` (`GeneralMassFormula.discr_smulTower`) and the
  valuation of norms (`addVal_intNorm`).
* `Enumeration.RelComplete`: `relComplete`: every member of `partition ℚ_[p] e f` is
  `ℚ_[p]⟮ζ, x⟯` for a root `x` of exactly one polynomial of a list with `classOK` and
  `ClassBound`, whatever method gave the bounds.
* `Enumeration.Statement`: the definitions in which the final statements are written. Each
  field is given as in the LMFDB by an unramified polynomial and an Eisenstein polynomial over
  it, with integer coefficients (`Entry`): `IsGenerated`, `IsCompleteClass p e f entries`,
  `IsCompletePair p n classes` and `IsCompleteTable table` (every row `(n, p, classes)` is a
  complete list). `IsDefiningPoly p coeffs entry` and `IsLinkedPair p polys classes`: the
  fields of an entry are those generated by a root of one polynomial over `ℤ`. For a prime
  degree also `IsCompleteList p n polys` (one polynomial for each field) and
  `IsCompleteListTable`.
* `Enumeration.PrimeDegree`: `complete_tot` (a totally ramified class, in terms of generators),
  `complete_prime`, `isCompleteList_prime`: for a prime `n`, the list made of `ν` and of the
  Eisenstein polynomials of a checked list is a complete list.
* `Enumeration.CompositeDegree`: the three kinds of classes as `IsCompleteClass`
  (`isCompleteClass_unram`, `isCompleteClass_tot`, `isCompleteClass_rel`), and
  `isCompletePair_of_classes`: complete classes for all the factorizations `n = e f` together
  are an `IsCompletePair`. The checker's lists of natural numbers are read as integers
  (`Entry.ofNat`, `isGenerated_ofNat_iff`).
* `Enumeration.LinkChecker`: the test `linkOK` for the LMFDB's defining polynomial `g` over `ℤ`
  of a field with `e, f > 1`: an approximate root `θ₀` of `g` among the integers of the field,
  with `v(g(θ₀)) > 2 v(g'(θ₀))`, `v(ν(θ₀)) = 1` and `ν'(θ₀)` a unit.
* `Enumeration.Link`: `exists_root_of_linkOK` (Newton's method, `MassFormula.exists_isRoot`),
  `exists_root_adjoin_eq` (the root generates the field), `isDefiningPoly_rel`,
  `isDefiningPoly_unram`, `isDefiningPoly_tot`, `isLinkedPair_of_classes`.
* `Enumeration.TameChecker`: the power test `tameOK` for a tame class (`e` prime to `p`,
  binomials `x ^ e + p a`): one power `χ(a) = a ^ ((q - 1) / gcd(e, q - 1))` in the residue
  field for each field, then comparisons. The residue field is used through an implementation
  `ResImpl`.
* `Enumeration.Tame`: `card_le_gcd_of_pow_eq`, `residue_pow_eq_of_pow_eq` (roots of
  `η ^ e = v` in a discrete valuation ring with finite residue field); `twistBound_tame` and
  `classBound_of_tameOK`: a list accepted by `tameOK`, on a sound implementation, has a
  `ClassBound`; `classBound_of_tameOK_packed` for the packed numbers.
* `Enumeration.Cases.QpEe`: the totally ramified extensions of degree `e` of `ℚ_p` of the LMFDB,
  with `sound` and `complete`; the kernel's computation is in `Enumeration.Cases.QpEe.Check`.
  Present: `Q2E2` (6 fields), `Q2E4` (48), `Q2E6` (30), `Q2E8` (1,544, of `(8, 2)`, in
  pieces), `Q2E10` (126, its trees in pieces), `Q2E14` (510, of `(14, 2)`, in pieces),
  `Q3E2` (2), `Q3E3` (9), `Q3E6` (51), `Q3E9` (753, of `(9, 3)`, in pieces), `Q3E12` (444, of
  `(12, 3)`, in pieces), `Q5E5` (25), `Q5E10` (170, of `(10, 5)`, in pieces), `Q7E7` (49, its
  trees in pieces), `Q11E11` (121, of `(11, 11)`, in pieces), `Q13E13` (169, of `(13, 13)`,
  in pieces). The files
  are generated from the LMFDB by `Enumeration/tools/gen_case.py`; with the option `--budget`
  the trees are checked in pieces. Then `Check` holds the data, the trie and the static checks,
  and the plans with the kernel's computations are in the files `QpEe.Part1`, `QpEe.Part2`, …,
  of at most 200 pieces each, which Lake checks separately. For a class of more than 1,000
  fields the generators write `set_option maxRecDepth` before `classOK_listed`, since the
  kernel's recursion follows the length of the list (`Q2E8`). For a plan of more than 1,600
  words they write it before the plan, since the recursion of Lean's compiler follows the size
  of the term (13 part files of `Q13E13`).
* `Enumeration.Cases.QpEeFf`: the same for a class with residue degree `f > 1`, generated by
  `Enumeration/tools/gen_rel.py`. Present: `Q2E2F2` (10 fields, a class of `(n, p) = (4, 2)`),
  `Q2E2F3` (14, of `(6, 2)`), `Q2E2F4` (22, of `(8, 2)`), `Q2E2F5` (30, of `(10, 2)`),
  `Q2E2F7` (78, of `(14, 2)`), `Q2E4F2` (256, of `(8, 2)`), `Q3E3F2` (21, of `(6, 3)`),
  `Q3E3F3` (41, of `(9, 3)`), `Q3E3F4` (93, of `(12, 3)`), `Q3E6F2` (243, of `(12, 3)`),
  `Q5E5F2` (85, of `(10, 5)`); all but `Q2E2F2` in pieces.
  `Enumeration.Cases.QpEeFf.Link` holds
  the LMFDB's defining polynomials of the class, an approximate root for each and the kernel's
  computation of `linksOK`; it is generated by `Enumeration/tools/gen_link.py` and present for
  `Q2E2F2` only.
* `Enumeration.Traversal`: a second search of the tree of the checker, for the kernel, with
  rules that cut it (`Rules`). Rule S makes a node a leaf where the linear term of the Taylor
  expansion dominates; rule C (`Enumeration.RuleC`) leaves out, at a node, the residues whose
  digit no polynomial in the lookup has; a third rule, for the unit multiples to start from, is
  an argument that no class uses yet. `Rules.sOnly` is rule S alone and `Rules.sc` the rules S
  and C; `checkTargetsBy` is the check of a class by any function that returns the leaves.
  `Enumeration.TraversalCut`: the trees of a field in pieces, cut where a small term `Cut`
  says. `Enumeration.TrieParts`: the check `Trie.partOK` of a part of a trie. These four files
  are computation only.
* `Enumeration.RuleS`: rule S (`card_rootsNear_le_one_of_S`). `Enumeration.TraversalTree`,
  `Enumeration.TraversalSpec`: the traversal is sound for sound rules (`exploreR_sound`,
  `rootLeavesR_sound`, `leafSound_rootLeavesR`), also in pieces (`checkTargetsBy_of_cut`).
  `Enumeration.DigitRing`, `Enumeration.RuleCSpec`, `Enumeration.RuleCTrie`,
  `Enumeration.RuleCSound`: the digit lemma (`coeff_congr`) and the soundness of rule C
  (`kidsC_sound`, `Rules.sc_sound`). `Enumeration.TriePartsSpec`: `trieOK_of_parts`.
  `Enumeration.TraversalNat`, `Enumeration.TraversalRel`: the theorems of a class from a sound
  leaf function (`natClassBound_of_checkTargetsBy`, `isCompleteClass_tot_nb`,
  `isCompleteList_prime_nb`; `classBound_of_checkTargetsBy`). `Enumeration.TraversalPlan`
  finds cuts, as compiled code; it proves nothing and no proof depends on it.
* The classes checked by the traversal with the rules S and C (`gen_case.py`, `gen_rel.py`,
  option `--traversal sc`), with the statements `sound` and `complete` of the classes of
  `EnumerationNative` that they replaced: `Q2E12` (3,936 fields), `Q2E2F6` (54), `Q2E4F3`
  (1,344), `Q2E6F2` (156), of `(n, p) = (12, 2)`; `Q3E15` (969), `Q3E3F5` (201), of `(15, 3)`;
  `Q5E15` (745), `Q5E5F3` (265), of `(15, 5)`; `Q7E14` (434), `Q7E7F2` (217), of `(14, 7)`;
  `Q11E22` (1,562), `Q11E11F2` (781), of `(22, 11)`; `Q17E17` (289); `Q19E19` (361); `Q23E23`
  (529).
* `Enumeration.Unram.Qp.Check`: the LMFDB's unramified polynomials `nu f` of `ℚ_p`, the
  inverses `inv f` for Rabin's test and the kernel's computation of `irredOK` on packed
  numbers; for the residue degrees `f` of the tame classes, the conjugates `conj f` of `t`
  modulo `p ^ 2` and the kernel's computation of `conjOK`. `Enumeration.Unram.Qp`: `irred f`,
  the polynomial `nu f` is irreducible modulo `p`.
  `Enumeration.UnramMore.Qp.Check`, `Enumeration.UnramMore.Qp`: the same, in the same
  namespace, for what only the pairs that came into `table` after 2026-11-21 need (`p` = 2, 3,
  5, 7, 11, 17, 19, 23). They are files of their own so that `Enumeration.Unram.Qp.Check`,
  which every class with `f > 1` imports, stays as it was built.
* `Enumeration.TameCases.Qp`: all the tame classes of `ℚ_p` in one file: for each class, in the
  namespace `Enumeration.QpEeFf`, the binomials `listed`, the numbers of automorphisms `ws`,
  and the kernel's computations of `classOK` and of the power test `tameOK`.
* `Enumeration.Pairs.Qp`: for each degree `n` treated, the list `deg n` of all the extensions of
  degree `n` of `ℚ_p` of the LMFDB, class by class, and `complete n : IsCompletePair p n (deg n)`;
  where every class has it, the list `coeffs n` of the LMFDB's defining polynomials and
  `linked n : IsLinkedPair p (coeffs n) (deg n)`; for a prime `n` whose totally ramified class
  is checked by trees over `ℤ_p` also `polys n` and
  `completeList n : IsCompleteList p n (polys n)`. The polynomials of a class are not repeated.
* `Enumeration.Pairs`: `table` and `table_complete : IsCompleteTable table`, one row for each
  pair `(n, p)`; `listTable` and `listTable_complete` for the pairs of prime degree checked by
  trees. The files `Unram`, `TameCases`, `Pairs` are generated by
  `Enumeration/tools/gen_pairs.py --all`, for every prime below `200` and every degree up to
  `23` whose wild classes have their files.
* `Enumeration.Coverage`: which pairs `table` covers. `table_complete` says that every row is
  complete, not which rows there are; `tableKeys_table` says that the rows are those of the
  pairs `(n, p)`, `1 ≤ n ≤ 23` and `p < 200` prime (`allPairs`, `mem_allPairs`), that are not
  among the 8 of `nativePairs`, each once. The kernel computes with the pairs only.

## Status (2026-11-30): READY FOR REVIEW

The whole table is implemented and checked: 1,050 pairs here, by the kernel alone, and the other
8 in `EnumerationNative`, by `native_decide`. That is the target as the user set it on
2026-11-30: done for now, and the 8 pairs left stay with `native_decide`. The state of
2026-11-25, with 1,042 pairs here and 16 there, was READY FOR REVIEW. On 2026-11-30 eight pairs
came from there into `table`:
`(n, p) = (12, 2), (14, 7), (15, 3), (15, 5), (17, 17), (19, 19), (22, 11), (23, 23)`, their 15
wild classes checked by the traversal with the rules S and C (`Nov26.md`, sections 21 to 31).
The reviewer has read these classes and the rules (`nov-30-review.md`) and the move of the pairs
into the tables (`nov-30-move-review.md`): accept with corrections both times, and the
corrections are made. The note for the review of the whole state is `nov-30-whole-review.md`.
Nothing here is COMPLETE before that review and the user's word.

`lake env lean scripts/EnumerationAudit.lean` checks the statements of the theorems on the
tables, the numbers of pairs and of fields, and the axioms. Every file was built, in parts,
between 2026-11-20 and 2026-11-30, and Lake reports all of them up to date; one build from a
clean clone has not been run.

What is counted. `IsCompletePair` says two things of a row: every field that an entry gives has
degree `n`, and every extension of degree `n` of `ℚ_p`, inside a separable closure, is given by
exactly one entry. So no extension is missed and no two entries give the same field. It does
not say that every entry gives a field, nor that the fields that one entry gives are all
isomorphic. Both are true of these lists, because the polynomials of an entry are irreducible
(`ν` modulo `p`, by `irred f`; `φ` is Eisenstein), but no theorem here states them for the rows
of the tables. So the numbers of fields in this file, in `EnumerationNative` and in the notes
are numbers of entries, and they are numbers of isomorphism classes of fields only with these
two facts (a remark of the review of 2026-11-30, `nov-30-whole-review.md`, section 7).

Proved, without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only:

* a list of Eisenstein polynomials of degree `e` over `ℚ_[p]` that passes the checker represents
  every totally ramified extension of degree `e` exactly once (`complete_sigma`, `complete_tot`);
* a list of Eisenstein polynomials of degree `e` over `ℤ_p[ζ]`, `ζ` of degree `f` and unramified,
  that passes the checker with the twists by the conjugates of `ζ` represents every extension
  with ramification index `e` and residue degree `f` exactly once (`relComplete`);
* one assembly for every class: `classOK` and root bounds (`ClassBound`) give completeness, and
  the root bounds come from the trees (wild classes) or from the power test (tame classes);
* the tests that compute in the residue field (Rabin's test and the power test) depend only on
  the specification `ResImpl.Sound`, and the packed numbers meet it (`packedRes_sound`);
* **`table_complete`: 1,050 of the 1,058 pairs `(n, p)` of the LMFDB (`n ≤ 23`, `p < 200`),
  with 24,677 fields**, in one table and with the LMFDB's integer coefficients, among them
  `x - p` for the unramified fields. The lists are generated from the LMFDB's table
  `lf_fields`; the theorem is about the lists as they are written here, and that they are the
  LMFDB's is not proved. These are the 1,027 pairs without wild class and
  `(n, p) = (2, 2), (3, 3), (4, 2), (5, 5), (6, 2), (6, 3), (7, 7), (8, 2), (9, 3), (10, 2),
  (10, 5), (11, 11), (12, 2), (12, 3), (13, 13), (14, 2), (14, 7), (15, 3), (15, 5), (17, 17),
  (19, 19), (22, 11), (23, 23)`. Trees are used for the classes `(e, f)`:
  `(2, 1)`, `(4, 1)`, `(6, 1)`, `(8, 1)`, `(10, 1)`, `(12, 1)`, `(14, 1)`, `(2, 2)`, `(2, 3)`,
  `(2, 4)`, `(2, 5)`, `(2, 6)`, `(2, 7)`, `(4, 2)`, `(4, 3)`, `(6, 2)` of `ℚ_2`; `(2, 1)`,
  `(3, 1)`, `(6, 1)`, `(9, 1)`, `(12, 1)`, `(15, 1)`, `(3, 2)`, `(3, 3)`, `(3, 4)`, `(3, 5)`,
  `(6, 2)` of `ℚ_3`; `(5, 1)`, `(10, 1)`, `(15, 1)`, `(5, 2)`, `(5, 3)` of `ℚ_5`; `(7, 1)`,
  `(14, 1)`, `(7, 2)` of `ℚ_7`; `(11, 1)`, `(22, 1)`, `(11, 2)` of `ℚ_11`; `(13, 1)` of
  `ℚ_13`; `(17, 1)` of `ℚ_17`; `(19, 1)` of `ℚ_19`; `(23, 1)` of `ℚ_23`: 16,793 fields in 42
  classes. The power test is used for the other 2,363 classes with `e > 1`: 6,834 fields. The
  other 1,050 fields are unramified;
* a tree can be checked in pieces (`checkTargets_of_plan`): the classes `(7, 1)` of `ℚ_7`,
  `(3, 2)` of `ℚ_3` and `(2, 3)`, `(2, 5)`, `(10, 1)` of `ℚ_2` are, and `(9, 1)`, `(3, 3)` of
  `ℚ_3`, `(10, 1)`, `(5, 2)` of `ℚ_5`, `(11, 1)` of `ℚ_11`, `(8, 1)`, `(14, 1)`, `(2, 4)`,
  `(4, 2)`, `(2, 7)` of `ℚ_2`, `(12, 1)`, `(3, 4)`, `(6, 2)` of `ℚ_3`, `(13, 1)` of `ℚ_13`.
  One field of `(7, 1)` of `ℚ_7` takes more than 13 GB as one computation of the kernel, and
  2 GB in 15 pieces. A piece can be a part of the children of one node, and with pieces the
  trie of the class is data in the file;
* the traversal with the rules S and C gives the same root bounds as the checker
  (`Rules.sc_sound`, `leafSound_rootLeavesR`), also with the trees in pieces
  (`checkTargetsBy_of_cut`) and with the trie checked in parts (`trieOK_of_parts`). The 15 wild
  classes of `(n, p) = (12, 2), (14, 7), (15, 3), (15, 5), (17, 17), (19, 19), (22, 11),
  (23, 23)` are checked so: 16.5 hours of kernel time together;
* for 461 of these pairs, the LMFDB's defining polynomial over `ℤ` (column `coeffs`) of each
  field defines the same fields as its entry (`Pairs.Qp.linked n`): the pairs all of whose
  classes have `e = 1` or `f = 1`, and `(4, 2)`, whose 10 fields with `(e, f) = (2, 2)` have
  one approximate root each.

Also proved, with the same axioms: which pairs the table covers (`Enumeration.Coverage`).
`tableKeys_table`: the rows of `table` are those of the pairs `(n, p)` with `1 ≤ n ≤ 23` and
`p < 200` prime, each once, without the 8 pairs of `nativePairs`.

The 8 pairs left, `(n, p) = (16, 2), (18, 2), (20, 2), (22, 2), (18, 3), (21, 3), (20, 5),
(21, 7)`, are in the library `EnumerationNative` (root `EnumerationNative.lean`), where
the wild classes are checked by `native_decide` (the user's decision; `nov-24-native-design.md`).
Nothing here depends on that library, and nothing here uses `native_decide`. Since 2026-11-25
the two tables together have every pair `(n, p)`, 1,393,286 fields
(`fullTable_complete`, `tableKeys_fullTable`).

Checked on 2026-11-20 against the whole table `lf_fields` (1,393,286 rows): no polynomial
`unram`, and no polynomial `eisen` with `e > 1`, has a negative coefficient, and every `eisen`
with `e = 1` is `x - p`. So the generators refuse no row for its signs.

`Enumeration/Checker.lean` is frozen since 2026-11-20 (the user's decision): a change to it
repeats every kernel computation.

Building. A check of one tree class needs several GB of memory where the trees are not in
pieces (`2` to `4.5` GB for `Q2E4`, `Q5E5`), and Lake starts one job per processor. On a
machine with 16 GB, `LEAN_NUM_THREADS=2 lake build Enumeration` keeps a build from nothing
within memory. The five classes in pieces need at most `3.1` GB for a file of pieces: `Q7E7` 243
pieces in `701` s, `Q3E3F2` 65 pieces in `150` s (it took `6.4` GB unsplit), `Q2E2F3` 24 pieces in
`36` s, `Q2E2F5` 272 pieces in `1357` s, `Q2E10` 246 pieces in `933` s; together 23 minutes with
3 jobs. The five classes of `(n, p) = (11, 11), (10, 5), (9, 3)` are 8,396 pieces in 47 part
files: 15.6 hours of kernel time, 5.3 hours with 3 jobs on a machine with 15 GB, of which at
least 4.2 GB stayed available (2026-11-22). The five classes of `(n, p) = (8, 2), (14, 2)`
are 16,738 pieces in 103 part files: 20.9 hours of kernel time, 7.3 hours with 3 jobs; a part
file needs at most 2.9 GB of memory that is not file-backed, and the check file of `Q2E8`
3.6 GB. The four classes of `(n, p) = (13, 13), (12, 3)` are 23,710 pieces in 126 part files:
35.8 hours of kernel time, and 12.8 hours on the clock for the 89 part files of the second
stretch with 2 jobs; a part file needs at most 2.5 GB of memory that is not file-backed. A plan
of more than 1,600 words carries `set_option maxRecDepth` (13 part files of `Q13E13`). Measured
on 2026-11-21: the files of the 46 primes (`Unram`, `TameCases`, `Pairs`: 184 files, 90,000
lines, 3.8 MB) build in 7 minutes with 4 jobs; per prime, 5 to 12 s for the unramified
polynomials and 12 to 18 s for the tame classes in the kernel, at 1 to 2 GB.

The 15 classes checked by the traversal with rules are 16.5 hours of kernel time, measured on
2026-11-29 and 2026-11-30 with one or two jobs in a group limited to 6 GB; no file needs more
than 2.9 GB (`Nov26.md`, sections 26 to 29). `Q11E22` has files of pieces of 2.9 GB and was
built with one job.

Remaining obligations, in order:

1. Review of the whole state by the reviewer (`nov-30-whole-review.md`). The reviews before
   it: `nov-20-review.md`, `nov-21-review.md`, `nov-24-review.md`, `nov-30-review.md`,
   `nov-30-move-review.md`. Nothing of this library is in `roadmap.md` or
   `current-milestone.md`, by the user's decision of 2026-11-20.
2. The 16 pairs that were left, coded C and D in `nov-19.md`: done in `EnumerationNative`, by
   `native_decide` (2026-11-25; `nov-19.md`, sections 28 to 30). Of the 13 pairs coded C, eight
   are checked by the kernel and in `table` since 2026-11-30 (`Nov26.md`); the other five,
   `(18, 2)`, `(20, 5)`, `(21, 3)`, `(21, 7)`, `(22, 2)`, are not started in the kernel, and not
   to be started without the user's word. The 8
   pairs coded B were counted on 2026-11-21 (`nov-19.md`, sections 19 and 20):
   16 wild classes, 4,685 fields, 869,339 nodes, all accepted by the checker run as compiled
   code. All 8 pairs coded B are done (`nov-19.md`, sections 21 to 24). The pairs done on
   2026-11-22 took 15 to 19 % more than their estimates; the two pairs of the run of 2026-11-22
   to 2026-11-24, `(13, 13)` and `(12, 3)`, took 1 % more.
3. The LMFDB's defining polynomials (column `coeffs`) beyond `(n, p) = (4, 2)`: a future goal.
   The approximate roots are found by a search that tries all `p ^ f` residues at each step,
   and the test uses the precision of the class; both need work for larger classes.
4. The pairs coded B in `nov-19.md` in the kernel, their trees in pieces: done on 2026-11-24.
   Then C and D by `native_decide`: done on 2026-11-25 (item 2).
5. Scale. Done: the trie lookup. With the earlier lookup by filtering the list, one field of the
   class of `1544` polynomials of degree `8` over `ℚ_2` took `59` s and `12` GB in the kernel; in
   a scratch experiment with a trie it took about `1` s, and about `10` s per field on average.
   Measured kernel times here (generic checker, about `18` % slower than the version
   specialised to `ℤ_p`): `0.8` s per field for `Q2E4`, `2.3` s per field for `Q5E5`, and `2` to
   `4.5` GB of memory per file, so the checks are cut into pieces
   (`checkTargets_append`). Done on 2026-11-22: a class with a long list, `Q2E8` with `1544`
   fields, in `5.5` hours of kernel time. Not done: the
   pruning of children by the second part of Proposition 6.6 (`nov-19.md`, section 12), cheaper
   arithmetic (memory on deep trees). Compact data, begun on 2026-11-20: the trie is computed
   from the list by `mkTrie` and still checked by `trieOK` (`2` to `5` % more kernel time on the
   classes here; their data files are `46` % smaller). Not done: polynomials packed for the long
   lists. Decided by the user on 2026-11-19: the pairs too large for the kernel (codes C and D
   in `nov-19.md`, among them `(n, p) = (16, 2)`, `(20, 2)`, `(18, 3)`) are to use
   `native_decide`, in files of their own; done on 2026-11-25 (item 2).
6. One build of both libraries from a clean clone, as the last check that the repository builds
   as it is: not run, and not to be started without the user's word (about 90 hours of one core
   here and about 36 hours of CPU in `EnumerationNative`).
-/
