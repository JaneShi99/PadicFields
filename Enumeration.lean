import Enumeration.Checker
import Enumeration.Valuation
import Enumeration.Semantics
import Enumeration.Spec
import Enumeration.Model
import Enumeration.Sound
import Enumeration.Lookup
import Enumeration.Tree
import Enumeration.Target
import Enumeration.NatBase
import Enumeration.Irreducible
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
import Enumeration.Cases.Q2E2
import Enumeration.Cases.Q2E4
import Enumeration.Cases.Q2E6
import Enumeration.Cases.Q3E2
import Enumeration.Cases.Q3E3
import Enumeration.Cases.Q3E6
import Enumeration.Cases.Q5E5
import Enumeration.Cases.Q2E2F2
import Enumeration.Pairs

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
  degree `1` and `grBase` for `f > 1`; the certificates `irredOK`, `conjOK` for the base.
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
* `Enumeration.NatBase`: `natBase_model`, the base `ℤ_p`.
* `Enumeration.Irreducible`: `irreducible_of_irredOK`, the checker's test `irredOK` (Rabin's test)
  implies that `ν` is irreducible modulo `p`.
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
* `Enumeration.RelIso`: isomorphisms between the fields `ℚ_[p]⟮ζ, x⟯`. An isomorphism `σ` makes
  the ring of integers of its target an algebra over that of `ℚ_[p]⟮ζ'⟯`, and
  `card_le_count_of_twist` applies `rootLeaves_sound` to this structure and to the tree of the
  twist by the conjugate congruent to `σ⁻¹ ζ`. Hence `relClass_sound`: the fields of a checked
  class are in `partition ℚ_[p] e f`, pairwise non-isomorphic, and have at most the claimed
  numbers of automorphisms.
* `Enumeration.RelDiscriminant`: `d_relField_le`, `d ≤ f * discExp` for `ℚ_[p]⟮ζ, x⟯`, from the
  discriminant of the basis `ζ ^ i x ^ j` (`GeneralMassFormula.discr_smulTower`) and the
  valuation of norms (`addVal_intNorm`).
* `Enumeration.RelComplete`: `relComplete`: every member of `partition ℚ_[p] e f` is
  `ℚ_[p]⟮ζ, x⟯` for a root `x` of exactly one polynomial of a checked list.
* `Enumeration.Statement`: the definitions in which the final statements are written. For a
  prime degree: `IsCompleteList p n polys` (a root of any polynomial of the list generates an
  extension of degree `n` of `ℚ_p`, and every extension of degree `n` is generated by a root of
  exactly one of them) and `IsCompleteTable table` (every row `(n, p, polys)` is such a list).
  For any degree, with each field given as in the LMFDB by an unramified polynomial and an
  Eisenstein polynomial over it (`Entry`): `IsGenerated`, `IsCompleteClass p e f entries` and
  `IsCompletePair p n classes`.
* `Enumeration.PrimeDegree`: `complete_tot` (a totally ramified class, in terms of generators),
  `complete_prime`, `isCompleteList_prime`: for a prime `n`, the list made of `ν` and of the
  Eisenstein polynomials of a checked list is a complete list.
* `Enumeration.CompositeDegree`: the three kinds of classes as `IsCompleteClass`
  (`isCompleteClass_unram`, `isCompleteClass_tot`, `isCompleteClass_rel`), and
  `isCompletePair_of_classes`: complete classes for all the factorizations `n = e f` together
  are an `IsCompletePair`.
* `Enumeration.Cases.QpEe`: the totally ramified extensions of degree `e` of `ℚ_p` of the LMFDB,
  with `sound` and `complete`; the kernel's computation is in `Enumeration.Cases.QpEe.Check`.
  Present: `Q2E2` (6 fields), `Q2E4` (48), `Q2E6` (30), `Q3E2` (2), `Q3E3` (9), `Q3E6` (51),
  `Q5E5` (25). The files are generated from the LMFDB by `Enumeration/tools/gen_case.py`.
* `Enumeration.Cases.QpEeFf`: the same for a class with residue degree `f > 1`, generated by
  `Enumeration/tools/gen_rel.py`. Present: `Q2E2F2` (10 fields, a class of `(n, p) = (4, 2)`).
* `Enumeration.Unram.Qp`: the LMFDB's unramified polynomials of `ℚ_p` and the kernel's
  irreducibility tests, one file for each prime.
* `Enumeration.Pairs.Qp`: for each degree `n` treated, the list `deg n` of all the extensions of
  degree `n` of `ℚ_p` of the LMFDB and `complete n`, an `IsCompleteList p n (deg n)` for a prime
  `n` and an `IsCompletePair p n (deg n)` for a composite `n`; the polynomials of a class are not
  repeated.
* `Enumeration.Pairs`: `table` and `table_complete : IsCompleteTable table`, one row for each
  pair `(n, p)` of prime degree. Present: `(2, 2)` (7 fields), `(2, 3)` (3), `(3, 3)` (10),
  `(5, 5)` (26); their polynomials are the LMFDB's defining polynomials (column `coeffs`). Of
  composite degree: `(4, 2)` (59 fields), `Pairs.Q2.complete4`. These three kinds of files are
  generated by `Enumeration/tools/gen_pairs.py`.

## Status (2026-11-20): IN PROGRESS

Proved, without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only:

* a list of Eisenstein polynomials of degree `e` over `ℚ_[p]` that passes the checker represents
  every totally ramified extension of degree `e` exactly once (`complete_sigma`, `complete_tot`);
* a list of Eisenstein polynomials of degree `e` over `ℤ_p[ζ]`, `ζ` of degree `f` and unramified,
  that passes the checker with the twists by the conjugates of `ζ` represents every extension
  with ramification index `e` and residue degree `f` exactly once (`relComplete`);
* the whole pairs `(n, p) = (2, 2), (2, 3), (3, 3), (5, 5)` (`table_complete`) and
  `(n, p) = (4, 2)`, 59 fields in the classes `(e, f) = (1, 4), (2, 2), (4, 1)`
  (`Pairs.Q2.complete4`).

Remaining obligations, in order:

1. Review of the step `(n, p) = (4, 2)` by the user and the reviewer, and milestone text for the
   roadmap. Nothing of this library is in `roadmap.md` or `current-milestone.md` yet.
2. The statement. The pairs of prime degree are stated with `IsCompleteList` (one polynomial for
   each field) and those of composite degree with `IsCompletePair` (an unramified and an
   Eisenstein polynomial for each field); the user has asked for one adapted statement later.
   The coefficients are natural numbers, so the entry of the unramified field of a composite
   pair has `x + p` where the LMFDB has `x - p`.
3. The LMFDB's absolute polynomials (column `coeffs`) for composite degrees: one root
   certificate per field. Not costed.
4. The pairs without wild class of large size (`.` and A in `nov-19.md`): the power test for the
   tame classes, with packed arithmetic.
5. Scale. Done: the trie lookup. With the earlier lookup by filtering the list, one field of the
   class of `1544` polynomials of degree `8` over `ℚ_2` took `59` s and `12` GB in the kernel; in
   a scratch experiment with a trie it took about `1` s, and about `10` s per field on average.
   Measured kernel times here (generic checker, about `18` % slower than the version
   specialised to `ℤ_p`): `0.8` s per field for `Q2E4`, `2.3` s per field for `Q5E5`, and `2` to
   `4.5` GB of memory per file, so the checks are cut into pieces
   (`checkTargets_append`). Not done: a class with a long list (`(2, 8)`) in this library, the
   pruning of children by the second part of Proposition 6.6 (`nov-19.md`, section 12), cheaper
   arithmetic (memory on deep trees). Compact data, begun on 2026-11-20: the trie is computed
   from the list by `mkTrie` and still checked by `trieOK` (`2` to `5` % more kernel time on the
   classes here; their data files are `46` % smaller). Not done: polynomials packed for the long
   lists. Decided by the user on 2026-11-19: the pairs too large for the kernel (codes C and D
   in `nov-19.md`, among them `(n, p) = (16, 2)`, `(20, 2)`, `(18, 3)`) are to use
   `native_decide`, in files of their own; nothing of that is started.
-/
