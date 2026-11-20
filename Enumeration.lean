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
import Enumeration.Statement
import Enumeration.PrimeDegree
import Enumeration.Cases.Q2E2
import Enumeration.Cases.Q2E4
import Enumeration.Cases.Q2E6
import Enumeration.Cases.Q3E2
import Enumeration.Cases.Q3E3
import Enumeration.Cases.Q3E6
import Enumeration.Cases.Q5E5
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
  `B / p` with `n ≤ e f`, form a `Setting`, and `n = e f`.
* `Enumeration.RelFields`: for a root `x` in the separable closure of a listed polynomial over the
  ring of integers `A` of `ℚ_[p]⟮ζ⟯`: the field `relField ζ x = ℚ_[p]⟮ζ⟯⟮x⟯`, the map `toIntegers`
  from `A` to its ring of integers `B`, and `exists_relSetting`: `A → B` is a `Setting` for
  `grBase`, and `[ℚ_[p]⟮ζ, x⟯ : ℚ_[p]] = e f`.
* `Enumeration.Unramified`: the class `(e, f) = (1, f)`: `adjoin_zeta_eq_unramifiedField`
  (`ℚ_[p]⟮ζ⟯` is `GeneralMassFormula.unramifiedField ℚ_[p] f`, through `inertiaDeg_adjoin_zeta`)
  and `eq_adjoin_zeta_of_mem_partition` (an extension of degree and residue degree `f` is
  `ℚ_[p]⟮ζ⟯`).
* `Enumeration.Statement`: the two definitions in which the final statements are written:
  `IsCompleteList p n polys` (a root of any polynomial of the list generates an extension of
  degree `n` of `ℚ_p`, and every extension of degree `n` is generated by a root of exactly one of
  them) and `IsCompleteTable table` (every row `(n, p, polys)` is such a list).
* `Enumeration.PrimeDegree`: `complete_prime`, `isCompleteList_prime`: for a prime `n`, the list
  made of `ν` and of the Eisenstein polynomials of a checked list is a complete list.
* `Enumeration.Cases.QpEe`: the totally ramified extensions of degree `e` of `ℚ_p` of the LMFDB,
  with `sound` and `complete`; the kernel's computation is in `Enumeration.Cases.QpEe.Check`.
  Present: `Q2E2` (6 fields), `Q2E4` (48), `Q2E6` (30), `Q3E2` (2), `Q3E3` (9), `Q3E6` (51),
  `Q5E5` (25). The files are generated from the LMFDB by `Enumeration/tools/gen_case.py`.
* `Enumeration.Unram.Qp`: the LMFDB's unramified polynomials of `ℚ_p` and the kernel's
  irreducibility tests, one file for each prime.
* `Enumeration.Pairs.Qp`: for each degree `n` treated, the list `deg n` of all the extensions of
  degree `n` of `ℚ_p` of the LMFDB and `complete n : IsCompleteList p n (deg n)`; two declarations
  for each pair, the polynomials of a class are not repeated.
* `Enumeration.Pairs`: `table` and `table_complete : IsCompleteTable table`, one row for each
  pair `(n, p)`. Present, for prime `n`: `(2, 2)` (7 fields), `(2, 3)` (3), `(3, 3)` (10),
  `(5, 5)` (26); their polynomials are the LMFDB's defining polynomials (column `coeffs`). These
  three kinds of files are generated by `Enumeration/tools/gen_pairs.py`.

## Status (2026-11-19): IN PROGRESS

Proved, without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only: if a
list of Eisenstein polynomials of degree `e` over `ℚ_[p]` passes the checker, then every totally
ramified extension of `ℚ_[p]` of degree `e` is isomorphic to the field of exactly one listed
polynomial (`complete_sigma`); the seven instances above. And, for a prime `n`: every extension of
`ℚ_[p]` of degree `n` is generated by a root of exactly one polynomial of a checked list
(`complete_prime`); the four whole pairs `(n, p) = (2, 2), (2, 3), (3, 3), (5, 5)`
(`table_complete`).

Remaining obligations, in order:

1. Residue degree `f > 1`. Done: the checker and its abstract soundness are generic in the base
   (`rootLeaves_sound` in a `Setting`), the totally ramified case is the instance `natBase`, and
   the kernel accepts the LMFDB's classes `(p, e, f) = (2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 3, 2),
   (3, 2, 3)` with `grBase` in scratch runs (automorphism counts over `ℚ_p`, mass, `irredOK`,
   `conjOK`). Not done, in order:
   (b) the unramified base. Done: `irreducible_of_irredOK` (Rabin's test), `grBase_model`, and
   `unramifiedBase_model` (the ring of integers of `ℚ_[p]⟮ζ⟯`, `ν(ζ) = 0`, is a discrete
   valuation ring with uniformizer `p`, of which `grBase p c nuR` is a `Base.Model`), and
   `adjoin_zeta_eq_unramifiedField` (`ℚ_[p]⟮ζ⟯` is `GeneralMassFormula.unramifiedField ℚ_[p] f`).
   Not done: `conjOK` gives the `f` roots of `ν` in its ring of integers modulo `p ^ c`, hence
   every automorphism of the base on codes (`twist`);
   (c) the fields `ℚ_[p]⟮ζ, x⟯`. Done: `exists_relSetting` (the rings of integers of
   `ℚ_[p]⟮ζ⟯ ≤ ℚ_[p]⟮ζ, x⟯` form a `Setting` for `grBase`, and the degree is `e f`). Not done:
   (c1) membership in `partition ℚ_[p] e f` (the residue field of `B` has `p ^ f` elements, shown
   inside `setting_of_card` but not yet exported; then
   `GeneralMassFormula.finrank_quotient_maximalIdealAbove`);
   (c2) the automorphisms of the base: `ℚ_[p]⟮ζ⟯` is normal over `ℚ_[p]`
   (`eq_unramifiedField` for each root of `ν`), `conjOK` gives the `f` roots of `ν` in `A`
   modulo `p ^ c`, and `twist` is the action of the corresponding automorphism on codes;
   (c3) a `ℚ_[p]`-isomorphism onto the field of the listed polynomial `t` gives a root in it of
   a twisted polynomial, which is a root for the algebra structure `A → A → B` twisted by an
   automorphism, so that `rootLeaves_sound` applies to each twist (`checkTarget_elim`): pairwise
   non-isomorphism and the bound for the number of automorphisms;
   (c4) `d ≤ f * discExp`: `discIdeal` contains the discriminant of the basis `ζ ^ i x ^ j`
   (`discr_smulTower` of `GeneralMassFormula.DiscriminantTower`);
   (c5) the mass `1 / (f q ^ (e - 1))` and `existsUnique_of_le_sum_partition`: the completeness
   theorem of an `(e, f)` class;
   (d) the generator for classes with `f > 1`. Done: the unramified fields (`e = 1`),
   `eq_adjoin_zeta_of_mem_partition`.
2. A degree: all the classes `(e, f)` with `e f = n` together. Done for prime `n`
   (`complete_prime`, two classes). Not done: composite `n`, for `(p, n) = (2, 4)` first; then
   milestone text for the roadmap, for the user and the reviewer.
3. The LMFDB's absolute polynomials (column `coeffs`): one root certificate per field.
4. Scale. Done: the trie lookup. With the earlier lookup by filtering the list, one field of the
   class of `1544` polynomials of degree `8` over `ℚ_2` took `59` s and `12` GB in the kernel; in
   a scratch experiment with a trie it took about `1` s, and about `10` s per field on average.
   Measured kernel times here (generic checker, about `18` % slower than the version
   specialised to `ℤ_p`): `0.8` s per field for `Q2E4`, `2.3` s per field for `Q5E5`, and `2` to
   `4.5` GB of memory per file, so the checks are cut into pieces
   (`checkTargets_append`). Not done: a class with a long list (`(2, 8)`) in this library, the
   pruning of children by the second part of Proposition 6.6, cheaper arithmetic (memory on deep
   trees). Compact data, begun on 2026-11-20: the trie is computed from the list by `mkTrie` and
   still checked by `trieOK` (`2` to `5` % more kernel time on the classes here; their data files
   are `46` % smaller), and a pair costs two declarations and a row of `Enumeration.table`. Not
   done: polynomials packed into strings for the long lists. Decided by the user on 2026-11-19:
   the pairs too large for the kernel (codes C and D in `nov-19.md`, among them
   `(n, p) = (16, 2)`, `(20, 2)`, `(18, 3)`) are to use `native_decide`, in files of their own;
   nothing of that is started.
-/
