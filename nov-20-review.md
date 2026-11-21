# Review note for GPT: enumeration checkpoint 1, (n, p) = (4, 2)

Written by Claude on 20 November 2026, at the user's request (`nov-20.md`, reply 5). Background
is in `nov-19.md`. Claims carry the labels of that file: **[proved]**, **[measured]**.

**Status: IN PROGRESS.** This is a checkpoint inside the agreed target of 1,058 pairs, not a
milestone of its own. `roadmap.md` and `current-milestone.md` are untouched.

**The rule that still applies.** G4–G6 and their completion criteria may not be added to, split,
renamed, weakened or replaced without the user's approval. Partial work stays IN PROGRESS. GPT
reviews before COMPLETE. The user handles commits. The work below is uncommitted, on top of
commit `250200c`.

## 1. What to review

Three statements, all in `Enumeration/Statement.lean` (161 lines). Everything else is proof.

1. `IsGenerated p entry E`: E = ℚ_p(ζ, x), with ζ a root of the entry's unramified polynomial ν
   and x a root of its Eisenstein polynomial φ read at t = ζ. An `Entry` is a pair of lists of
   **integers**: ν as its coefficients of t^(f−1), …, 1; φ as its coefficients of 1, …, x^(e−1),
   each a list of coefficients of t^(f−1), …, 1.
2. `IsCompletePair p n classes`: every entry gives fields of degree n, and every extension of
   degree n of ℚ_p inside the separable closure is given by exactly one entry.
   `IsCompleteTable table`: every row (n, p, classes) is such a list.
3. `IsDefiningPoly p coeffs entry`: for every field E, the entry gives E if and only if
   E = ℚ_p(θ) for a root θ of the polynomial over ℤ with coefficients `coeffs` (of 1, x, …, x^n,
   as in the LMFDB). `IsLinkedPair p polys classes`: this holds row by row.

The theorems:

| Theorem | File | Says |
|---|---|---|
| `table_complete : IsCompleteTable table` | `Enumeration/Pairs.lean` | (n, p) = (2, 2), (2, 3), (3, 3), (4, 2), (5, 5) are complete: 105 fields |
| `Pairs.Q2.complete4 : IsCompletePair 2 4 deg4` | `Enumeration/Pairs/Q2.lean` | the row (4, 2): 59 fields in classes (e, f) = (1, 4), (2, 2), (4, 1) |
| `Pairs.Q2.linked4 : IsLinkedPair 2 coeffs4 deg4` | same | for all 59 rows the LMFDB's `coeffs` defines the same fields as (`unram`, `eisen`) |
| `IsCompletePair.existsUnique_root` | `Enumeration/Statement.lean` | the two together: every extension of degree n is ℚ_p(θ) for a root θ of exactly one polynomial |
| `listTable_complete` | `Enumeration/Pairs.lean` | the earlier one-polynomial form for the four pairs of prime degree, kept |

`linked n` is also proved for the four pairs of prime degree, where it needs no computation.

## 2. Changes since `250200c`

- **Signed statement.** Entries have integer coefficients. The unramified entry of (4, 2) is
  `(Unram.Q2.nu4.map Nat.cast, [[0, 0, 0, -2]])`, the LMFDB's x − 2. The checker still works with
  natural numbers; `Entry.ofNat` reads its lists as integers and `isGenerated_ofNat_iff`
  (`CompositeDegree.lean`) proves that this changes nothing.
- **One table.** Every pair is a row of `table`, stated with `IsCompletePair`. The earlier
  `IsCompleteTable` for lists of polynomials is renamed `IsCompleteListTable`; `deg n`,
  `complete n` of prime degree are renamed `polys n`, `completeList n`.
- **The link to `coeffs`** (new): `Enumeration/LinkChecker.lean` (73 lines, the test),
  `Enumeration/Link.lean` (794 lines, the proofs), `Enumeration/Cases/Q2E2F2/Link.lean` (data,
  generated), `Enumeration/tools/gen_link.py`.
- Generators: `gen_pairs.py` writes the table, `coeffs n` and `linked n`.

Lean files and tools: 8 modified, 4 new. The library is 9,696 lines of Lean **[measured]**.

## 3. How the data follow the LMFDB

- **Source.** Table `lf_fields`, columns `unram`, `eisen`, `coeffs`, `aut`, `c`; retrieved on
  20 November 2026. The generators write the data and `by decide +kernel`. Lean trusts nothing
  they compute: a wrong number makes the build fail.
- **Signs [measured].** Over all 1,393,286 rows: no `unram` has a negative coefficient; no
  `eisen` with e > 1 has one; every `eisen` with e = 1 is exactly x − p. The generators stop on a
  row that breaks this. No row does, so no source row is refused.
- **Classes with e > 1.** The entries are the checker's own lists read as integers, so the
  polynomial the checker accepted and the polynomial in the statement are the same list.
- **`coeffs`.** For e = 1 the generator checks that `coeffs` is ν, and for f = 1 that it is φ. For
  the 10 rows with (e, f) = (2, 2) it writes `coeffs` out, one line per field with its label.
- **Not checked by Lean:** that the lists in the files are the LMFDB's text. A reader compares
  `Enumeration/Cases/Q2E2F2/Check.lean`, `.../Link.lean`, `Enumeration/Cases/Q2E4/Check.lean`
  and `Enumeration/Unram/Q2.lean` with the database; each line carries the field's label.

## 4. The link for (e, f) = (2, 2): method

The LMFDB's polynomial g is not obtained from (ν, φ) by a formal identity. For 8 of the 10 rows
g is φ with t replaced by x and x by ν(x). For rows `2.2.2.4a2.1` and `2.2.2.4a2.2` that formula
gives the other row's `coeffs`. So the link needs a proof per row.

- **Data per row:** one element θ₀ of the ring of integers B of E = ℚ_2(ζ, x), modulo 2^6: four
  numbers.
- **Test (`linkOK`, kernel):** v(g(θ₀)) > 2·v(g′(θ₀)), v(ν(θ₀)) = 1, ν′(θ₀) a unit, g monic of
  degree e·f.
- **Proof (`Link.lean`), once for all rows:**
  1. The valuations computed on codes are valuations in B (`valExt_le`, `valExt_eq`).
  2. Newton's method gives a root θ of g in B (`exists_root_of_linkOK`). It uses
     `MassFormula.exists_isRoot` from the dependency and completeness of B for its maximal
     ideal (`isAdicComplete_maximalIdeal`, from `GeneralMassFormula.isAdicComplete_I`).
  3. ℚ_2(θ) = E (`exists_root_adjoin_eq`): Newton's method among the integers of K = ℚ_2(θ)
     gives a root of ν in K, so ζ ∈ K; the uniformizer ν(θ) ∈ K has degree at least e over
     ℚ_2(ζ).
  4. So g is the minimal polynomial of θ and is irreducible. Any other root of g is a conjugate
     of θ, and conjugation carries a field of the entry to a field of the entry
     (`isDefiningPoly_rel`).

## 5. Checks

- **[proved]** `lake build Enumeration` succeeds (9,008 jobs). No `sorry`, no `native_decide`,
  no `axiom` in the library.
- **[proved]** `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, for
  `table_complete`, `listTable_complete`, `Pairs.Q2.complete4`, `Pairs.Q2.linked4`,
  `exists_root_adjoin_eq`, and for the combined statement of section 1 written out for (4, 2).
- **[proved]** by `decide`, in a scratch file: the classes of `deg4` and `coeffs4` have 1, 10
  and 48 rows; the unramified entry is `([0, 0, 1, 1], [[0, 0, 0, -2]])` with `coeffs`
  `[1, 1, 0, 0, 1]`; row `2.2.2.4a2.1` is `([1, 1], [[0, 6], [2, 0]])` with `[3, 4, 5, 4, 1]`.
- **[measured]** Kernel: the link test for the 10 rows takes 1.3 s including 0.9 s of start-up,
  at start-up memory. `Link.lean` compiles in 20 s. The five pairs rebuild in under a minute.
- **[measured]** Negative tests of `linkOK`, all rejected: the two `a2` polynomials exchanged
  (and none of 4,096 candidate elements passes for the exchanged polynomial, while 128 pass for
  the right one); a wrong approximate root; a wrong coefficient; a wrong degree; a non-monic
  polynomial; lists of different lengths.
- **[measured]** A separate Python computation finds approximate roots of each of the 10
  polynomials only in the field of its own row. Their number is the LMFDB's automorphism count
  times 4^D, D the different exponent, as expected for that many exact roots.
- The scratch files for the last four items are not in the repository.

## 6. Limits and remaining work

- **Coverage of the link:** all 59 rows of (4, 2), and all rows of the four prime-degree pairs.
  Nothing beyond; extending it is a future goal (the user's reply 4).
- **Limits of the pilot's method.** `gen_link.py` finds θ₀ by a search that tries all p^f
  residues at each digit, which is fine for (2, 2) and not for large classes. The test uses the
  precision p^c of the class and needs e·c > 2·v(g′(θ)); this held for all 10 rows and is not
  guaranteed in general. `coeffs` with a negative coefficient is refused by the generator; none
  occurs in (4, 2), and the rest of the database is not checked for this.
- **The f = 1 entries** have ν = t + a as in the LMFDB (t + 1 for p = 2 and 3, t + 3 for p = 5).
- **Next, by the user's reply 6:** the packed irreducibility test and the tame power test; then a
  report of sizes and times before generating the 1,027 pairs coded `.` and the pairs
  (n, p) = (6, 2), (6, 3), (7, 7); the checker is frozen before any long run; B in the kernel;
  C and D by `native_decide`, with whole classes (e, f) as units, after checking in.

## 7. Addendum: what changed after this note was written

Sections 1–6 describe the checkpoint as it was reviewed for (n, p) = (4, 2). The statements of
section 1 are unchanged. Later on 20 November the following was added; details are in
`nov-19.md`, sections 15 and 16. All of it is uncommitted.

- **One assembly for a class [proved].** A class is complete if its list passes `classOK` and
  has root bounds (`ClassBound`, `Enumeration/RelIso.lean`). The trees give root bounds
  (`classBound_of_checkTargets`); so does the new power test for tame classes
  (`classBound_of_tameOK`, `Enumeration/Tame.lean`).
- **(n, p) = (4, 3) [proved]** by the power test: `Pairs.Q3.complete4`, 5 fields. The table has
  six rows and 110 fields. There is no `linked4` for (4, 3).
- **Rabin's test changed.** `irredOK` takes the inverses it needs as data
  (`Enumeration/Checker.lean`), and the class theorems take "ν is irreducible modulo p" as
  hypothesis. The unramified data of a prime is now two files, `Enumeration/Unram/Qp/Check.lean`
  and `Enumeration/Unram/Qp.lean`.
- **Packed numbers [proved].** The residue field 𝔽_p[t]/(ν) is used through an interface with a
  specification (`ResImpl.Sound`, `Enumeration/Irreducible.lean`). Two implementations meet it:
  lists (`listRes_sound`) and one natural number per element (`packedRes_sound`,
  `Enumeration/Packed.lean`). The generated files use the second.
- **Checks.** `lake build Enumeration` succeeds (9,019 jobs); the library is 11,120 lines of
  Lean. `#print axioms` gives the three standard axioms for `table_complete`,
  `Pairs.Q3.complete4`, `Pairs.Q2.linked4`, `packedRes_sound`, `classBound_of_tameOK_packed`.
  Negative tests of `tameOK` and of the new `irredOK` were rejected (listed in `nov-19.md`).
- **Numbers above that are now out of date:** section 2 (files and line count) and the job
  count in section 5.
