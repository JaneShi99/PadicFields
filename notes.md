# Notes

Ideas and directions for the `Enumeration/` work that are not yet decided or costed. Decisions
are in `nov-19.md`, section 10. Open questions for the user are in `nov-20.md`.

## 20 November 2026: the D pairs, partial results on a subset

**From the user.** For the D pairs, rather than proving all of them, see whether partial results
about a subset of them can be proved.

The D pairs are (n, p) = (16, 2), (18, 3) and (20, 2), with 1,335,301 fields. No route in the
kernel finishes on the whole lists (`nov-19.md`, sections 6 and 7).

**Status.** An idea. Nothing is costed and nothing is started. Whether it replaces
`native_decide` for the D pairs or comes in addition is question 7 of `nov-20.md`.

**Three readings of "subset"** (Claude's, not checked in Lean and not decided):

1. **Whole classes (e, f).** The mass formula holds class by class, so one class of a D pair can
   be proved complete on its own, with the theorems the library has today. The unramified and
   tame classes are cheap. The largest class is the obstacle: in (16, 2), class (16, 1) holds
   765,088 of the 890,111 fields.
2. **One discriminant inside a class.** All fields of a class with a given discriminant exponent
   could be proved complete from Krasner's count of extensions by discriminant. That count is
   stated in `GeneralMassFormula/Krasner.lean` (`IsKrasnerCountByDisc`) but not proved: the file
   says the statements are definitions of propositions, not theorems. The proof is new work.
3. **Chosen fields, without completeness.** One tree per field already gives: the field lies in
   its class, it has at most the listed number of automorphisms, and it is isomorphic to no other
   listed field. This says "no repeats" for those fields, not "nothing missing".

**To do when this is taken up.** Count the fields per class and per discriminant in the three D
pairs. Cost each reading with the model of `nov-19.md`, section 6. Report to the user before any
run.

## 20 November 2026: plan for combining the methods (tame classes, packed arithmetic)

**From the user.** "If it makes sense to use a hybrid of methods, please think carefully and
proceed with plans, rather than an adhoc method."

**The plan (Claude's; being implemented).** Four layers. Each method plugs in at one layer and
nothing else is copied.

1. **Statement** (unchanged): `IsCompleteClass`, `IsCompletePair`, `IsCompleteTable`.
2. **Assembly of a class, proved once.** A class (e, f) is complete if
   - its list passes `classOK` (Eisenstein shape, discriminant exponents, mass), and
   - the list has *root bounds* (`ClassBound`): for each field t and each conjugate s of ζ, a
     bound N_s(j) on the roots of listed polynomial j, with N_s(j) = 0 for j ≠ t and the N_s(t)
     summing to at most the claimed automorphism count.

   Everything about isomorphisms, automorphisms, discriminants and the mass formula is derived
   from these two, whatever method produced the bounds.
3. **Methods that produce root bounds.**
   - *Tree* (wild classes, and small classes of any kind): `checkTargets`, as today.
   - *Power test* (tame classes, p ∤ e): the polynomials are x^e + p·a. A root of polynomial j
     in field t for the conjugate s forces χ(a_j) = χ(s·a_t), where χ(u) = u^((q−1)/g) in the
     residue field and g = gcd(e, q − 1); then there are at most g roots. One power per field.
   - The unramified class needs no root bounds: one field, irreducibility of ν modulo p.
4. **Arithmetic in the residue field 𝔽_p[t]/(ν), behind one interface** (`ResImpl`): used by
   the power test and by the irreducibility test. Two implementations with the same
   specification: lists of coefficients (simple, already proved) and packed numbers (fast).

**Which method for which class.** Unramified: irreducibility. Tame: power test, for every f
including f = 1 (ν = t + a). Wild: tree. The choice is by class, never inside a class.

**Order of work.** (a) Assembly against `ClassBound`, with the tree as its first instance, so
(4, 2) keeps working. (b) Power test with the list implementation; one small pair without wild
class end to end as the test. (c) Packed implementation. (d) Irreducibility test on the same
interface. (e) Report sizes and times before generating many pairs.

**State of the plan, end of 20 November.**

- (a) Done. `ClassBound` and `TwistBound` in `Enumeration/RelIso.lean`; `relComplete` and
  `isCompleteClass_rel` take root bounds from any method; the trees are the first instance
  (`classBound_of_checkTargets`); both methods start from one lemma (`exists_twistSetting`).
- (b) Done. `Enumeration/TameChecker.lean`, `Enumeration/Tame.lean`; the generator was
  `gen_tame.py` and is now part of `gen_pairs.py`.
  (n, p) = (4, 3) is proved with it (`Pairs.Q3.complete4`): class (2, 2) and class (4, 1), the
  latter over ν = t + 1.
- **[measured]** The three hardest tame classes, with the list implementation and all four
  checks each, in one file: (22, 199) class (2, 11), (22, 199) class (11, 2), (22, 197) class
  (22, 1): 16.8 s and 3.2 GB in the kernel. So the power test does not need packed arithmetic.
- **[measured]** The irreducibility test in the library (`irredOK`), p = 199: f = 12 takes 23 s
  and 6.4 GB; f = 23 takes 59 s and 13.3 GB; f = 20 ran out of memory at 13.6 GB. It computes
  one inverse by a power of size p^f for every proper divisor of f.
- (d) Done. `irredOK` takes the inverses as data and runs on the `ResImpl` interface. The class
  theorems take the irreducibility of ν itself. **[measured]** p = 199, f = 23 on lists: 25 s
  and 7.2 GB, still too much memory for a build that runs several files at once.
- (c) Done, because of that measurement. `packedRes` and `packedRes_sound`
  (`Enumeration/Packed.lean`). **[measured]** p = 199, f = 23: 1.2 s and 0.8 GB, start of Lean
  included. The generated files use packed numbers for both tests.
- (e) Samples measured for p = 3 and p = 199 (`nov-19.md`, section 16). The report and the
  layout of the bulk files go to the user before anything is generated.

**Ideas for the bulk files (Claude's; not decided, not built).**

1. One check file per prime for all its tame classes, not two files per class: about 230 files
   for the 1,027 pairs instead of about 4,900.
2. The conjugates modulo p² and their test `conjOK` once per (p, f), next to ν, not once per
   class: the same data is now repeated in every tame class with that f, and so is its
   kernel time.
3. A tame class given by the constants a of x^e + p·a only; the list of polynomials is then
   computed from them, as the trie is computed from the list.
4. The twists of the power test in the residue field on packed numbers, not on lists modulo
   p². This changes `Tame.lean`.

## 21 November 2026: a packed base for the classes with f > 1 (a test for later)

Kept by the user on 21 November as a potential test for the future. Not built, not measured.

- **What it would be.** A base of the tree checker in which an element of `ℤ_p[ζ] / p^c` is one
  number, as `packedRes` does for the residue field (`Enumeration/Packed.lean`), with a proof
  of `Base.Model` for it. The frozen checker takes any base, so it would not change.
- **Why.** **[measured]** In the kernel, the cost of a tree is the computation of the children
  (`child`), and for f > 1 that is arithmetic of the base on lists: one child of (12, 3) class
  (3, 4) takes about 0.5 s and 120 MB, and needs about 130 products of the base
  (`nov-19.md`, section 19).
- **Where it would count.** The 8 wild classes with f > 1 of the B pairs: 40% of the 869,339
  nodes.
- **The test to run first.** Time one piece of (12, 3) class (3, 4) in the kernel with packed
  operations and no proofs. Write the proof of `Base.Model` only if the gain is clear.
- **Not covered.** For f = 1 the base is already one number; the cost there is the number of
  operations of `child`.
