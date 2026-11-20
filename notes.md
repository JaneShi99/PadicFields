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
