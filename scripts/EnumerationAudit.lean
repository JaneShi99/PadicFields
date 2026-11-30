/-
# Audit of the enumeration libraries: the tables, their theorems, their axioms

Run from the project root, after `lake build Enumeration EnumerationNative`:

    lake env lean scripts/EnumerationAudit.lean

Every check is an error if it does not hold, so the command succeeds only if all of them hold.
It takes about two minutes; the process maps the compiled libraries, about 6 GB, of which
little is memory of its own. The checks:

1. **The statements** of the seven theorems on the tables, as Lean prints them.
2. **The counts**: the rows and the entries of `Enumeration.table` (1,050 pairs, 24,677
   entries), of `Enumeration.listTable` (10 pairs, 1,570 polynomials) and of
   `Enumeration.nativeTable` (8 pairs, 41 classes, 1,368,609 entries); 1,058 pairs and
   1,393,286 entries in all. An entry is what the notes call a field: one row of the LMFDB's
   list. What the theorems say of entries and of fields is in `Enumeration.lean`, under
   "What is counted".
3. **The axioms.** The theorems of the library `Enumeration` rest on `propext`,
   `Classical.choice` and `Quot.sound` and on nothing else (`tableKeys_table` on no axiom): no
   `sorry`, no `native_decide`. The two theorems on `nativeTable` rest on these three and on
   177 axioms of `native_decide`: exactly one for each of the 177 theorems `X.static` and
   `X.range k` of the 24 wild classes `X` that `nativeTheorems` lists, each with the name
   that `native_decide` gives it, and each stating `decide P = true` for the statement `P`
   of its theorem and nothing else.

Not checked here: what the definitions `IsCompleteTable`, `IsCompletePair`, `IsCompleteList`
say, which is read in `Enumeration/Statement.lean`; and that the lists are the LMFDB's, which
is how they were generated and is not a theorem.
-/
import EnumerationNative

/-! ## 1. The statements -/

/-- info: Enumeration.table_complete : Enumeration.IsCompleteTable Enumeration.table -/
#guard_msgs in #check @Enumeration.table_complete

/--
info: Enumeration.listTable_complete : Enumeration.IsCompleteListTable Enumeration.listTable
-/
#guard_msgs in #check @Enumeration.listTable_complete

/-- info: Enumeration.nativeTable_complete : Enumeration.IsCompleteTable Enumeration.nativeTable -/
#guard_msgs in #check @Enumeration.nativeTable_complete

/--
info: Enumeration.fullTable_complete : Enumeration.IsCompleteTable (Enumeration.table ++ Enumeration.nativeTable)
-/
#guard_msgs in #check @Enumeration.fullTable_complete

/-! The rows of the tables are those of the pairs `(n, p)` with `1 ≤ n ≤ 23` and `p < 200`
prime (`allPairs`), each pair once: the kernel table has all but `nativePairs`. -/

/--
info: Enumeration.tableKeys_table : Enumeration.tableKeys Enumeration.table =
  List.filter (fun k => !Enumeration.nativePairs.contains k) Enumeration.allPairs
-/
#guard_msgs (whitespace := lax) in #check @Enumeration.tableKeys_table

/--
info: Enumeration.tableKeys_fullTable : (Enumeration.tableKeys (Enumeration.table ++ Enumeration.nativeTable)).Perm
  Enumeration.allPairs
-/
#guard_msgs (whitespace := lax) in #check @Enumeration.tableKeys_fullTable

/--
info: Enumeration.perm_allPairs : (List.filter (fun k => !Enumeration.nativePairs.contains k) Enumeration.allPairs ++
      Enumeration.nativePairs).Perm
  Enumeration.allPairs
-/
#guard_msgs (whitespace := lax) in #check @Enumeration.perm_allPairs

open Lean Enumeration

/-! ## 2. The counts -/

/-- The number of entries of a table: every entry of every class of every row. -/
def entries (t : List (ℕ × ℕ × List (List Entry))) : ℕ :=
  (t.map fun r => (r.2.2.map List.length).sum).sum

#guard table.length == 1050
#guard entries table == 24677
#guard listTable.length == 10
#guard (listTable.map fun r => r.2.2.length).sum == 1570
#guard nativeTable.length == 8
#guard (nativeTable.map fun r => r.2.2.length).sum == 41
#guard entries nativeTable == 1368609
#guard (table ++ nativeTable).length == 1058
#guard entries (table ++ nativeTable) == 1393286
#guard allPairs.length == 1058

/-- The entries of the rows of the native table, pair by pair. -/
def nativeEntries : List (ℕ × ℕ × ℕ) :=
  nativeTable.map fun r => (r.1, r.2.1, (r.2.2.map List.length).sum)

#guard nativeEntries == [(16, 2, 890111), (18, 2, 2991), (20, 2, 314543), (22, 2, 8942),
  (18, 3, 130647), (21, 3, 10004), (20, 5, 7587), (21, 7, 3784)]

/-! ## 3. The axioms -/

/-- The three axioms that Mathlib uses everywhere. -/
def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A name that `native_decide` gives to its axiom for a theorem `T`:
`T._native.native_decide.ax_…`. -/
def isNative : Name → Bool
  | .str (.str (.str _ "_native") "native_decide") ax => ax.startsWith "ax_"
  | _ => false

/-- The axioms of `c` in three lists: the standard ones, those with a name of `native_decide`,
any other. -/
def axiomsOf (c : Name) : CoreM (List Name × List Name × List Name) := do
  let axs := (← collectAxioms c).toList
  return (axs.filter standard.contains, axs.filter isNative,
    axs.filter fun n => !standard.contains n && !isNative n)

/-- An error unless the axioms of `c` are exactly `expected`. -/
def kernelOnly (c : Name) (expected : List Name := standard) : CoreM Unit := do
  let (std, native, other) ← axiomsOf c
  unless native.isEmpty && other.isEmpty && std.length == expected.length
      && expected.all std.contains do
    throwError "{c}: the axioms are {std ++ native ++ other}, expected {expected}"
  IO.println s!"{c}: {std}"

/-- The wild classes of the 8 pairs of `nativeTable`, each with the number of its ranges. -/
def nativeClasses : List (Name × ℕ) :=
  [(`Q2E16, 28), (`Q2E8F2, 10), (`Q2E4F4, 2), (`Q2E2F8, 1),      -- (16, 2)
   (`Q2E18, 2), (`Q2E6F3, 2), (`Q2E2F9, 2),                      -- (18, 2)
   (`Q2E20, 12), (`Q2E10F2, 1), (`Q2E4F5, 16), (`Q2E2F10, 4),    -- (20, 2)
   (`Q2E22, 3), (`Q2E2F11, 6),                                   -- (22, 2)
   (`Q3E18, 8), (`Q3E9F2, 8), (`Q3E6F3, 2), (`Q3E3F6, 3),        -- (18, 3)
   (`Q3E21, 4), (`Q3E3F7, 12),                                   -- (21, 3)
   (`Q5E20, 4), (`Q5E10F2, 3), (`Q5E5F4, 8),                     -- (20, 5)
   (`Q7E21, 4), (`Q7E7F3, 8)]                                    -- (21, 7)

/-- The theorems proved by `native_decide`: for each class `X`, `Enumeration.X.static` (the
static checks) and `Enumeration.X.range k` for each of its ranges of fields. -/
def nativeTheorems : List Name :=
  nativeClasses.flatMap fun (x, r) =>
    (`Enumeration ++ x).str "static" ::
      (List.range r).map fun k => (`Enumeration ++ x).str s!"range{k + 1}"

#guard nativeClasses.length == 24
#guard (nativeClasses.map (·.2)).sum == 153
#guard nativeTheorems.length == 177

/-- The theorem after which `native_decide` names the axiom `T._native.native_decide.ax_…`. -/
def theoremOf (ax : Name) : Name := ax.getPrefix.getPrefix.getPrefix

/-- `ax` is an axiom, and it states `decide P = true` for the statement `P` of the theorem
after which it is named, and nothing else. -/
def statesItsTheorem (ax : Name) : CoreM Bool := do
  let some a := (← getEnv).find? ax | return false
  let some t := (← getEnv).find? (theoremOf ax) | return false
  let some (_, lhs, rhs) := a.type.eq? | return false
  return a.isAxiom && rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``Decidable.decide 2
    && lhs.getAppArgs[0]! == t.type

/-- An error unless the axioms of `c` are the three standard ones and, for each theorem of
`nativeTheorems`, exactly one axiom of `native_decide`, which states that theorem. -/
def nativeOnly (c : Name) : CoreM Unit := do
  let (std, native, other) ← axiomsOf c
  unless other.isEmpty && std.length == 3 do
    throwError "{c}: the axioms beside those of native_decide are {std ++ other}"
  let thms := native.map theoremOf
  unless thms.length == nativeTheorems.length && thms.all nativeTheorems.contains
      && nativeTheorems.all thms.contains do
    throwError "{c}: the axioms of native_decide are not one for each theorem of \
      `nativeTheorems`: {native.length} axioms; without an axiom: \
      {nativeTheorems.filter fun t => !thms.contains t}; not expected: \
      {native.filter fun n => !nativeTheorems.contains (theoremOf n)}"
  let wrong ← native.filterM fun n => return !(← statesItsTheorem n)
  unless wrong.isEmpty do
    throwError "{c}: axioms that do not state the theorem they are named after: {wrong}"
  IO.println s!"{c}: {std} and {native.length} axioms of native_decide, one for each theorem \
    of `nativeTheorems`, each stating its theorem"

#eval kernelOnly ``Enumeration.table_complete
#eval kernelOnly ``Enumeration.listTable_complete
#eval kernelOnly ``Enumeration.tableKeys_table []
#eval kernelOnly ``Enumeration.perm_allPairs
#eval kernelOnly ``Enumeration.tableKeys_nativeTable
#eval kernelOnly ``Enumeration.tableKeys_fullTable
#eval nativeOnly ``Enumeration.nativeTable_complete
#eval nativeOnly ``Enumeration.fullTable_complete
