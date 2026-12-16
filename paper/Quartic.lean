import Enumeration.Cases.Q2E2F2.Check
import Enumeration.Cases.Q2E4.Check
import Enumeration.RuleC

/-!
Reading aid for the quartic example in Walkthrough.md.

After the imports have been built, run `lake env lean paper/Quartic.lean`.
These are small diagnostic evaluations. No table theorem depends on this file.
-/

namespace QuarticExample
open Enumeration Enumeration.Q2E2F2

-- The class (2, 2) of (n, p) = (4, 2). A code [a, b] stands for a ζ + b.
def base := grBase 2 6 Unram.Q2.nu2
def target := listed.getD 0 []

#guard Unram.Q2.nu2 == [1, 1]
#guard target == [[0, 2], [0, 0]]
#guard conjs == [[1, 0], [63, 63]]
#guard base.reps == [[0, 0], [0, 1], [1, 0], [1, 1]]

-- Compute the bound V and the indices below the corresponding trie prefix.
def node (m : Nat) (chi : List (List Nat)) :=
  let v := levelBound base 6 2 m (pascalRows 2 [1]) chi
  (v, trie.lookup base 6 2 v chi)

def lookupRow (m : Nat) (chi : List (List Nat)) :=
  let (v, t) := node m chi
  (v, t.indices (2 * 6 + 1))

def firstLevel := base.reps.tail.map fun d =>
  lookupRow 1 (scalePoly base.ops 2 d 0 target)

-- Follow the zero child at each step. Its polynomial stays equal to target.
def children (m : Nat) := base.reps.map fun g =>
  (child base 6 2 target m g).map (lookupRow (m + 1))

#guard firstLevel == [(4, [0,1,2,3,4,5]), (4, []), (4, [])]
#guard children 1 == [some (6, [0,1]), some (6, []), some (6, []), some (6, [])]
#guard children 2 == [some (7, [0]), some (7, [0]), some (7, []), some (7, [])]
#eval firstLevel
#eval children 1
#eval children 2

-- Walk the entire tree, once for each choice of the base conjugate.
def results := conjs.map fun s =>
  rootLeaves base 6 2 32 trie 0 (target.map (twist base.ops s))
#guard results == [some [0,0], some [0,0]]
#eval results

-- Illustrate what rule C would keep. The actual proof here uses the original checker.
def kept (m : Nat) :=
  let (v, t) := node m target
  kidsC base 6 2 m target v t
#guard kept 1 == [[0,0]]
#guard kept 2 == [[0,0], [0,1]]
#eval (kept 1, kept 2)

-- Inputs to the mass calculation, in zero-based order.
def bounds := listed.map (discExp base 6 2)
#guard bounds == [3,3,3,3,3,3,2,2,2,2]
#guard ws == [4,4,4,4,2,2,4,4,2,2]
#guard massOK 4 2 2 ws bounds
#eval bounds.zip ws

-- How many unordered comparisons would remain within equal (e, f, D) groups?
-- Use the checker values D for this illustration. The unramified singleton adds zero.
def groupSizes (ds : List Nat) := ds.eraseDups.map fun d => ds.count d
def comparisons (ds : List Nat) :=
  ((groupSizes ds).map fun k => k * (k - 1) / 2).sum
def totalBounds := Q2E4.listed.map (discExp (natBase 2 8) 8 4)
#guard comparisons bounds == 21
#guard comparisons totalBounds == 277
#eval (groupSizes bounds, groupSizes totalBounds, comparisons bounds + comparisons totalBounds)

end QuarticExample
