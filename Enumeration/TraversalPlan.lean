import Enumeration.TraversalCut
import Enumeration.SplitPlan

/-!
# Cuts for the traversal with rules: an untrusted tool

`Enumeration/TraversalCut.lean` checks the trees of a field in pieces, given a cut. This file
finds cuts, by running the checker's own functions as compiled code. It proves nothing and no
proof depends on it: a wrong cut makes a kernel check fail. The class generators
(`Enumeration/tools/gen_case.py`, `gen_rel.py`, options `--traversal` with `--budget`) run
`printCuts` and copy what it prints.

* `costR`: the number of children that the traversal computes below a node. The work of the
  kernel is in these: a root is a multiple of the listed polynomial, every other node is found
  by `child`.
* `planCut`: a cut of the trees below a list of nodes into pieces of at most `budget` children.
  Consecutive nodes go into one piece as long as the budget allows; a single node that costs
  more is cut at its children.
* `printCuts`: for every field of a class, the number of children computed in its trees, and a
  cut if they are more than the budget.
-/

namespace Enumeration

variable {σ : Type}

/-- The number of children that `exploreO` computes below a node. -/
def costR (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (R : Rules σ)
    (self : Nat) : Nat → Nat → Option (List σ) → Nat
  | 0, _, _ => 0
  | fuel + 1, m, x =>
    match kidsR Bs c e rows trie R self m [x] with
    | none => 0
    | some K => K.length + (K.map (costR Bs c e rows trie R self fuel (m + 1))).sum

/-- A cut of the trees below the nodes `N` of depth `m` into pieces of at most `budget`
children (more, for a node that cannot be cut). `own` is the cost of a node of `N` itself: `0`
for the roots, `1` for children. `none` if the traversal fails or a polynomial other than `self`
survives. -/
partial def planCut (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ)
    (R : Rules σ) (self budget own fuel m : Nat) (N : List (Option (List σ))) : Option Cut :=
  let costs := N.map fun x => own + costR Bs c e rows trie R self fuel m x
  let whole : Option Cut :=
    match collect (exploreO Bs c e rows trie R self fuel m) N with
    | some l => if l.all (· == self) then some (.piece l.length) else none
    | none => none
  if costs.sum ≤ budget then whole
  else if N.length ≤ 1 then
    match fuel, kidsR Bs c e rows trie R self m N with
    | fuel + 1, some K => (planCut Bs c e rows trie R self budget 1 fuel (m + 1) K).map .down
    | _, _ => whole
  else
    let rec groups : List Nat → List (Option (List σ)) → Option Cut
      | [], _ => whole
      | [_], N => planCut Bs c e rows trie R self budget own fuel m N
      | k :: ks, N =>
        match planCut Bs c e rows trie R self budget own fuel m (N.take k),
          groups ks (N.drop k) with
        | some a, some b => some (.seq k a b)
        | _, _ => none
    groups (groupByCost budget costs 0 0) N

/-- A cut as Lean text. -/
def Cut.text : Cut → String
  | .piece n => s!".piece {n}"
  | .seq k a b => s!".seq {k} ({a.text}) ({b.text})"
  | .down a => s!".down ({a.text})"

/-- Print, for each field `t` of `targets` (by default all the fields of the class), the number
of children computed in its trees: a line `WHOLE t children` if they fit in the budget, and
otherwise a line `CUT t children pieces text`, where `text` is a cut as a Lean term; or `FAIL t`
if no cut is found. -/
def printCuts (Bs : Base σ) (c e fuel : Nat) (R : Rules σ) (twists : List (σ → σ))
    (trie : Trie σ) (listed : List (List σ)) (budget : Nat)
    (targets : List Nat := List.range listed.length) : IO Unit := do
  for t in targets do
    let rows := pascalRows e [1]
    let roots := rootsR Bs e R twists (listed.getD t [])
    let nodes := (roots.map (costR Bs c e rows trie R t fuel 1)).sum
    if nodes ≤ budget then IO.println s!"WHOLE {t} {nodes}"
    else
      match planCut Bs c e rows trie R t budget 0 fuel 1 roots with
      | none => IO.println s!"FAIL {t}"
      | some C => IO.println s!"CUT {t} {nodes} {C.pieces} {C.text}"
    (← IO.getStdout).flush

end Enumeration
