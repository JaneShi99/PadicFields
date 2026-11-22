import Enumeration.SplitChecker

/-!
# Plans for the trees in pieces: an untrusted tool

`Enumeration/SplitChecker.lean` checks a tree in pieces, given a plan: where to cut, and the
nodes at the cuts. This file finds such plans, by running the checker's own functions as
compiled code. It proves nothing and no proof depends on it: a wrong plan makes a kernel check
fail. The class generators (`Enumeration/tools/gen_case.py`, `gen_rel.py`, option `--budget`)
run `printPlans` and copy what it prints.

* `costTop`: the number of nodes that `exploreTop` visits.
* `planLevels`: the levels of a plan. A level explores its nodes as deep as the costliest of
  them allows within the budget (at least one step), and groups consecutive nodes into slices
  of at most that cost. If one node with its children is already more than the budget, the
  level is cut by children: a slice then computes at most `budget` children.
* `printPlans`: the plan of every field of a class, as Lean text.
* `printSizes`: the number of nodes of the trees of every field.
-/

namespace Enumeration

variable {σ : Type}

/-- The number of nodes that `exploreTop` visits. -/
def costTop (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self : Nat) :
    Nat → Nat → List σ → Nat
  | 0, _, _ => 1
  | d + 1, m, chi =>
    match stopAt Bs c e rows trie self m chi with
    | some _ => 1
    | none =>
      1 + (Bs.reps.map fun gamma =>
        match child Bs c e chi m gamma with
        | none => 0
        | some chi' => costTop Bs c e rows trie self d (m + 1) chi').sum

/-- Consecutive groups of total cost at most `budget` (a group has at least one element). -/
def groupByCost (budget : Nat) : List Nat → Nat → Nat → List Nat
  | [], k, _ => if k = 0 then [] else [k]
  | x :: xs, k, acc =>
    if k = 0 ∨ acc + x ≤ budget then groupByCost budget xs (k + 1) (acc + x)
    else k :: groupByCost budget xs 1 x

/-- The slices of a level with items `items`, each worked by `step`: each slice with its number
of items, its number of leaves and the number of nodes it leaves; and the nodes left. -/
def planSlices {α : Type} (step : α → Option (Nat × List (Nat × List σ))) :
    List Nat → List α → Option (List (Nat × Nat × Nat) × List (Nat × List σ))
  | [], _ => some ([], [])
  | k :: ks, items =>
    match collect2 step (items.take k), planSlices step ks (items.drop k) with
    | some (cnt, F), some (sl, next) => some ((k, cnt, F.length) :: sl, F ++ next)
    | _, _ => none

/-- The levels of a plan for the trees below `nodes`. The first level may have depth `0` (it
then only sorts out the nodes at which `explore` stops); the others have depth at least `1`,
and their nodes do not stop. Such a level is cut by children if one node with its children costs
more than the budget. -/
partial def planLevels (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ)
    (self budget : Nat) (first : Bool) (nodes : List (Nat × List σ)) : Option (List (Level σ)) :=
  if nodes.isEmpty then some []
  else
    let cost := fun d => (nodes.map fun n => costTop Bs c e rows trie self d n.1 n.2)
    let maxCost := fun d => (cost d).foldl max 0
    let rec pick (d : Nat) : Nat :=
      if d ≥ 64 then d
      else if maxCost (d + 1) ≤ budget ∧ (cost (d + 1)).sum > (cost d).sum then pick (d + 1)
      else d
    let d := if first then pick 0 else pick 1
    let byChild := !first && d == 1 && maxCost 1 > budget
    let slices :=
      if byChild then
        let tasks := childTasks Bs nodes
        planSlices (childTop Bs c e rows trie self 0) (groupByCost budget (tasks.map fun _ => 1) 0 0)
          tasks
      else
        planSlices (fun n => exploreTop Bs c e rows trie self d n.1 n.2)
          (groupByCost budget (cost d) 0 0) nodes
    match slices with
    | none => none
    | some (sl, next) =>
      match planLevels Bs c e rows trie self budget false next with
      | none => none
      | some Ls => some (⟨d, byChild, sl, next⟩ :: Ls)

/-- The plan of a level as Lean text. -/
def levelText [ToString σ] (L : Level σ) : String :=
  let slices := ", ".intercalate (L.slices.map fun x => s!"({x.1}, {x.2.1}, {x.2.2})")
  s!"⟨{L.d}, {L.byChild}, [{slices}], {L.next}⟩"

/-- Print, for each field `t` of `targets` (by default all the fields of the class), a line
`PLAN t pieces levels text`, where `text` is the plan as a Lean term; or `FAIL t` if no plan is
found. -/
def printPlans [ToString σ] (Bs : Base σ) (c e : Nat) (twists : List (σ → σ)) (trie : Trie σ)
    (listed : List (List σ)) (budget : Nat) (targets : List Nat := List.range listed.length) :
    IO Unit := do
  for t in targets do
    let roots := treeRoots Bs e twists (listed.getD t [])
    match planLevels Bs c e (pascalRows e [1]) trie t budget true roots with
    | none => IO.println s!"FAIL {t}"
    | some plan =>
      let pieces := (plan.map (·.slices.length)).sum
      let text := ", ".intercalate (plan.map levelText)
      IO.println s!"PLAN {t} {pieces} {plan.length} [{text}]"

/-- Print, for each field `t` of the class, a line `SIZE t nodes leaves`: the number of nodes of
its trees and the number of leaves at which it survives; `leaves` is `FAIL` if `explore` fails
within `fuel` or another polynomial survives. This is the size of the kernel's work, counted
before any of it is done. -/
def printSizes (Bs : Base σ) (c e fuel : Nat) (twists : List (σ → σ)) (trie : Trie σ)
    (listed : List (List σ)) : IO Unit := do
  for t in List.range listed.length do
    let roots := treeRoots Bs e twists (listed.getD t [])
    let rows := pascalRows e [1]
    let nodes := (roots.map fun r => costTop Bs c e rows trie t fuel r.1 r.2).sum
    let leaves := match exploreTops Bs c e rows trie t fuel roots with
      | some (cnt, []) => toString cnt
      | _ => "FAIL"
    IO.println s!"SIZE {t} {nodes} {leaves}"
    (← IO.getStdout).flush

end Enumeration
