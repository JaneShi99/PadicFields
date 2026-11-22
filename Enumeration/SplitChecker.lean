import Enumeration.Checker

/-!
# The trees of a field, in pieces: computation

The tree of a field (`explore` in `Enumeration/Checker.lean`) is one computation, and the
memory that the kernel needs for it grows with the whole tree. Here the same tree is cut into
*levels*: the nodes at which a level stops are written down as data, and the next level starts
from them. Each piece is then a short computation that starts from written-out polynomials.

* `stopAt`: where `explore` stops at a node, with the survivors.
* `exploreTop d`: `explore`, cut at the relative depth `d`. It returns the number of leaves at
  which the field's own polynomial survives (and fails if another one survives), and the nodes
  that are left at the cut. `exploreTops`: the same for a list of nodes.
* `treeRoots`: the roots of the trees of a field, one for each automorphism of the base and each
  nonzero representative.
* `Level`: one level of a plan: its depth, how its work is grouped into slices (for each slice:
  the number of items that go in, the number of leaves found, the number of nodes that come
  out), and the nodes left after it. The items are the nodes of the level, or, in a level cut
  *by children*, the pairs of a node and a representative: a slice then computes some of the
  children of a node, and a piece can be smaller than a node with all its children.
* `childTop`: the work for one such pair. `childTasks`: the pairs, in the order of `explore`.
* `pieceOK`: the computation of one slice agrees with the plan. `planOK`: the bookkeeping of a
  plan (the slices cover the levels, nothing is left at the end, the leaves add up to the
  claimed number of automorphisms, and the depths fit in the fuel).

Nothing of the plan is trusted: `Enumeration/Split.lean` proves that these checks imply
`checkTargets` for the field. The plans are found by `Enumeration/SplitPlan.lean`.
-/

namespace Enumeration

variable {σ : Type}

/-- Where `explore` stops at the node of depth `m` with polynomial `chi`: `some l` with the
survivors `l`, or `none` if it goes on to the children. -/
def stopAt (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self m : Nat)
    (chi : List σ) : Option (List Nat) :=
  let V := levelBound Bs c e m rows chi
  let T := trie.lookup Bs c e V chi
  if T.isEmpty then some []
  else if T.maxD < m + 1 && (T.isOnly self || e * c ≤ V) then some (T.indices (e * c + 1))
  else none

/-- `some (n₁ + … + nₖ, l₁ ++ … ++ lₖ)` if `f aᵢ = some (nᵢ, lᵢ)` for all `i`, and `none`
otherwise. -/
def collect2 {α β : Type} (f : α → Option (Nat × List β)) : List α → Option (Nat × List β)
  | [] => some (0, [])
  | a :: as =>
    match f a, collect2 f as with
    | some x, some y => some (x.1 + y.1, x.2 ++ y.2)
    | _, _ => none

/-- A leaf with survivors `l`: their number, if they are all `self`. -/
def stopCount (self : Nat) (l : List Nat) : Option (Nat × List (Nat × List σ)) :=
  if l.all (· == self) then some (l.length, []) else none

/-- `explore`, cut at the relative depth `d`: the number of leaves reached at which `self`
survives, and the nodes `(depth, polynomial)` left at the cut. `none` if a check fails or if a
polynomial other than `self` survives at a leaf. -/
def exploreTop (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self : Nat) :
    Nat → Nat → List σ → Option (Nat × List (Nat × List σ))
  | 0, m, chi =>
    match stopAt Bs c e rows trie self m chi with
    | some l => stopCount self l
    | none => some (0, [(m, chi)])
  | d + 1, m, chi =>
    match stopAt Bs c e rows trie self m chi with
    | some l => stopCount self l
    | none =>
      collect2 (fun gamma =>
        match child Bs c e chi m gamma with
        | none => none
        | some chi' => exploreTop Bs c e rows trie self d (m + 1) chi') Bs.reps

/-- `exploreTop` for a list of nodes. -/
def exploreTops (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self d : Nat)
    (nodes : List (Nat × List σ)) : Option (Nat × List (Nat × List σ)) :=
  collect2 (fun n => exploreTop Bs c e rows trie self d n.1 n.2) nodes

/-- The roots of the trees of the field of `phi`: for each automorphism of the base (`twists`)
and each nonzero representative `δ`, the node of depth `1` of `δ π`. -/
def treeRoots (Bs : Base σ) (e : Nat) (twists : List (σ → σ)) (phi : List σ) :
    List (Nat × List σ) :=
  twists.flatMap fun tw => Bs.reps.tail.map fun delta => (1, scalePoly Bs.ops e delta 0 (phi.map tw))

/-- The work for the pair of a node and a representative `γ`, in a level cut by children: the
node goes on to its children, and its child for `γ` is explored to the relative depth `d`.
`none` if the node stops, or if a check fails. -/
def childTop (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self d : Nat)
    (x : (Nat × List σ) × σ) : Option (Nat × List (Nat × List σ)) :=
  match stopAt Bs c e rows trie self x.1.1 x.1.2 with
  | some _ => none
  | none =>
    match child Bs c e x.1.2 x.1.1 x.2 with
    | none => none
    | some chi' => exploreTop Bs c e rows trie self d (x.1.1 + 1) chi'

/-- The pairs of a node of `nodes` and a representative, in the order in which `explore` takes
the children. -/
def childTasks (Bs : Base σ) (nodes : List (Nat × List σ)) : List ((Nat × List σ) × σ) :=
  nodes.flatMap fun n => Bs.reps.map fun gamma => (n, gamma)

/-- One level of a plan. The nodes of the level are explored to the relative depth `d`, in
consecutive slices. The items of the slices are the nodes, or, if `byChild`, the pairs of a node
and a representative (`childTasks`). `slices` gives for each slice the number of items that go
in, the number of leaves found and the number of nodes left; `next` lists all the nodes left,
in order. -/
structure Level (σ : Type) where
  d : Nat
  byChild : Bool
  slices : List (Nat × Nat × Nat)
  next : List (Nat × List σ)

section

variable [BEq σ]

/-- The slice number `s` of a level with items `items`, each worked by `step`: its computation
gives the number of leaves and the nodes that the plan says. -/
def sliceOK {α : Type} (step : α → Option (Nat × List (Nat × List σ))) :
    List α → List (Nat × List σ) → List (Nat × Nat × Nat) → Nat → Bool
  | _, _, [], _ => true
  | items, next, (k, cnt, l) :: _, 0 => collect2 step (items.take k) == some (cnt, next.take l)
  | items, next, (k, _, l) :: rest, s + 1 => sliceOK step (items.drop k) (next.drop l) rest s

/-- The slice number `s` of the level `L` with nodes `nodes`. -/
def levelOK (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self : Nat)
    (nodes : List (Nat × List σ)) (L : Level σ) (s : Nat) : Bool :=
  if L.byChild then
    sliceOK (childTop Bs c e rows trie self (L.d - 1)) (childTasks Bs nodes) L.next L.slices s
  else sliceOK (fun n => exploreTop Bs c e rows trie self L.d n.1 n.2) nodes L.next L.slices s

/-- The piece number `i` of a plan, the slices being counted through the levels. -/
def pieceOK (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self : Nat) :
    List (Nat × List σ) → List (Level σ) → Nat → Bool
  | _, [], _ => true
  | nodes, L :: Ls, i =>
    if i < L.slices.length then levelOK Bs c e rows trie self nodes L i
    else pieceOK Bs c e rows trie self L.next Ls (i - L.slices.length)

end

/-- The slices of every level take all its items and give all the nodes of the next level, and
no node is left after the last level. `q` is the number of representatives; a level cut by
children has depth at least `1`. -/
def levelsOK (q : Nat) : List (Nat × List σ) → List (Level σ) → Bool
  | nodes, [] => nodes.isEmpty
  | nodes, L :: Ls =>
    (L.slices.map (·.1)).sum == (if L.byChild then nodes.length * q else nodes.length) &&
      (!L.byChild || decide (0 < q ∧ 0 < L.d)) &&
      (L.slices.map (·.2.2)).sum == L.next.length && levelsOK q L.next Ls

/-- **The bookkeeping of a plan** for a field with `w` claimed automorphisms, `q` being the
number of representatives: the levels fit together, the leaves found add up to `w`, the depths
fit in `fuel`, and there are `n` pieces. -/
def planOK (q : Nat) (nodes : List (Nat × List σ)) (plan : List (Level σ)) (fuel w n : Nat) :
    Bool :=
  levelsOK q nodes plan && ((plan.flatMap (·.slices)).map (·.2.1)).sum == w &&
    decide ((plan.map (·.d + 1)).sum ≤ fuel) && (plan.map (·.slices.length)).sum == n

end Enumeration
