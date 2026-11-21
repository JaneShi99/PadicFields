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
* `Level`: one level of a plan: its depth, how its nodes are grouped into slices (for each
  slice: the number of nodes that go in, the number of leaves found, the number of nodes that
  come out), and the nodes left after it.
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

/-- One level of a plan. The nodes of the level are explored to the relative depth `d`, in
consecutive slices; `slices` gives for each slice the number of nodes that go in, the number of
leaves found and the number of nodes left; `next` lists all the nodes left, in order. -/
structure Level (σ : Type) where
  d : Nat
  slices : List (Nat × Nat × Nat)
  next : List (Nat × List σ)

section

variable [BEq σ]

/-- The slice number `s` of a level with nodes `nodes`: its computation gives the number of
leaves and the nodes that the plan says. -/
def sliceOK (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self d : Nat) :
    List (Nat × List σ) → List (Nat × List σ) → List (Nat × Nat × Nat) → Nat → Bool
  | _, _, [], _ => true
  | nodes, next, (k, cnt, l) :: _, 0 =>
    exploreTops Bs c e rows trie self d (nodes.take k) == some (cnt, next.take l)
  | nodes, next, (k, _, l) :: rest, s + 1 =>
    sliceOK Bs c e rows trie self d (nodes.drop k) (next.drop l) rest s

/-- The piece number `i` of a plan, the slices being counted through the levels. -/
def pieceOK (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self : Nat) :
    List (Nat × List σ) → List (Level σ) → Nat → Bool
  | _, [], _ => true
  | nodes, L :: Ls, i =>
    if i < L.slices.length then sliceOK Bs c e rows trie self L.d nodes L.next L.slices i
    else pieceOK Bs c e rows trie self L.next Ls (i - L.slices.length)

end

/-- The slices of every level take all its nodes and give all the nodes of the next level, and
no node is left after the last level. -/
def levelsOK : List (Nat × List σ) → List (Level σ) → Bool
  | nodes, [] => nodes.isEmpty
  | nodes, L :: Ls =>
    (L.slices.map (·.1)).sum == nodes.length && (L.slices.map (·.2.2)).sum == L.next.length &&
      levelsOK L.next Ls

/-- **The bookkeeping of a plan** for a field with `w` claimed automorphisms: the levels fit
together, the leaves found add up to `w`, the depths fit in `fuel`, and there are `n` pieces. -/
def planOK (nodes : List (Nat × List σ)) (plan : List (Level σ)) (fuel w n : Nat) : Bool :=
  levelsOK nodes plan && ((plan.flatMap (·.slices)).map (·.2.1)).sum == w &&
    decide ((plan.map (·.d + 1)).sum ≤ fuel) && (plan.map (·.slices.length)).sum == n

end Enumeration
