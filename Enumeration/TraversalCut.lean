import Enumeration.Traversal

/-!
# The trees of a field, in pieces: the traversal with rules

The check of a field by the traversal of `Enumeration/Traversal.lean` is one computation, and
the memory that the kernel needs for it grows with the whole tree. Here the same trees are cut
into pieces, each a computation of its own. Where to cut is said by a `Cut`, a small term; the
nodes at the cuts are computed again in each piece, not written down.

* `good self n`: the test of `checkTargetBy` on the leaves: all are `self`, and there are `n`.
* `exploreO`: `exploreR` at a node that may be missing (a child whose polynomial `child` does not
  find). `rootsR`: the roots of the trees of a field, in the order of `rootLeavesR`.
* `kidsR`: the children of a node at which `exploreR` does not stop.
* `Cut`: how the trees below a list of nodes are cut. `Cut.pieces`, `Cut.leaves`: the number of
  its pieces, and of the leaves that it claims. `Cut.fits`: the bookkeeping for a field.
* `pieceR`: the computation of one piece of a cut.

Nothing of a cut is trusted: `checkTargetsBy_of_cut` in `Enumeration/TraversalSpec.lean` proves
that the pieces give `checkTargetsBy` for the field. The cuts are found by
`Enumeration/TraversalPlan.lean`.
-/

namespace Enumeration

variable {σ : Type}

/-- The leaves are all `self`, and there are `n` of them. -/
def good (self n : Nat) : Option (List Nat) → Bool
  | none => false
  | some l => l.all (· == self) && l.length == n

/-- `exploreR` at a node that may be missing. -/
def exploreO (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (R : Rules σ)
    (self fuel m : Nat) : Option (List σ) → Option (List Nat)
  | none => none
  | some chi => exploreR Bs c e rows trie R self fuel m chi

/-- The roots of the trees of the field of `phi`, in the order of `rootLeavesR`: for each
automorphism of the base (`twists`) and each unit multiple `δ` of the rules, the node of depth
`1` of `δ π`. -/
def rootsR (Bs : Base σ) (e : Nat) (R : Rules σ) (twists : List (σ → σ)) (phi : List σ) :
    List (Option (List σ)) :=
  twists.flatMap fun tw =>
    (R.firsts (phi.map tw)).map fun delta => some (scalePoly Bs.ops e delta 0 (phi.map tw))

/-- If `N` is one node, of depth `m`, at which `exploreR` does not stop: its children, in the
order of `exploreR`. `none` otherwise. -/
def kidsR (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (R : Rules σ)
    (self m : Nat) : List (Option (List σ)) → Option (List (Option (List σ)))
  | [some chi] =>
    let W := levelBound2 Bs c e m rows chi
    let V := min W.1 W.2
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then none
    else if ((R.useS && W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
        (T.isOnly self || e * c ≤ V) then none
    else some ((R.kids m chi V T).map (child Bs c e chi m))
  | _ => none

/-- How the trees below a list of nodes are cut into pieces. -/
inductive Cut where
  /-- one piece: the trees below all the nodes, with `n` leaves -/
  | piece (n : Nat)
  /-- the first `k` nodes are cut by `a`, the others by `b` -/
  | seq (k : Nat) (a b : Cut)
  /-- one node, at which the traversal does not stop: its children are cut by `a` -/
  | down (a : Cut)

/-- The number of pieces of a cut. -/
def Cut.pieces : Cut → Nat
  | piece _ => 1
  | seq _ a b => a.pieces + b.pieces
  | down a => a.pieces

/-- The number of leaves that a cut claims. -/
def Cut.leaves : Cut → Nat
  | piece n => n
  | seq _ a b => a.leaves + b.leaves
  | down a => a.leaves

/-- **The bookkeeping of a cut** for a field with `w` claimed automorphisms: the leaves add up
to `w`, and there are `n` pieces. -/
def Cut.fits (C : Cut) (w n : Nat) : Bool := C.leaves == w && C.pieces == n

/-- The piece number `i` of the cut `C` of the trees below the nodes `N` of depth `m`: its
computation gives the leaves that the cut says, all of them `self`. -/
def pieceR (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (R : Rules σ)
    (self : Nat) : Cut → Nat → Nat → List (Option (List σ)) → Nat → Bool
  | .piece n, fuel, m, N, _ => good self n (collect (exploreO Bs c e rows trie R self fuel m) N)
  | .seq k a b, fuel, m, N, i =>
    if i < a.pieces then pieceR Bs c e rows trie R self a fuel m (N.take k) i
    else pieceR Bs c e rows trie R self b fuel m (N.drop k) (i - a.pieces)
  | .down _, 0, _, _, _ => false
  | .down a, fuel + 1, m, N, i =>
    match kidsR Bs c e rows trie R self m N with
    | none => false
    | some K => pieceR Bs c e rows trie R self a fuel (m + 1) K i

end Enumeration
