import Enumeration.Checker

/-!
# The traversal with rules

A second search of the tree of `Enumeration/Checker.lean`, for the kernel. It visits the nodes of
`explore` and `rootLeaves`, with three rules that cut the tree:

* **Rule S** (built in, switched by `Rules.useS`): a node is a leaf where the terms with `j = 1`
  of the level bound have a smaller weight than the terms with `j ≥ 2`, and that weight is below
  the precision. `levelBound2` computes the two weights `(W₁, W₂)`; `levelBound` is their minimum.
  The search then stops at the largest slope of the ramification polygon, not at the different
  exponent.
* **Rule C** (`Rules.kids`): the residues to expand at a node.
* **Rule U** (`Rules.firsts`): the unit multiples to start from.

`Rules.sOnly` is rule S alone: every residue and every unit multiple, as in the checker.
`checkTargetBy` and `checkTargetsBy` are `checkTarget` and `checkTargets` for any function that
returns the leaves of a tree, so that a class file states one check per field.

This file has no proofs and imports only the checker. The proofs are in
`Enumeration/TraversalSpec.lean` (the code), `Enumeration/RuleS.lean` (rule S) and
`Enumeration/TraversalTree.lean` (soundness, for sound rules).
-/

namespace Enumeration

variable {σ : Type}

/-- `rowBound` with two minima: the terms with `j = 1` go into `w1`, those with `j ≥ 2` into
`w2`. -/
def rowBound2 (Bs : Base σ) (e m i : Nat) (a : σ) : Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], w1, w2 => (w1, w2)
  | j, b :: bs, w1, w2 =>
    let t := e * Bs.vp (Bs.ops.nsmul b a) + (i - j) + (m + 1) * j
    if j == 1 then rowBound2 Bs e m i a (j + 1) bs (min w1 t) w2
    else rowBound2 Bs e m i a (j + 1) bs w1 (min w2 t)

/-- `levelBoundAux` with the two minima of `rowBound2`. -/
def levelBound2Aux (Bs : Base σ) (e m : Nat) :
    Nat → List σ → List (List Nat) → Nat → Nat → Nat × Nat
  | _, [], _, w1, w2 => (w1, w2)
  | _, _ :: _, [], w1, w2 => (w1, w2)
  | i, a :: as, r :: rs, w1, w2 =>
    let x := rowBound2 Bs e m i a 1 r.tail w1 w2
    levelBound2Aux Bs e m (i + 1) as rs x.1 x.2

/-- The level bound in two parts `(W₁, W₂)`: the least weight of the terms with `j = 1` and of
the terms with `j ≥ 2`, each capped at `e * c`. Their minimum is `levelBound`
(`min_levelBound2`). -/
def levelBound2 (Bs : Base σ) (c e m : Nat) (rows : List (List Nat)) (chi : List σ) : Nat × Nat :=
  levelBound2Aux Bs e m 0 (chi ++ [Bs.ops.one]) rows (e * c) (e * c)

/-- The rules of the traversal. A set of rules is a value of this structure. -/
structure Rules (σ : Type) where
  /-- the leaf of rule S -/
  useS : Bool
  /-- the residues `γ` to expand at a node `(m, χ)` with level `V` and lookup `T` (rule C) -/
  kids : Nat → List σ → Nat → Trie σ → List σ
  /-- the unit multiples `δ` to start from, for the polynomial `φ` (rule U) -/
  firsts : List σ → List σ

/-- Rule S alone: every residue, every unit multiple. -/
def Rules.sOnly (Bs : Base σ) : Rules σ where
  useS := true
  kids := fun _ _ _ _ => Bs.reps
  firsts := fun _ => Bs.reps.tail

/-- No rule: the traversal is then `explore` and `rootLeaves` (`exploreR_none`). -/
def Rules.none (Bs : Base σ) : Rules σ := { Rules.sOnly Bs with useS := false }

/-- `explore` with rules. At the node `(m, χ)` with level `V = min W₁ W₂` and lookup `T`: no
leaf if `T` is empty; the leaves of `T` if the node is a leaf, by rule S (`W₁ < W₂` and
`W₁ < e * c`) or by the different exponents (`T.maxD < m + 1`), and the precision allows it;
otherwise the children of the residues `R.kids m χ V T`. -/
def exploreR (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (R : Rules σ)
    (self : Nat) : Nat → Nat → List σ → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, m, chi =>
    let W := levelBound2 Bs c e m rows chi
    let V := min W.1 W.2
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then some []
    else if ((R.useS && W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
        (T.isOnly self || e * c ≤ V) then some (T.indices (e * c + 1))
    else
      collect (fun gamma =>
        match child Bs c e chi m gamma with
        | none => none
        | some chi' => exploreR Bs c e rows trie R self fuel (m + 1) chi') (R.kids m chi V T)

/-- `rootLeaves` with rules: the trees of `δ · φ` for the unit multiples `δ` of
`R.firsts φ`. -/
def rootLeavesR (Bs : Base σ) (c e fuel : Nat) (trie : Trie σ) (R : Rules σ) (self : Nat)
    (phi : List σ) : Option (List Nat) :=
  collect (fun delta =>
    exploreR Bs c e (pascalRows e [1]) trie R self fuel 1 (scalePoly Bs.ops e delta 0 phi))
    (R.firsts phi)

/-- `checkTarget` for any function `leaves` that maps a field number and a polynomial to the
leaves of its tree. -/
def checkTargetBy (leaves : Nat → List σ → Option (List Nat)) (twists : List (σ → σ))
    (listed : List (List σ)) (w t : Nat) : Bool :=
  match collect (fun tw => leaves t ((listed.getD t []).map tw)) twists with
  | none => false
  | some l => l.all (· == t) && l.length == w

/-- `checkTargets` for any function `leaves`. -/
def checkTargetsBy (leaves : Nat → List σ → Option (List Nat)) (twists : List (σ → σ))
    (listed : List (List σ)) : Nat → List Nat → Bool
  | _, [] => true
  | t, w :: ws =>
    checkTargetBy leaves twists listed w t && checkTargetsBy leaves twists listed (t + 1) ws

end Enumeration
