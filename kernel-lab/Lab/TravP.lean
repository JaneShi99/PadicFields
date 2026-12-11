import Enumeration.RuleC
import Lab.Packed

/-! `exploreR` with `Rules.sc`, the child of a nonzero residue taken from a list of certificates
(in the order of the search) and checked by the packed `childOK`. Prototype for timing. -/

namespace Lab
open Enumeration

def exploreC (p c e : Nat) (rows : List (List Nat)) (trie : Trie Nat) (self : Nat) :
    Nat → Nat → List Nat → List (List Nat) → Option (List Nat) × List (List Nat)
  | 0, _, _, cs => (none, cs)
  | fuel + 1, m, chi, cs =>
    let Bs := natBase p c
    let W := levelBound2 Bs c e m rows chi
    let V := min W.1 W.2
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then (some [], cs)
    else if ((W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
        (T.isOnly self || e * c ≤ V) then (some (T.indices (e * c + 1)), cs)
    else
      (kidsC Bs c e m chi V T).foldl (fun (acc : Option (List Nat) × List (List Nat)) gamma =>
        match acc.1 with
        | none => acc
        | some l =>
          if gamma == 0 then
            let r := exploreC p c e rows trie self fuel (m + 1) chi acc.2
            (r.1.map (l ++ ·), r.2)
          else match acc.2 with
            | [] => (none, [])
            | chi' :: cs' =>
              if chi'.length == e && chi'.all (· < p ^ c) && Pk.childOK p c chi m gamma chi' then
                let r := exploreC p c e rows trie self fuel (m + 1) chi' cs'
                (r.1.map (l ++ ·), r.2)
              else (none, cs')) (some [], cs)

/-- The trees of `φ` from `δ = 1` (`p = 2`), all certificates used. -/
def rootLeavesC (p c e fuel : Nat) (trie : Trie Nat) (self : Nat) (phi : List Nat)
    (cs : List (List Nat)) : Option (List Nat) :=
  let r := exploreC p c e (pascalRows e [1]) trie self fuel 1 phi cs
  if r.2.isEmpty then r.1 else none

end Lab
