import Lab.TravP
import Lab.NodeT

namespace Lab
open Enumeration

/-- `kidsC` with the table-driven `selTerms`. -/
def kidsCT (Bs : Base Nat) (c e : Nat) (cs : List (List (Nat × Nat × Nat))) (vchi : List Nat)
    (m : Nat) (chi : List Nat) (V : Nat) (T : Trie Nat) : List Nat :=
  if 2 ≤ c && V < e * c then
    let terms := NT.sel Bs e m V cs vchi chi
    let chiI := chi.getD (V % e) Bs.ops.zero
    let D := allowedDigits Bs e V T
    Bs.reps.filter fun g => D.contains (Bs.digit (predCodeT Bs terms chiI g) (V / e))
  else Bs.reps

def exploreCT (p c e : Nat) (cs : List (List (Nat × Nat × Nat))) (trie : Trie Nat) (self : Nat) :
    Nat → Nat → List Nat → List (List Nat) → Option (List Nat) × List (List Nat)
  | 0, _, _, ks => (none, ks)
  | fuel + 1, m, chi, ks =>
    let Bs := natBase p c
    let vchi := NT.vchiOf p c chi
    let W := NT.lb2 c e m cs vchi
    let V := min W.1 W.2
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then (some [], ks)
    else if ((W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
        (T.isOnly self || e * c ≤ V) then (some (T.indices (e * c + 1)), ks)
    else
      (kidsCT Bs c e cs vchi m chi V T).foldl (fun (acc : Option (List Nat) × List (List Nat)) gamma =>
        match acc.1 with
        | none => acc
        | some l =>
          if gamma == 0 then
            let r := exploreCT p c e cs trie self fuel (m + 1) chi acc.2
            (r.1.map (l ++ ·), r.2)
          else match acc.2 with
            | [] => (none, [])
            | chi' :: ks' =>
              if chi'.length == e && chi'.all (· < p ^ c) && Pk.childOK p c chi m gamma chi' then
                let r := exploreCT p c e cs trie self fuel (m + 1) chi' ks'
                (r.1.map (l ++ ·), r.2)
              else (none, ks')) (some [], ks)

def rootLeavesCT (p c e fuel : Nat) (cs : List (List (Nat × Nat × Nat))) (trie : Trie Nat)
    (self : Nat) (phi : List Nat) (ks : List (List Nat)) : Option (List Nat) :=
  let Bs := natBase p c
  let r := Bs.reps.tail.foldl (fun (acc : Option (List Nat) × List (List Nat)) d =>
    match acc.1 with
    | none => acc
    | some l =>
      let r := exploreCT p c e cs trie self fuel 1 (scalePoly Bs.ops e d 0 phi) acc.2
      (r.1.map (l ++ ·), r.2)) (some [], ks)
  if r.2.isEmpty then r.1 else none

end Lab
