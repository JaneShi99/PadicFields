import Lab.TravPT
import Lab.PackedG

/-! Kernel traversals with rule U at the first level (only the `δ` whose first digit
`δ^e a₀ / p mod p` lies in the class's first digits `De`).
* `rootLeavesCTU`: f = 1, packed children from certificates, table bookkeeping.
* `checkG`: any base, children from the frozen `child`, table bookkeeping; for f > 1. -/

namespace Lab
open Enumeration

def rootLeavesCTU (p c e fuel : Nat) (cs : List (List (Nat × Nat × Nat))) (De : List Nat)
    (trie : Trie Nat) (self : Nat) (phi : List Nat) (ks : List (List Nat)) : Option (List Nat) :=
  let Bs := natBase p c
  let a0 := phi.headD 0
  let r := (Bs.reps.tail.filter fun d => De.contains (Bs.digit (Bs.ops.mul a0 (pw Bs.ops d e)) 1)).foldl
    (fun (acc : Option (List Nat) × List (List Nat)) d =>
      match acc.1 with
      | none => acc
      | some l =>
        let r := exploreCT p c e cs trie self fuel 1 (scalePoly Bs.ops e d 0 phi) acc.2
        (r.1.map (l ++ ·), r.2)) (some [], ks)
  if r.2.isEmpty then r.1 else none

namespace G
variable {σ : Type}

def vchiOf (Bs : Base σ) (chi : List σ) : List Nat := (chi ++ [Bs.ops.one]).map Bs.vp

def sel (Bs : Base σ) (e m V : Nat) (cs : List (List (Nat × Nat × Nat))) (vchi : List Nat)
    (chi : List σ) : List (Nat × σ) :=
  let negc0 := Bs.ops.sub Bs.ops.zero (chi.headD Bs.ops.zero)
  let rec go : Nat → List (List (Nat × Nat × Nat)) → List Nat → List σ → List (Nat × σ) →
      List (Nat × σ)
    | _, [], _, _, acc => acc
    | _, _, [], _, acc => acc
    | _, _, _, [], acc => acc
    | r, cr :: crs, _ :: vrs, a :: as, acc =>
      go (r + 1) crs vrs as (cr.foldl (fun acc (t : Nat × Nat × Nat) =>
        let d := Bs.ops.nsmul t.2.2 a
        let v := Bs.vp d
        if e * v + (r - t.1) + (m + 1) * t.1 == V then
          (t.1, Bs.ops.mul d (pw Bs.ops negc0 (V / e - v))) :: acc
        else acc) acc)
  go 0 cs vchi (chi ++ [Bs.ops.one]) []

def kids (Bs : Base σ) (c e : Nat) (cs : List (List (Nat × Nat × Nat))) (vchi : List Nat)
    (m : Nat) (chi : List σ) (V : Nat) (T : Trie σ) : List σ :=
  if 2 ≤ c && V < e * c then
    let terms := sel Bs e m V cs vchi chi
    let chiI := chi.getD (V % e) Bs.ops.zero
    let D := allowedDigits Bs e V T
    Bs.reps.filter fun g => D.contains (Bs.digit (predCodeT Bs terms chiI g) (V / e))
  else Bs.reps

def explore (Bs : Base σ) (c e : Nat) (cs : List (List (Nat × Nat × Nat))) (trie : Trie σ)
    (self : Nat) : Nat → Nat → List σ → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, m, chi =>
    let vchi := vchiOf Bs chi
    let W := NT.lb2 c e m cs vchi
    let V := min W.1 W.2
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then some []
    else if ((W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
        (T.isOnly self || e * c ≤ V) then some (T.indices (e * c + 1))
    else
      collect (fun gamma =>
        match child Bs c e chi m gamma with
        | none => none
        | some chi' => explore Bs c e cs trie self fuel (m + 1) chi') (kids Bs c e cs vchi m chi V T)

def rootLeaves (Bs : Base σ) (c e fuel : Nat) (cs : List (List (Nat × Nat × Nat))) (De : List Nat)
    (trie : Trie σ) (self : Nat) (phi : List σ) : Option (List Nat) :=
  let a0 := phi.headD Bs.ops.zero
  collect (fun delta => explore Bs c e cs trie self fuel 1 (scalePoly Bs.ops e delta 0 phi))
    (Bs.reps.tail.filter fun d => De.contains (Bs.digit (Bs.ops.mul a0 (pw Bs.ops d e)) 1))

/-- The leaves of the trees of all twists of `phi`, for the base `grBase p c nu`. -/
def checkG (p c : Nat) (nu : List Nat) (e fuel : Nat) (cs : List (List (Nat × Nat × Nat)))
    (De : List Nat) (trie : Trie (List Nat)) (self : Nat) (conjs : List (List Nat))
    (phi : List (List Nat)) : Option (List Nat) :=
  let Bs := grBase p c nu
  collect (fun s => rootLeaves Bs c e fuel cs De trie self (phi.map (twist Bs.ops s))) conjs

/-- `explore` over `grBase p c nu` with the children of `γ ≠ 0` from certificates, checked by
`PkG.childOK`. -/
def exploreC (p c : Nat) (nu : List Nat) (e : Nat) (cs : List (List (Nat × Nat × Nat)))
    (trie : Trie (List Nat)) (self : Nat) :
    Nat → Nat → List (List Nat) → List (List (List Nat)) →
      Option (List Nat) × List (List (List Nat))
  | 0, _, _, ks => (none, ks)
  | fuel + 1, m, chi, ks =>
    let Bs := grBase p c nu
    let vchi := vchiOf Bs chi
    let W := NT.lb2 c e m cs vchi
    let V := min W.1 W.2
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then (some [], ks)
    else if ((W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
        (T.isOnly self || e * c ≤ V) then (some (T.indices (e * c + 1)), ks)
    else
      (kids Bs c e cs vchi m chi V T).foldl
        (fun (acc : Option (List Nat) × List (List (List Nat))) gamma =>
        match acc.1 with
        | none => acc
        | some l =>
          if Bs.ops.isZero gamma then
            let r := exploreC p c nu e cs trie self fuel (m + 1) chi acc.2
            (r.1.map (l ++ ·), r.2)
          else match acc.2 with
            | [] => (none, [])
            | chi' :: ks' =>
              if chi'.length == e && chi'.all Bs.ok && PkG.childOK p c nu chi m gamma chi' then
                let r := exploreC p c nu e cs trie self fuel (m + 1) chi' ks'
                (r.1.map (l ++ ·), r.2)
              else (none, ks')) (some [], ks)

def checkGC (p c : Nat) (nu : List Nat) (e fuel : Nat) (cs : List (List (Nat × Nat × Nat)))
    (De : List Nat) (trie : Trie (List Nat)) (self : Nat) (conjs : List (List Nat))
    (phi : List (List Nat)) (ks : List (List (List Nat))) : Option (List Nat) :=
  let Bs := grBase p c nu
  let r := conjs.foldl (fun (acc : Option (List Nat) × List (List (List Nat))) s =>
    match acc.1 with
    | none => acc
    | some l =>
      let ph := phi.map (twist Bs.ops s)
      let a0 := ph.headD Bs.ops.zero
      let r := (Bs.reps.tail.filter fun d => De.contains (Bs.digit (Bs.ops.mul a0 (pw Bs.ops d e)) 1)).foldl
        (fun (acc : Option (List Nat) × List (List (List Nat))) d =>
          match acc.1 with
          | none => acc
          | some l =>
            let r := exploreC p c nu e cs trie self fuel 1 (scalePoly Bs.ops e d 0 ph) acc.2
            (r.1.map (l ++ ·), r.2)) (some [], acc.2)
      (r.1.map (l ++ ·), r.2)) (some [], ks)
  if r.2.isEmpty then r.1 else none

end G
end Lab
