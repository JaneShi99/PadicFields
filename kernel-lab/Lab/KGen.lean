import Lab.TravU
import Enumeration.Rows

/-! Write kernel files for fields: the trie pruned to the paths the traversal visits (every
visited node keeps its `maxD` and the emptiness of each child, so the traversal is unchanged),
and the certificates of the children with `γ ≠ 0`. Output `Lab/K/<cls>_<t>.lean`.

`MODE` (environment): `u` (default) rules S, C (tables) and U with packed certificates, by
`rootLeavesCTU` (f = 1) or `G.checkGC` (f > 1); `t` (f = 1) the same without rule U, by
`rootLeavesCT`; `sc` (f = 1) the repository's `rootLeavesR` with `Rules.sc`; `frozenchild`
(f > 1) rules S, C, U with the repository's `child`, by `G.checkG`. -/

namespace Lab.KG
open Enumeration
variable {σ : Type}

/-- `Trie.descend`, also returning the digits followed. -/
def descendP (Bs : Base σ) (e : Nat) (chi : List σ) : Nat → Nat → Trie σ → List Nat → Trie σ × List Nat
  | 0, _, t, acc => (t, acc.reverse)
  | n + 1, H, t, acc =>
    match t with
    | .node _ cs => let d := digit Bs e chi H; descendP Bs e chi n (H + 1) (cs.getD d .empty) (d :: acc)
    | t => (t, acc.reverse)

/-- Prune `t` to the paths. -/
partial def prune : Trie σ → List (List Nat) → Trie σ
  | .empty, _ => .empty
  | .leaf i D p, _ => .leaf i D p
  | .node mx cs, paths =>
    .node mx ((List.range cs.length).zip cs |>.map fun (d, ch) =>
      let sub := paths.filterMap fun pa => match pa with
        | d' :: rest => if d' == d then some rest else none
        | [] => none
      if sub.isEmpty then (if ch.isEmpty then .empty else .leaf 0 0 []) else prune ch sub)

partial def showTrie [ToString σ] : Trie σ → String
  | .empty => ".empty"
  | .leaf i D p => s!"(.leaf {i} {D} {p})"
  | .node mx cs => s!"(.node {mx} [" ++ ", ".intercalate (cs.map showTrie) ++ "])"

partial def paths [BEq σ] (Bs : Base σ) (c e : Nat) (cs : List (List (Nat × Nat × Nat)))
    (trie : Trie σ) (self : Nat) (m : Nat) (chi : List σ) (acc : List (List Nat) × List (List σ)) :
    List (List Nat) × List (List σ) :=
  let vchi := G.vchiOf Bs chi
  let W := NT.lb2 c e m cs vchi
  let V := min W.1 W.2
  let (T0, path) := descendP Bs e chi (min V (e * c)) 0 trie []
  let acc := (path :: acc.1, acc.2)
  let T := Trie.confirm Bs c e V chi T0
  if T.isEmpty then acc
  else if ((W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) && (T.isOnly self || e * c ≤ V) then acc
  else
    (G.kids Bs c e cs vchi m chi V T).foldl (fun acc gamma =>
      match child Bs c e chi m gamma with
      | none => acc
      | some chi' =>
        let acc := if Bs.ops.isZero gamma then acc else (acc.1, chi' :: acc.2)
        paths Bs c e cs trie self (m + 1) chi' acc) acc

def firsts (Bs : Base σ) (e : Nat) (De : List Nat) (phi : List σ) : List σ :=
  let a0 := phi.headD Bs.ops.zero
  Bs.reps.tail.filter fun d => De.contains (Bs.digit (Bs.ops.mul a0 (pw Bs.ops d e)) 1)

end Lab.KG

open Enumeration Lab Lab.KG

/-- args: dir p c e f fuel [nu conjs]; env TS="t1 t2 ...", MODE -/
def main (args : List String) : IO Unit := do
  let dir := args[0]!
  let cls := (dir.splitOn "/").getLast!
  let p := args[1]!.toNat!
  let c := args[2]!.toNat!
  let e := args[3]!.toNat!
  let f := args[4]!.toNat!
  let fuel := args[5]!.toNat!
  let ts := ((← IO.getEnv "TS").getD "").splitOn " " |>.filter (· != "") |>.map String.toNat!
  let mode := (← IO.getEnv "MODE").getD "u"
  let txt ← IO.FS.readFile s!"{dir}/listed.txt"
  let ws := (decodeNums ((← IO.FS.readFile s!"{dir}/auts.txt").replace "\n" " ")).toArray
  let cs := NT.cands p c e
  let hdr (imp : String) := s!"import {imp}\nopen Enumeration\nset_option maxRecDepth 1000000\n\n"
  IO.FS.createDirAll "Lab/K"
  if f == 1 then
    unless ["u", "t", "sc"].contains mode do throw (IO.userError s!"MODE {mode} is not for f = 1")
    let listed := (decodeRows txt).toArray
    let Bs := natBase p c
    let trie := mkTrie Bs c e listed.toList
    let De := allowedDigits Bs e e (Trie.descend Bs e (List.replicate e 0) e 0 trie)
    for t in ts do
      let phi := listed[t]!
      let ds := if mode == "u" then firsts Bs e De phi else Bs.reps.tail
      let res := ds.foldl (fun acc d =>
        paths Bs c e cs trie t 1 (scalePoly Bs.ops e d 0 phi) acc) ([], [])
      let claim := s!"some (List.replicate {ws[t]!} {t})"
      let thm := match mode with
        | "u" => s!"Lab.rootLeavesCTU {p} {c} {e} {fuel} cs {De} trieP {t} {phi} certs = {claim}"
        | "t" => s!"Lab.rootLeavesCT {p} {c} {e} {fuel} cs trieP {t} {phi} certs = {claim}"
        | _ => s!"rootLeavesR (natBase {p} {c}) {c} {e} {fuel} trieP (Rules.sc (natBase {p} {c}) {c} {e}) {t} {phi} = {claim}"
      let body := hdr (if mode == "sc" then "Enumeration.RuleC" else "Lab.TravU") ++
        s!"def trieP : Trie Nat := {showTrie (prune trie res.1)}\n\n" ++
        (if mode == "sc" then "" else
          s!"def cs : List (List (Nat × Nat × Nat)) := {cs}\n\n" ++
          s!"def certs : List (List Nat) := {res.2.reverse}\n\n") ++
        s!"theorem field{t} : {thm} := by decide +kernel\n"
      IO.FS.writeFile s!"Lab/K/{cls}_{t}.lean" body
      IO.println s!"{cls} {t}: {res.1.length} lookups, {res.2.length} children γ ≠ 0"
  else
    unless ["u", "frozenchild"].contains mode do throw (IO.userError s!"MODE {mode} is not for f > 1")
    let nu := decodeLine args[6]!
    let conjs := (args[7]!.splitOn ";").map decodeLine
    let listed := (decodeCodeRows txt).toArray
    let Bs := grBase p c nu
    let trie := mkTrie Bs c e listed.toList
    let De := allowedDigits Bs e e (Trie.descend Bs e (List.replicate e Bs.ops.zero) e 0 trie)
    for t in ts do
      let phi := listed[t]!
      let res := conjs.foldl (fun acc s =>
        let phs := phi.map (twist Bs.ops s)
        (firsts Bs e De phs).foldl (fun acc d =>
          paths Bs c e cs trie t 1 (scalePoly Bs.ops e d 0 phs) acc) acc) ([], [])
      let claim := s!"some (List.replicate {ws[t]!} {t})"
      let body := hdr "Lab.TravU" ++ s!"def trieP : Trie (List Nat) := {showTrie (prune trie res.1)}\n\n" ++
        s!"def cs : List (List (Nat × Nat × Nat)) := {cs}\n\n" ++
        (if mode == "frozenchild" then
          s!"theorem field{t} : Lab.G.checkG {p} {c} {nu} {e} {fuel} cs {De} trieP {t} {conjs} {phi} = {claim} := by decide +kernel\n"
        else
          s!"def certs : List (List (List Nat)) := {res.2.reverse}\n\n" ++
          s!"theorem field{t} : Lab.G.checkGC {p} {c} {nu} {e} {fuel} cs {De} trieP {t} {conjs} {phi} certs = {claim} := by decide +kernel\n")
      IO.FS.writeFile s!"Lab/K/{cls}_{t}.lean" body
      IO.println s!"{cls} {t}: {res.1.length} lookups, {res.2.length} children γ ≠ 0"
