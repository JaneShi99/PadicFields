import Enumeration.RuleC
import Enumeration.Rows

/-! Instrumented copy of `exploreR` with `Rules.sc`, run as compiled code: counts what a field's
trees cost. Mirrors `Enumeration.exploreR` / `rootLeavesR` exactly; only adds counters. -/

namespace Lab
open Enumeration

structure St where
  nodes : Nat := 0
  kidsZ : Nat := 0
  kidsNZ : Nat := 0
  kidsNZdead : Nat := 0
  roots : Nat := 0
  rootsLive : Nat := 0
  tested : Nat := 0
  maxDepth : Nat := 0
  log : List String := []
  deriving Repr

def St.add (a b : St) : St :=
  { nodes := a.nodes + b.nodes, kidsZ := a.kidsZ + b.kidsZ, kidsNZ := a.kidsNZ + b.kidsNZ,
    kidsNZdead := a.kidsNZdead + b.kidsNZdead, roots := a.roots + b.roots,
    rootsLive := a.rootsLive + b.rootsLive, tested := a.tested + b.tested,
    maxDepth := max a.maxDepth b.maxDepth, log := a.log ++ b.log }

variable {σ : Type}

partial def exploreS [ToString σ] (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ)
    (self : Nat) (m : Nat) (chi : List σ) (st : St) : Option (List Nat) × St :=
  let st := { st with nodes := st.nodes + 1, maxDepth := max st.maxDepth m }
  let W := levelBound2 Bs c e m rows chi
  let V := min W.1 W.2
  let T := trie.lookup Bs c e V chi
  if T.isEmpty then (some [], st)
  else if ((W.1 < W.2 && W.1 < e * c) || T.maxD < m + 1) &&
      (T.isOnly self || e * c ≤ V) then (some (T.indices (e * c + 1)), st)
  else
    let ks := kidsC Bs c e m chi V T
    let st := { st with tested := st.tested + Bs.reps.length }
    ks.foldl (fun (acc : Option (List Nat) × St) gamma =>
      match acc.1 with
      | none => acc
      | some l =>
        let nz := !Bs.ops.isZero gamma
        let st := acc.2
        let st := if nz then { st with kidsNZ := st.kidsNZ + 1, log := s!"{m}|{chi}|{gamma}" :: st.log } else { st with kidsZ := st.kidsZ + 1 }
        match child Bs c e chi m gamma with
        | none => (none, st)
        | some chi' =>
          let r := exploreS Bs c e rows trie self (m + 1) chi' st
          let st' := if nz && r.2.nodes == st.nodes + 1 && r.1 == some [] then
              { r.2 with kidsNZdead := r.2.kidsNZdead + 1 } else r.2
          match r.1 with
          | none => (none, st')
          | some l' => (some (l ++ l'), st')) (some [], st)

def firstDigits (Bs : Base σ) (e : Nat) (trie : Trie σ) : List Nat :=
  allowedDigits Bs e e (Trie.descend Bs e (List.replicate e Bs.ops.zero) e 0 trie)

def rootLeavesS [ToString σ] (Bs : Base σ) (c e : Nat) (trie : Trie σ) (self : Nat) (phi : List σ) (st : St)
    (ruleU : Bool := false) (De : List Nat := []) :
    Option (List Nat) × St :=
  let firsts := if ruleU then Bs.reps.tail.filter (fun d => De.contains (digit Bs e (scalePoly Bs.ops e d 0 phi) e))
    else Bs.reps.tail
  firsts.foldl (fun (acc : Option (List Nat) × St) delta =>
    match acc.1 with
    | none => acc
    | some l =>
      let st := { acc.2 with roots := acc.2.roots + 1 }
      let r := exploreS Bs c e (pascalRows e [1]) trie self 1 (scalePoly Bs.ops e delta 0 phi) st
      let st' := if r.2.nodes == st.nodes + 1 && r.1 == some [] then r.2
        else { r.2 with rootsLive := r.2.rootsLive + 1 }
      match r.1 with
      | none => (none, st')
      | some l' => (some (l ++ l'), st')) (some [], st)

def checkS [ToString σ] (Bs : Base σ) (c e : Nat) (twists : List (σ → σ)) (trie : Trie σ)
    (listed : List (List σ)) (w t : Nat) (ruleU : Bool := false) (De : List Nat := []) : Bool × St :=
  let r := twists.foldl (fun (acc : Option (List Nat) × St) tw =>
    match acc.1 with
    | none => acc
    | some l =>
      let r := rootLeavesS Bs c e trie t ((listed.getD t []).map tw) acc.2 ruleU De
      match r.1 with
      | none => (none, r.2)
      | some l' => (some (l ++ l'), r.2)) (some [], {})
  match r.1 with
  | none => (false, r.2)
  | some l => (l.all (· == t) && l.length == w, r.2)

end Lab

open Enumeration Lab

def runClass {σ : Type} [ToString σ] (Bs : Base σ) (c e : Nat) (twists : List (σ → σ)) (listed : List (List σ))
    (ws : List Nat) (samples : Nat) (only : List Nat) (dumpDir : String) (ruleU : Bool) : IO Unit := do
  let t0 ← IO.monoMsNow
  let trie := mkTrie Bs c e listed
  let n := listed.length
  let De := firstDigits Bs e trie
  IO.println s!"first digits D_e = {De}, ruleU={ruleU}"
  IO.println s!"fields {n}; t={(← IO.monoMsNow) - t0} ms"
  let idx := if only.isEmpty then (List.range samples).map fun k => k * n / samples else only
  let arrW := ws.toArray
  let mut tot : St := {}
  let mut okAll := true
  let mut tms : Nat := 0
  for t in idx do
    let a ← IO.monoNanosNow
    let (ok, st) := checkS Bs c e twists trie listed (arrW[t]!) t ruleU De
    let b ← IO.monoNanosNow
    if !ok then okAll := false
    tot := tot.add { st with log := [] }
    tms := tms + (b - a)
    if dumpDir != "" then
      IO.FS.writeFile s!"{dumpDir}/kids{t}.txt" ("\n".intercalate st.log.reverse)
    IO.println s!"field {t} w={arrW[t]!} ok={ok} nodes={st.nodes} kidsNZ={st.kidsNZ} dead={st.kidsNZdead} kidsZ={st.kidsZ} roots={st.roots} rootsLive={st.rootsLive} tested={st.tested} depth={st.maxDepth} us={(b - a) / 1000}"
  IO.println s!"TOTAL samples={idx.length} ok={okAll} nodes={tot.nodes} kidsNZ={tot.kidsNZ} dead={tot.kidsNZdead} kidsZ={tot.kidsZ} roots={tot.roots} rootsLive={tot.rootsLive} tested={tot.tested} maxdepth={tot.maxDepth} ms={tms / 1000000}"

/-- args: dir samples p c e f [nu conjs] ; env ONLY="t1 t2 ..." and DUMP=dir -/
def main (args : List String) : IO Unit := do
  let dir := args[0]!
  let samples := args[1]!.toNat!
  let p := args[2]!.toNat!
  let c := args[3]!.toNat!
  let e := args[4]!.toNat!
  let f := args[5]!.toNat!
  let only := ((← IO.getEnv "ONLY").getD "").splitOn " " |>.filter (· != "") |>.map String.toNat!
  let dumpDir := (← IO.getEnv "DUMP").getD ""
  let ruleU := ((← IO.getEnv "RULEU").getD "") == "1"
  let txt ← IO.FS.readFile s!"{dir}/listed.txt"
  let ws := decodeNums ((← IO.FS.readFile s!"{dir}/auts.txt").replace "\n" " ")
  if f == 1 then
    let listed := decodeRows txt
    runClass (natBase p c) c e [id] listed ws samples only dumpDir ruleU
  else
    let nu := decodeLine args[6]!
    let conjs := (args[7]!.splitOn ";").map decodeLine
    let listed := decodeCodeRows txt
    let Bs := grBase p c nu
    runClass Bs c e (conjs.map (twist Bs.ops)) listed ws samples only dumpDir ruleU
