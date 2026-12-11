import Enumeration.RuleC
import Enumeration.Rows
import Lab.TravU

/-! Dry run of the kernel traversal, as compiled code, over a range of fields of a class.

The traversal is the one meant for the kernel: rule S, rule C with the table-driven bookkeeping
(`NT.lb2`, `G.kids`), rule U at the first level (only the `δ` whose first digit `δ^e a₀ / p mod p`
is a first digit of some listed polynomial), children of `γ ≠ 0` from `Enumeration.child`,
recorded in DFS order as the certificate. With `CROSS=1` every node also runs `levelBound2` and
`kidsC` and counts a disagreement; with `PK=1` every child is also checked by the packed check
(`Pk.childOK`, or `PkG.childOK` for f > 1), and with `PERTURB=1` a perturbed copy of it must
fail that check. -/

namespace Lab.Dry
open Enumeration

variable {σ : Type}

structure St where
  nodes : Nat := 0
  expanded : Nat := 0
  kidsZ : Nat := 0
  kidsNZ : Nat := 0
  roots : Nat := 0
  tested : Nat := 0
  depth : Nat := 0
  bad : Nat := 0
  certs : Array String := #[]

structure Env (σ : Type) where
  Bs : Base σ
  c : Nat
  e : Nat
  cs : List (List (Nat × Nat × Nat))
  rows : List (List Nat)
  trie : Trie σ
  cross : Bool
  pk : Option (List σ → Nat → σ → List σ → Bool)
  enc : σ → String

def kidsT (E : Env σ) (m : Nat) (chi : List σ) (vchi : List Nat) (V : Nat) (T : Trie σ) :
    List σ :=
  G.kids E.Bs E.c E.e E.cs vchi m chi V T

def explore [BEq σ] (E : Env σ) (self : Nat) :
    Nat → Nat → List σ → St → Option (List Nat) × St
  | 0, _, _, st => (none, { st with bad := st.bad + 1 })
  | fuel + 1, m, chi, st =>
    let st := { st with nodes := st.nodes + 1, depth := max st.depth m }
    let vchi := G.vchiOf E.Bs chi
    let W := NT.lb2 E.c E.e m E.cs vchi
    let st := if E.cross && W != levelBound2 E.Bs E.c E.e m E.rows chi then
      { st with bad := st.bad + 1 } else st
    let V := min W.1 W.2
    let T := E.trie.lookup E.Bs E.c E.e V chi
    if T.isEmpty then (some [], st)
    else if ((W.1 < W.2 && W.1 < E.e * E.c) || T.maxD < m + 1) &&
        (T.isOnly self || E.e * E.c ≤ V) then (some (T.indices (E.e * E.c + 1)), st)
    else
      let ks := kidsT E m chi vchi V T
      let st := if E.cross && ks != kidsC E.Bs E.c E.e m chi V T then
        { st with bad := st.bad + 1 } else st
      let st := { st with expanded := st.expanded + 1, tested := st.tested + E.Bs.reps.length }
      ks.foldl (fun (acc : Option (List Nat) × St) gamma =>
        match acc.1 with
        | none => acc
        | some l =>
          let st := acc.2
          if E.Bs.ops.isZero gamma then
            let r := explore E self fuel (m + 1) chi { st with kidsZ := st.kidsZ + 1 }
            (r.1.map (l ++ ·), r.2)
          else
            match child E.Bs E.c E.e chi m gamma with
            | none => (none, { st with bad := st.bad + 1 })
            | some chi' =>
              let okp := match E.pk with
                | some f => f chi m gamma chi'
                | none => true
              let cert := " ".intercalate (chi'.map E.enc)
              let st := { st with kidsNZ := st.kidsNZ + 1 }
              let st := { st with certs := st.certs.push cert }
              let st := if okp then st else { st with bad := st.bad + 1 }
              let r := explore E self fuel (m + 1) chi' st
              (r.1.map (l ++ ·), r.2)) (some [], st)

/-- Rule U's filter: the first digit of `δ · φ` is a first digit of the class. -/
def firstOK (E : Env σ) (De : List Nat) (phi : List σ) (delta : σ) : Bool :=
  De.contains (E.Bs.digit (E.Bs.ops.mul (phi.headD E.Bs.ops.zero) (pw E.Bs.ops delta E.e)) 1)

def rootLeaves [BEq σ] (E : Env σ) (De : List Nat) (fuel self : Nat) (phi : List σ) (st : St) :
    Option (List Nat) × St :=
  (E.Bs.reps.tail.filter (firstOK E De phi)).foldl
    (fun (acc : Option (List Nat) × St) delta =>
      match acc.1 with
      | none => acc
      | some l =>
        let r := explore E self fuel 1 (scalePoly E.Bs.ops E.e delta 0 phi)
          { acc.2 with roots := acc.2.roots + 1 }
        (r.1.map (l ++ ·), r.2)) (some [], st)

def checkField [BEq σ] (E : Env σ) (De : List Nat) (fuel : Nat) (twists : List (σ → σ))
    (phi : List σ) (w t : Nat) : Bool × Nat × St :=
  let r := twists.foldl (fun (acc : Option (List Nat) × St) tw =>
    match acc.1 with
    | none => acc
    | some l =>
      let r := rootLeaves E De fuel t (phi.map tw) acc.2
      (r.1.map (l ++ ·), r.2)) (some [], {})
  match r.1 with
  | none => (false, 0, r.2)
  | some l => (l.all (· == t) && l.length == w && r.2.bad == 0, l.length, r.2)

end Lab.Dry

open Enumeration Lab Lab.Dry

def runRange {σ : Type} [BEq σ] (E : Env σ) (fuel : Nat) (twists : List (σ → σ))
    (listed : Array (List σ)) (ws : Array Nat) (a b : Nat) (out : String) : IO Unit := do
  let De := allowedDigits E.Bs E.e E.e
    (Trie.descend E.Bs E.e (List.replicate E.e E.Bs.ops.zero) E.e 0 E.trie)
  let hs ← IO.FS.Handle.mk s!"{out}.stats" .write
  let hc ← IO.FS.Handle.mk s!"{out}.certs" .write
  hs.putStrLn s!"# De={De}"
  for t in [a:min b listed.size] do
    let t0 ← IO.monoNanosNow
    let (ok, nl, st) := checkField E De fuel twists listed[t]! ws[t]! t
    let t1 ← IO.monoNanosNow
    hs.putStrLn s!"{t} {if ok then 1 else 0} {ws[t]!} {nl} {st.nodes} {st.expanded} {st.kidsZ} {st.kidsNZ} {st.roots} {st.tested} {st.depth} {st.bad} {(t1 - t0) / 1000}"
    hc.putStrLn s!"{t};{";".intercalate st.certs.toList}"
  hs.flush; hc.flush

/-- args: dir p c e f fuel a b out [nu conjs]; env CROSS=1, PK=1 -/
def main (args : List String) : IO Unit := do
  let dir := args[0]!
  let p := args[1]!.toNat!
  let c := args[2]!.toNat!
  let e := args[3]!.toNat!
  let f := args[4]!.toNat!
  let fuel := args[5]!.toNat!
  let a := args[6]!.toNat!
  let b := args[7]!.toNat!
  let out := args[8]!
  let cross := ((← IO.getEnv "CROSS").getD "") == "1"
  let pk := ((← IO.getEnv "PK").getD "") == "1"
  let txt ← IO.FS.readFile s!"{dir}/listed.txt"
  let ws := (decodeNums ((← IO.FS.readFile s!"{dir}/auts.txt").replace "\n" " ")).toArray
  let cs := NT.cands p c e
  let rows := pascalRows e [1]
  let t0 ← IO.monoMsNow
  if f == 1 then
    let listed := decodeRows txt
    let Bs := natBase p c
    let trie := mkTrie Bs c e listed
    let pert := ((← IO.getEnv "PERTURB").getD "") == "1"
    let pkf : Option (List Nat → Nat → Nat → List Nat → Bool) :=
      if pk then some (fun chi m g chi' => Pk.childOK p c chi m g chi' &&
        (!pert || !Pk.childOK p c chi m g ((chi'.headD 0 + 1) % p ^ c :: chi'.tail)))
      else none
    let E : Env Nat := ⟨Bs, c, e, cs, rows, trie, cross, pkf, toString⟩
    IO.eprintln s!"trie built {(← IO.monoMsNow) - t0} ms, {listed.length} fields"
    runRange E fuel [id] listed.toArray ws a b out
  else
    let nu := decodeLine args[9]!
    let conjs := (args[10]!.splitOn ";").map decodeLine
    let listed := decodeCodeRows txt
    let Bs := grBase p c nu
    let trie := mkTrie Bs c e listed
    let pert := ((← IO.getEnv "PERTURB").getD "") == "1"
    let bump (a : List Nat) : List Nat := a.dropLast ++ [(a.getLastD 0 + 1) % p ^ c]
    let pkf : Option (List (List Nat) → Nat → List Nat → List (List Nat) → Bool) :=
      if pk then some (fun chi m g chi' => PkG.childOK p c nu chi m g chi' &&
        (!pert || !PkG.childOK p c nu chi m g (bump (chi'.headD []) :: chi'.tail)))
      else none
    let E : Env (List Nat) :=
      ⟨Bs, c, e, cs, rows, trie, cross, pkf, fun l => ":".intercalate (l.map toString)⟩
    IO.eprintln s!"trie built {(← IO.monoMsNow) - t0} ms, {listed.length} fields"
    runRange E fuel (conjs.map (twist Bs.ops)) listed.toArray ws a b out
