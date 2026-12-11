import Lab.NodeT
open Enumeration
def main (args : List String) : IO Unit := do
  let p := args[0]!.toNat!; let c := args[1]!.toNat!; let e := args[2]!.toNat!
  let lines := (← IO.FS.readFile args[3]!).splitOn "\n" |>.filter (· != "")
  let cs := Lab.NT.cands p c e
  let Bs := natBase p c
  let mut ok := 0; let mut bad := 0
  for l in lines do
    let parts := l.splitOn "|"
    let chi := ((parts[1]!.drop 1).dropEnd 1).toString.splitOn ", " |>.map String.toNat!
    for m in List.range 20 do
      let a := levelBound2 Bs c e (m + 1) (pascalRows e [1]) chi
      let vc := Lab.NT.vchiOf p c chi
      let b := Lab.NT.lb2 c e (m + 1) cs vc
      let V := min a.1 a.2
      let s1 := selTerms Bs e (m + 1) V (pascalRows e [1]) chi
      let s2 := Lab.NT.sel Bs e (m + 1) V cs vc chi
      if a == b && s1.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)) == s2.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)) then ok := ok + 1 else bad := bad + 1
  IO.println s!"agree {ok} disagree {bad}"
