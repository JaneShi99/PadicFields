import Lab.Packed
open Enumeration

/-- Compare the packed check with the frozen `child` on logged inputs `m|chi|gamma`. -/
def main (args : List String) : IO Unit := do
  let p := args[0]!.toNat!
  let c := args[1]!.toNat!
  let e := args[2]!.toNat!
  let lines := (← IO.FS.readFile args[3]!).splitOn "\n" |>.filter (· != "")
  let mut ok := 0
  let mut bad := 0
  for l in lines do
    let parts := l.splitOn "|"
    let m := parts[0]!.toNat!
    let chi := ((parts[1]!.drop 1).dropEnd 1).toString.splitOn ", " |>.map String.toNat!
    let g := parts[2]!.toNat!
    match child (natBase p c) c e chi m g with
    | none => IO.println s!"frozen child failed at {l}"
    | some chi' =>
      let good := Lab.Pk.childOK p c chi m g chi'
      let pert := chi'.set 3 ((chi'[3]! + p ^ (c - 1)) % p ^ c)
      let bad' := Lab.Pk.childOK p c chi m g pert
      if good && !bad' then ok := ok + 1 else bad := bad + 1
      IO.eprintln s!"{m}|{chi}|{g}|{chi'}"
  IO.println s!"agree {ok}, disagree {bad}"
