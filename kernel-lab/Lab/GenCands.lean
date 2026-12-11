import Lab.NodeT
def main (args : List String) : IO Unit := do
  let p := args[0]!.toNat!; let c := args[1]!.toNat!; let e := args[2]!.toNat!
  IO.println s!"{Lab.NT.cands p c e}"
