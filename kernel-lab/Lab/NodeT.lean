import Enumeration.RuleC

/-! Table-driven node bookkeeping. For each row `r`, only the `j` at which `v_p(C(r, j))` reaches a
new strict minimum (among `j ≥ 2`; and `j = 1`) can attain the least weight `e·v + (r - j) +
(m + 1) j`, which grows with `j` at fixed `v`. `cands r` lists those `(j, v_p(C(r, j)), C(r, j))`. -/

namespace Lab.NT
open Enumeration

/-- For the rows `r = 0 … e`, the candidates `(j, v_p C(r,j), C(r,j))`. Computed once per class. -/
def cands (p c e : Nat) : List (List (Nat × Nat × Nat)) :=
  (pascalRows e [1]).map fun row =>
    let js := (List.range row.length).zip row |>.drop 1
    (js.foldl (fun (acc : List (Nat × Nat × Nat) × Nat) (jb : Nat × Nat) =>
      let v := vp p c jb.2
      if jb.1 == 1 then ((jb.1, v, jb.2) :: acc.1, acc.2)
      else if v < acc.2 then ((jb.1, v, jb.2) :: acc.1, v) else acc) ([], c + 1)).1.reverse

/-- `levelBound2`, from the candidates and the valuations of the coefficients. -/
def lb2 (c e m : Nat) (cs : List (List (Nat × Nat × Nat))) (vchi : List Nat) : Nat × Nat :=
  let rec go : Nat → List (List (Nat × Nat × Nat)) → List Nat → Nat → Nat → Nat × Nat
    | _, [], _, w1, w2 => (w1, w2)
    | _, _, [], w1, w2 => (w1, w2)
    | r, cr :: crs, vr :: vrs, w1, w2 =>
      let x := cr.foldl (fun (acc : Nat × Nat) (t : Nat × Nat × Nat) =>
        let wt := e * min c (t.2.1 + vr) + (r - t.1) + (m + 1) * t.1
        if t.1 == 1 then (min acc.1 wt, acc.2) else (acc.1, min acc.2 wt)) (w1, w2)
      go (r + 1) crs vrs x.1 x.2
  go 0 cs vchi (e * c) (e * c)

/-- `selTerms`, from the candidates. -/
def sel (Bs : Base Nat) (e m V : Nat) (cs : List (List (Nat × Nat × Nat))) (vchi : List Nat)
    (chi : List Nat) : List (Nat × Nat) :=
  let negc0 := Bs.ops.sub Bs.ops.zero (chi.headD Bs.ops.zero)
  let rec go : Nat → List (List (Nat × Nat × Nat)) → List Nat → List Nat → List (Nat × Nat) →
      List (Nat × Nat)
    | _, [], _, _, acc => acc
    | _, _, [], _, acc => acc
    | _, _, _, [], acc => acc
    | r, cr :: crs, _ :: vrs, a :: as, acc =>
      go (r + 1) crs vrs as (cr.foldl (fun acc (t : Nat × Nat × Nat) =>
        let v := Bs.vp (Bs.ops.nsmul t.2.2 a)
        if e * v + (r - t.1) + (m + 1) * t.1 == V then
          (t.1, Bs.ops.mul (Bs.ops.nsmul t.2.2 a) (pw Bs.ops negc0 (V / e - v))) :: acc
        else acc) acc)
  go 0 cs vchi (chi ++ [Bs.ops.one]) []

def vchiOf (p c : Nat) (chi : List Nat) : List Nat := (chi ++ [1]).map (vp p c)

end Lab.NT
