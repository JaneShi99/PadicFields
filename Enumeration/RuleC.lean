import Enumeration.Traversal

/-!
# Rule C: the residues to expand at a node

A value of `Rules.kids` for the traversal of `Enumeration/Traversal.lean`. At a node `(χ, m)`
with level bound `V = e a + i < e c`, a listed polynomial `ψ` with a root in the region of the
child `γ` satisfies

`ψ_i ≡ χ_i - ∑ C(r, j) χ_r (-χ_0) ^ (a - v_rj) γ ^ j  (mod p ^ (a + 1))`,

the sum over the Taylor terms `(r, j)`, `1 ≤ j ≤ r ≤ e`, whose weight
`e v_rj + (r - j) + (m + 1) j` equals `V`, where `v_rj` is the valuation of `C(r, j) χ_r`. So the
digit of level `V` of `ψ` is known from `γ`, and the residues `γ` whose digit no polynomial in
the lookup `T` of the node has are left out.

* `selTerms`: the terms of weight `V`, once per node: the pairs
  `(j, C(r, j) χ_r (-χ_0) ^ (a - v_rj))`.
* `predCodeT`: the right-hand side above for a residue `γ`.
* `allowedDigits`: the digits of level `V` of the polynomials in `T`.
* `kidsC`: the residues that are kept; all of them where the precision does not allow the test
  (`c < 2` or `V = e c`).
* `Rules.sc`: the rules S and C.

This file has no proofs and imports only the traversal. `Enumeration/RuleCSound.lean` proves
that the rule is sound (`kidsC_sound`, `Rules.sc_sound`).
-/

namespace Enumeration

variable {σ : Type}

/-- The terms of weight `V` of the row `r` of the level bound, from `j` on, put in front of
`acc`: for the coefficient `a = χ_r` and the binomial coefficients `C(r, j), C(r, j + 1), …`,
the pairs `(j, C(r, j) χ_r (-χ_0) ^ (V / e - v))` with `e v + (r - j) + (m + 1) j = V`, where `v`
is the valuation of `C(r, j) χ_r` and `negc0` is `-χ_0`. -/
def selRow (Bs : Base σ) (e m V r : Nat) (a negc0 : σ) :
    Nat → List Nat → List (Nat × σ) → List (Nat × σ)
  | _, [], acc => acc
  | j, b :: bs, acc =>
    let d := Bs.ops.nsmul b a
    let v := Bs.vp d
    selRow Bs e m V r a negc0 (j + 1) bs
      (if e * v + (r - j) + (m + 1) * j == V then
        (j, Bs.ops.mul d (pw Bs.ops negc0 (V / e - v))) :: acc
      else acc)

/-- `selRow` for the rows `r, r + 1, …` (coefficients and Pascal rows given from `r` on), as
`levelBoundAux` goes through them. -/
def selAux (Bs : Base σ) (e m V : Nat) (negc0 : σ) :
    Nat → List σ → List (List Nat) → List (Nat × σ) → List (Nat × σ)
  | _, [], _, acc => acc
  | _, _ :: _, [], acc => acc
  | r, a :: as, row :: rows, acc =>
    selAux Bs e m V negc0 (r + 1) as rows (selRow Bs e m V r a negc0 1 row.tail acc)

/-- The Taylor terms of weight `V` of the node `(χ, m)`: for each `1 ≤ j ≤ r ≤ e` with
`e v_rj + (r - j) + (m + 1) j = V`, the pair `(j, C(r, j) χ_r (-χ_0) ^ (V / e - v_rj))`. -/
def selTerms (Bs : Base σ) (e m V : Nat) (rows : List (List Nat)) (chi : List σ) :
    List (Nat × σ) :=
  selAux Bs e m V (Bs.ops.sub Bs.ops.zero (chi.headD Bs.ops.zero)) 0 (chi ++ [Bs.ops.one]) rows []

/-- `χ_i - ∑ t γ ^ j` over the terms `(j, t)`: the coefficient number `i` that a polynomial with
a root in the region of the child `γ` has, modulo `p ^ (V / e + 1)`. -/
def predCodeT (Bs : Base σ) (terms : List (Nat × σ)) (chiI gamma : σ) : σ :=
  terms.foldl (fun acc t => Bs.ops.sub acc (Bs.ops.mul t.2 (pw Bs.ops gamma t.1))) chiI

/-- The digits of the level `V` that the polynomials in `T` have, for the lookup `T` of a node
with level bound `V < e c`: the numbers of the nonempty children of a node, or the digit of a
single polynomial. -/
def allowedDigits (Bs : Base σ) (e V : Nat) : Trie σ → List Nat
  | .node _ cs => ((List.range cs.length).zip cs).filterMap fun x =>
      if x.2.isEmpty then none else some x.1
  | .leaf _ _ psi => [digit Bs e psi V]
  | .empty => []

/-- **Rule C**, as a value of `Rules.kids`: at the node `(χ, m)` with level bound `V` and lookup
`T`, the residues `γ` for which the digit of level `V` predicted by `predCodeT` is the digit of
some polynomial in `T`. Without the precision for the test (`c < 2` or `V = e c`), all
residues. -/
def kidsC (Bs : Base σ) (c e : Nat) (m : Nat) (chi : List σ) (V : Nat) (T : Trie σ) : List σ :=
  if 2 ≤ c && V < e * c then
    let terms := selTerms Bs e m V (pascalRows e [1]) chi
    let chiI := chi.getD (V % e) Bs.ops.zero
    let D := allowedDigits Bs e V T
    Bs.reps.filter fun g => D.contains (Bs.digit (predCodeT Bs terms chiI g) (V / e))
  else Bs.reps

/-- The rules S and C: the leaf of rule S, the residues of rule C, every unit multiple. -/
def Rules.sc (Bs : Base σ) (c e : Nat) : Rules σ :=
  { Rules.sOnly Bs with kids := kidsC Bs c e }

end Enumeration
