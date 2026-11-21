/-!
# A root-counting checker for Eisenstein polynomials over an unramified base

The checker is written over an abstract ring of coefficients, so that it treats the extensions
with any residue degree `f ≥ 1`.

Everything in this file is a computation on natural numbers and lists; there is no mathematics
library behind it, so the Lean kernel can evaluate it.

## The base

Let `U` be the unramified extension of degree `f` of `ℚ_p`, with ring of integers `A`, and fix a
precision `c`. The elements of `A / p ^ c` are written as *codes* of some type `σ`:

* for `f = 1`, a code is a natural number below `p ^ c` (`natBase`);
* for `f > 1`, `A = ℤ_p[ζ]` with `ν(ζ) = 0` for a monic `ν` of degree `f` that is irreducible
  modulo `p`, and a code is the list of the `f` coefficients of `ζ ^ (f - 1), …, 1` (`grBase`).

A `Base σ` collects what the checker needs of the base: the ring operations on codes (`Ops σ`),
the `p`-adic valuation of a code, congruence modulo `p ^ k`, the `p`-adic digits, and codes of
representatives of the residue classes.

## What is computed

A monic polynomial of degree `e` over `A` is stored as the list of the codes of its coefficients
of `1, X, …, X ^ (e - 1)`. Let `φ` be Eisenstein, `B` the ring of integers of `L = U(π)`,
`φ(π) = 0`. A *node* is a uniformizer `π'` of `B`, known through a polynomial `χ` with
`χ(π') ≡ 0 mod p ^ c`, together with a depth `m`; it stands for the region
`{β ∈ B | β ≡ π' mod π' ^ (m + 1)}`.

* `levelBound` computes a number `V` such that `v_B(χ(β)) ≥ V` for every `β` in the region.
* If a listed monic polynomial `ψ` of degree `e` has a root `β` in the region then
  `e * v_p(ψ_i - χ_i) + i ≥ V` for all `i`; `agrees` tests this necessary condition.
* The listed polynomials are kept in a trie (`Trie`) keyed by their `p`-adic digits, in the order
  in which `agrees` compares them; `Trie.lookup` finds those that pass `agrees` against `χ`.
* The region is the disjoint union of the regions of the children `π' + γ * π' ^ (m + 1)`, `γ`
  running through the representatives of the residue classes. The polynomial of a child is found
  by `findMinpoly` (an untrusted computation) and then checked by `evalIsZero`.
* A node becomes a leaf once no listed polynomial is left, or once every remaining polynomial has
  at most one root in the region (`m + 1` exceeds its different exponent `discExp`).

A `ℚ_p`-isomorphism between two of the fields induces an automorphism of `U`. So the tree of a
field is walked once for each automorphism of `U`, starting from the polynomial `φ` with that
automorphism applied to its coefficients (`checkTarget`, argument `twists`).

## Frozen

This file is frozen since 2026-11-20, by the user's decision: every file of data imports it, so
a change here makes the kernel repeat all their computations. New tests go in files of their
own, as `Enumeration.TameChecker` and `Enumeration.LinkChecker` do.
-/

namespace Enumeration

/-! ### Valuations and binomial coefficients -/

/-- The `p`-adic valuation of `n`, capped at `c`; in particular `vp p c 0 = c`. -/
def vp (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, n => if n % p = 0 then vp p c (n / p) + 1 else 0

/-- The next row of Pascal's triangle. -/
def pascalNext (r : List Nat) : List Nat :=
  List.zipWith (· + ·) (0 :: r) (r ++ [0])

/-- `pascalRows n r` is the list of `n + 1` consecutive rows of Pascal's triangle starting at
`r`; `pascalRows e [1]` consists of the rows `0, …, e`. -/
def pascalRows : Nat → List Nat → List (List Nat)
  | 0, r => [r]
  | n + 1, r => r :: pascalRows n (pascalNext r)

/-! ### Rings of codes -/

/-- The operations of a ring whose elements are written as codes of type `σ`. -/
structure Ops (σ : Type) where
  zero : σ
  one : σ
  add : σ → σ → σ
  sub : σ → σ → σ
  mul : σ → σ → σ
  /-- the multiple by a natural number -/
  nsmul : Nat → σ → σ
  /-- is this code (in reduced form) the code of zero? -/
  isZero : σ → Bool

/-- The ring `ℤ / M`, with the natural numbers below `M` as codes. -/
def natOps (M : Nat) : Ops Nat where
  zero := 0
  one := 1
  add a b := (a + b) % M
  sub a b := (a + (M - b % M)) % M
  mul a b := a * b % M
  nsmul n a := n * a % M
  isZero a := a == 0

variable {σ : Type}

/-! ### Arithmetic in `R[X] / (χ)`

Elements are lists of `e` codes, **highest coefficient first**; `chiR` is the list of the
coefficients of `X ^ (e - 1), …, 1` of the monic `χ`. -/

/-- `a - t * f` coefficientwise. -/
def subScaled (R : Ops σ) (t : σ) : List σ → List σ → List σ
  | a :: as, f :: fs => R.sub a (R.mul t f) :: subScaled R t as fs
  | _, _ => []

/-- Multiplication by `X` modulo `χ`. -/
def mulX (R : Ops σ) (chiR a : List σ) : List σ :=
  match a with
  | [] => []
  | t :: rest => subScaled R t (rest ++ [R.zero]) chiR

/-- `a + s * b` coefficientwise. -/
def addScaled (R : Ops σ) (s : σ) : List σ → List σ → List σ
  | a :: as, b :: bs => R.add a (R.mul s b) :: addScaled R s as bs
  | _, _ => []

/-- The product modulo `χ`, by Horner's rule on the first factor. -/
def mul (R : Ops σ) (chiR a b : List σ) : List σ :=
  a.foldl (fun acc ai => addScaled R ai (mulX R chiR acc) b) (List.replicate b.length R.zero)

/-- `X ^ n * a` modulo `χ`. -/
def mulXPow (R : Ops σ) (chiR : List σ) : Nat → List σ → List σ
  | 0, a => a
  | n + 1, a => mulXPow R chiR n (mulX R chiR a)

/-- The element `1` of length `e`. -/
def oneVec (R : Ops σ) (e : Nat) : List σ := List.replicate (e - 1) R.zero ++ [R.one]

/-- The ring `R[X] / (χ)` as a ring of codes: the same construction serves for the base
`(ℤ / p ^ c)[t] / (ν)` and for the ring `(A / p ^ c)[X] / (χ)` of a node. -/
def Ops.ext (R : Ops σ) (chiR : List σ) : Ops (List σ) where
  zero := List.replicate chiR.length R.zero
  one := oneVec R chiR.length
  add a b := List.zipWith R.add a b
  sub a b := List.zipWith R.sub a b
  mul a b := Enumeration.mul R chiR a b
  nsmul n a := a.map (R.nsmul n)
  isZero a := a.all R.isZero

/-- `a ^ n`, by repeated squaring; the first argument bounds the number of steps. -/
def npowAux (R : Ops σ) : Nat → σ → Nat → σ → σ
  | 0, _, _, acc => acc
  | fuel + 1, b, n, acc =>
    if n = 0 then acc
    else npowAux R fuel (R.mul b b) (n / 2) (if n % 2 = 1 then R.mul acc b else acc)

/-- `a ^ n`. -/
def npow (R : Ops σ) (a : σ) (n : Nat) : σ := npowAux R n a n R.one

/-! ### The base -/

/-- What the checker uses of the ring `A / p ^ c`, `A` the ring of integers of the unramified
base. -/
structure Base (σ : Type) where
  ops : Ops σ
  /-- the `p`-adic valuation, capped at the precision `c` -/
  vp : σ → Nat
  /-- congruence modulo `p ^ k` -/
  eqMod : Nat → σ → σ → Bool
  /-- the `p`-adic digit number `k`, an element of the residue field, as a number -/
  digit : σ → Nat → Nat
  /-- an inverse modulo `p` (untrusted) -/
  inv : σ → σ
  /-- representatives of the residue classes, zero first -/
  reps : List σ
  /-- a code in reduced form -/
  ok : σ → Bool

/-- The base `ℤ_p`, modulo `p ^ c`. -/
def natBase (p c : Nat) : Base Nat where
  ops := natOps (p ^ c)
  vp := vp p c
  eqMod k a b := a % p ^ k == b % p ^ k
  digit a k := a / p ^ k % p
  inv a := a ^ (p - 2) % p
  reps := List.range p
  ok a := a < p ^ c

/-- All lists of `f` digits below `p`, the zero list first. -/
def digitLists (p : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | f + 1 => (List.range p).flatMap fun d => (digitLists p f).map (d :: ·)

/-- The base `ℤ_p[ζ]`, `ν(ζ) = 0`, modulo `p ^ c`; `nuR` lists the coefficients of
`t ^ (f - 1), …, 1` of the monic `ν`. A code lists the coefficients of `ζ ^ (f - 1), …, 1`. -/
def grBase (p c : Nat) (nuR : List Nat) : Base (List Nat) where
  ops := (natOps (p ^ c)).ext nuR
  vp a := a.foldl (fun acc x => min acc (vp p c x)) c
  eqMod k a b := a.length == b.length && (List.zipWith (fun x y => x % p ^ k == y % p ^ k) a b).all id
  digit a k := a.foldl (fun acc x => acc * p + x / p ^ k % p) 0
  inv a := npow ((natOps (p ^ c)).ext nuR) a (p ^ nuR.length - 2)
  reps := List.replicate nuR.length 0 ::
    (digitLists p nuR.length).filter fun l => l.any (· != 0)
  ok a := a.length == nuR.length && a.all (· < p ^ c)

/-! ### The level bound -/

/-- For a fixed `i` with coefficient `a`, the minimum of `acc` and of
`e * v_p(C(i, j) * a) + (i - j) + (m + 1) * j` over `j = j₀, j₀ + 1, …`; the list holds
`C(i, j₀), C(i, j₀ + 1), …`. -/
def rowBound (Bs : Base σ) (e m i : Nat) (a : σ) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | j, b :: bs, acc =>
    rowBound Bs e m i a (j + 1) bs
      (min acc (e * Bs.vp (Bs.ops.nsmul b a) + (i - j) + (m + 1) * j))

/-- The minimum of `acc` and the terms of `rowBound` over all `i ≥ i₀` (coefficients `a_i` and
Pascal rows given from `i₀` on) and `1 ≤ j ≤ i`. -/
def levelBoundAux (Bs : Base σ) (e m : Nat) : Nat → List σ → List (List Nat) → Nat → Nat
  | _, [], _, acc => acc
  | _, _ :: _, [], acc => acc
  | i, a :: as, r :: rs, acc =>
    levelBoundAux Bs e m (i + 1) as rs (rowBound Bs e m i a 1 r.tail acc)

/-- A lower bound for `v_B(χ(β))` on the region of depth `m` around a root of `χ` modulo `p ^ c`:
`min (e * c) (min over 1 ≤ j ≤ i ≤ e of e * v_p(C(i, j) χ_i) + (i - j) + (m + 1) j)`. -/
def levelBound (Bs : Base σ) (c e m : Nat) (rows : List (List Nat)) (chi : List σ) : Nat :=
  levelBoundAux Bs e m 0 (chi ++ [Bs.ops.one]) rows (e * c)

/-- The exponent of the different of a monic Eisenstein polynomial `φ` of degree `e`:
`v_B(φ'(π)) = min over 1 ≤ i ≤ e of e * v_p(i φ_i) + i - 1` (capped at `e * c`). -/
def discExpAux (Bs : Base σ) (e : Nat) : Nat → List σ → Nat → Nat
  | _, [], acc => acc
  | i, a :: as, acc =>
    discExpAux Bs e (i + 1) as
      (if i = 0 then acc else min acc (e * Bs.vp (Bs.ops.nsmul i a) + (i - 1)))

@[inherit_doc discExpAux]
def discExp (Bs : Base σ) (c e : Nat) (phi : List σ) : Nat :=
  discExpAux Bs e 0 (phi ++ [Bs.ops.one]) (e * c)

/-! ### The necessary condition for a listed polynomial -/

/-- `ψ_i ≡ χ_i mod p ^ min c ⌈(V - i) / e⌉` for all `i` (lists of equal length, from index `i₀`). -/
def agrees (Bs : Base σ) (c e V : Nat) : Nat → List σ → List σ → Bool
  | _, [], [] => true
  | i, a :: as, b :: bs =>
    Bs.eqMod (min c ((V - i + (e - 1)) / e)) a b && agrees Bs c e V (i + 1) as bs
  | _, _, _ => false

/-! ### The polynomial of a child (found by an untrusted computation, then checked) -/

/-- `θ = X + γ X ^ (m + 1)` modulo `χ`. -/
def theta (R : Ops σ) (e : Nat) (chiR : List σ) (m : Nat) (gamma : σ) : List σ :=
  addScaled R gamma (mulX R chiR (oneVec R e)) (mulXPow R chiR (m + 1) (oneVec R e))

/-- `[cur, cur * θ, …, cur * θ ^ n]`. -/
def powers (R : Ops σ) (chiR th : List σ) : Nat → List σ → List (List σ)
  | 0, cur => [cur]
  | n + 1, cur => cur :: powers R chiR th n (mul R chiR cur th)

/-- `acc + ∑ c_i v_i` for coefficients `c_i` and vectors `v_i`. -/
def linComb (R : Ops σ) : List σ → List (List σ) → List σ → List σ
  | s :: ss, v :: vs, acc => linComb R ss vs (addScaled R s acc v)
  | _, _, acc => acc

/-- Given the powers `[1, θ, …, θ ^ e]`, is `χ'(θ) = θ ^ e + ∑_{i < e} χ'_i θ ^ i` zero? -/
def evalIsZero (R : Ops σ) (chi' : List σ) (pows : List (List σ)) : Bool :=
  (linComb R (chi' ++ [R.one]) pows (List.replicate chi'.length R.zero)).all R.isZero

/-- One pass: `c_k = r_k * (row_k)_k⁻¹` (inverse modulo `p`, from `pinv`), `r ← r - c_k * row_k`,
for `k = k₀, k₀ + 1, …`. Returns the `c_k` and the final residual. With lowest coefficient
first, the vector of `θ ^ i` has a unit at index `i` and multiples of `p` before it, so the system
`∑ c_i θ ^ i = r` is triangular modulo `p`; each pass gains one `p`-adic digit. -/
def passAux (R : Ops σ) : Nat → List (List σ) → List σ → List σ → List σ × List σ
  | _, [], _, r => ([], r)
  | _, _ :: _, [], r => ([], r)
  | k, row :: rows, u :: pinv, r =>
    let ck := R.mul (r.getD k R.zero) u
    let res := passAux R (k + 1) rows pinv (subScaled R ck r row)
    (ck :: res.1, res.2)

/-- `n` passes, accumulating the solution. -/
def solve (R : Ops σ) (rows : List (List σ)) (pinv : List σ) : Nat → List σ → List σ → List σ
  | 0, sol, _ => sol
  | n + 1, sol, r =>
    let res := passAux R 0 rows pinv r
    solve R rows pinv n (List.zipWith R.add sol res.1) res.2

/-- The inverses modulo `p` of the pivots `(row_k)_k`. -/
def pivotInv (R : Ops σ) (inv : σ → σ) : Nat → List (List σ) → List σ
  | _, [] => []
  | k, row :: rows => inv (row.getD k R.zero) :: pivotInv R inv (k + 1) rows

/-- The coefficients (lowest first) of the monic polynomial of degree `e` vanishing at `θ`,
from the powers `[1, θ, …, θ ^ e]` (highest coefficient first). -/
def findMinpoly (R : Ops σ) (inv : σ → σ) (c e : Nat) (pows : List (List σ)) : List σ :=
  let low := pows.map List.reverse
  let rows := low.take e
  solve R rows (pivotInv R inv 0 rows) (c + 1) (List.replicate e R.zero)
    ((low.getD e []).map fun a => R.sub R.zero a)

/-- The polynomial of the child `π' + γ π' ^ (m + 1)`, or `none` if the check fails. -/
def child (Bs : Base σ) (c e : Nat) (chi : List σ) (m : Nat) (gamma : σ) : Option (List σ) :=
  if Bs.ops.isZero gamma then some chi
  else
    let chiR := chi.reverse
    let pows := powers Bs.ops chiR (theta Bs.ops e chiR m gamma) e (oneVec Bs.ops e)
    let chi' := findMinpoly Bs.ops Bs.inv c e pows
    if chi'.length = e ∧ chi'.all Bs.ok ∧ evalIsZero Bs.ops chi' pows then some chi' else none

/-- `some (l₁ ++ … ++ lₙ)` if `f aᵢ = some lᵢ` for all `i`, and `none` otherwise. -/
def collect {α : Type} (f : α → Option (List Nat)) : List α → Option (List Nat)
  | [] => some []
  | a :: as =>
    match f a, collect f as with
    | some l, some ls => some (l ++ ls)
    | _, _ => none

/-! ### The trie of the listed polynomials

The *digit of level `H`* of a polynomial is the `p`-adic digit number `H / e` of its coefficient
number `H % e`. The test `agrees` compares exactly the digits of the levels below
`min V (e * c)`. So the listed polynomials that pass it against `χ` all lie below the node of a
trie that is reached by following the first `min V (e * c)` digits of `χ`. -/

/-- A trie of polynomials, keyed by their digits in level order. A leaf is one listed polynomial:
its index in the list, its different exponent and its coefficients. A node has a child for each
value of the next digit, and carries a bound for the different exponents below it. -/
inductive Trie (σ : Type) where
  | empty
  | leaf (idx D : Nat) (poly : List σ)
  | node (maxD : Nat) (children : List (Trie σ))

/-- The digit of level `H` of a polynomial. -/
def digit (Bs : Base σ) (e : Nat) (chi : List σ) (H : Nat) : Nat :=
  Bs.digit (chi.getD (H % e) Bs.ops.zero) (H / e)

/-- The digits of the levels `H - 1, …, 0`. -/
def digitsRev (Bs : Base σ) (e : Nat) (poly : List σ) : Nat → List Nat
  | 0 => []
  | H + 1 => digit Bs e poly H :: digitsRev Bs e poly H

namespace Trie

def isEmpty : Trie σ → Bool
  | empty => true
  | _ => false

/-- A bound for the different exponents of the polynomials below. -/
def maxD : Trie σ → Nat
  | empty => 0
  | leaf _ D _ => D
  | node maxD _ => maxD

/-- Is this the leaf of the polynomial of index `self`? -/
def isOnly (self : Nat) : Trie σ → Bool
  | leaf idx _ _ => idx == self
  | _ => false

/-- The leaves below, as triples `(index, different exponent, polynomial)`. The first argument
bounds the depth. -/
def leaves : Nat → Trie σ → List (Nat × Nat × List σ)
  | _, empty => []
  | _, leaf idx D poly => [(idx, D, poly)]
  | 0, node _ _ => []
  | f + 1, node _ cs => cs.flatMap (leaves f)

/-- The indices of the polynomials below. -/
def indices (f : Nat) (t : Trie σ) : List Nat :=
  (leaves f t).map (·.1)

/-- Follow the digits of `chi` of the levels `H, …, H + n - 1`. -/
def descend (Bs : Base σ) (e : Nat) (chi : List σ) : Nat → Nat → Trie σ → Trie σ
  | 0, _, t => t
  | n + 1, H, t =>
    match t with
    | node _ cs => descend Bs e chi n (H + 1) (cs.getD (digit Bs e chi H) empty)
    | t => t

/-- A leaf can be reached before all the digits have been compared; it is then compared in
full. -/
def confirm (Bs : Base σ) (c e V : Nat) (chi : List σ) : Trie σ → Trie σ
  | leaf idx D poly => if agrees Bs c e V 0 chi poly then leaf idx D poly else empty
  | t => t

/-- A part of the trie that contains every listed polynomial passing `agrees` against `chi`. -/
def lookup (Bs : Base σ) (c e V : Nat) (chi : List σ) (t : Trie σ) : Trie σ :=
  confirm Bs c e V chi (descend Bs e chi (min V (e * c)) 0 t)

/-- `g d t` holds for every child `t`, where `d` is its digit. -/
def allChildren (g : Nat → Trie σ → Bool) : Nat → List (Trie σ) → Bool
  | _, [] => true
  | d, t :: ts => g d t && allChildren g (d + 1) ts

/-- Every leaf sits on the path of its own digits (`path` lists the digits that lead to this
node, the last one first), and every node bounds the different exponents below it. The first
argument bounds the depth. -/
def wf (Bs : Base σ) (e : Nat) : Nat → List Nat → Trie σ → Bool
  | _, _, empty => true
  | _, path, leaf _ _ poly => digitsRev Bs e poly path.length == path
  | 0, _, node _ _ => false
  | f + 1, path, node maxD cs =>
    allChildren (fun d t => t.maxD ≤ maxD && wf Bs e f (d :: path) t) 0 cs

end Trie

/-- What the leaves of a trie of `listed` have to be: the polynomials in the order of the list,
each with its index and its different exponent. -/
def expectedLeaves (Bs : Base σ) (c e : Nat) : Nat → List (List σ) → List (Nat × Nat × List σ)
  | _, [] => []
  | i, q :: qs => (i, discExp Bs c e q, q) :: expectedLeaves Bs c e (i + 1) qs

/-- `trie` is a trie of the list `listed`: it is well formed and its leaves are exactly the
listed polynomials, in the order of the list. -/
def trieOK [BEq σ] (Bs : Base σ) (c e : Nat) (listed : List (List σ)) (trie : Trie σ) : Bool :=
  trie.wf Bs e (e * c + 1) [] && trie.leaves (e * c + 1) == expectedLeaves Bs c e 0 listed

/-- A trie of the polynomials `l` (given with their indices and different exponents, in the order
of their digits), from the level `H` on. The first argument bounds the depth. -/
def Trie.build (Bs : Base σ) (e : Nat) : Nat → Nat → List (Nat × Nat × List σ) → Trie σ
  | _, _, [] => .empty
  | _, _, [x] => .leaf x.1 x.2.1 x.2.2
  | 0, _, _ => .empty
  | fuel + 1, H, l =>
    .node (l.foldl (fun m x => max m x.2.1) 0)
      ((List.range Bs.reps.length).map fun d =>
        Trie.build Bs e fuel (H + 1) (l.filter fun x => digit Bs e x.2.2 H == d))

/-- A trie of `listed`, computed from the list. Nothing is proved about it: `trieOK` checks it,
as it checks a trie given as data. -/
def mkTrie (Bs : Base σ) (c e : Nat) (listed : List (List σ)) : Trie σ :=
  Trie.build Bs e (e * c + 1) 0 (expectedLeaves Bs c e 0 listed)

/-! ### The tree -/

/-- Explore the region of depth `m` around the root `π'` of `chi` modulo `p ^ c`. The listed
polynomials that may still have a root there are looked up in `trie`; `self` is the index of the
polynomial that defines the field. The result lists the survivors at the leaves; `none` means
that the fuel ran out or a check failed. -/
def explore (Bs : Base σ) (c e : Nat) (rows : List (List Nat)) (trie : Trie σ) (self : Nat) :
    Nat → Nat → List σ → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, m, chi =>
    let V := levelBound Bs c e m rows chi
    let T := trie.lookup Bs c e V chi
    if T.isEmpty then some []
    else if T.maxD < m + 1 && (T.isOnly self || e * c ≤ V) then some (T.indices (e * c + 1))
    else
      collect (fun gamma =>
        match child Bs c e chi m gamma with
        | none => none
        | some chi' => explore Bs c e rows trie self fuel (m + 1) chi') Bs.reps

/-- `a ^ n`, by repeated multiplication (for small `n`). -/
def pw (R : Ops σ) (a : σ) : Nat → σ
  | 0 => R.one
  | n + 1 => R.mul (pw R a n) a

/-- `δ ^ e φ(X / δ)`: the polynomial of `δ π` (coefficients from index `i₀` on). -/
def scalePoly (R : Ops σ) (e : Nat) (delta : σ) : Nat → List σ → List σ
  | _, [] => []
  | i, a :: as => R.mul a (pw R delta (e - i)) :: scalePoly R e delta (i + 1) as

/-- The survivors at the leaves of the whole tree of the field defined by the polynomial `phi`:
every uniformizer is `≡ δ π mod π ^ 2` for exactly one nonzero representative `δ`. -/
def rootLeaves (Bs : Base σ) (c e fuel : Nat) (trie : Trie σ) (self : Nat) (phi : List σ) :
    Option (List Nat) :=
  collect (fun delta =>
    explore Bs c e (pascalRows e [1]) trie self fuel 1 (scalePoly Bs.ops e delta 0 phi))
    Bs.reps.tail

/-! ### The checks of a class -/

/-- The trees of the field of the listed polynomial `t`, one for each automorphism of the base
(`twists`, applied to the coefficients), have `w` leaves in total, and only `t` itself survives
at them: no other listed polynomial defines an isomorphic field, and the field has at most `w`
automorphisms. -/
def checkTarget (Bs : Base σ) (c e fuel : Nat) (twists : List (σ → σ)) (trie : Trie σ)
    (listed : List (List σ)) (w t : Nat) : Bool :=
  match collect (fun tw => rootLeaves Bs c e fuel trie t ((listed.getD t []).map tw)) twists with
  | none => false
  | some l => l.all (· == t) && l.length == w

/-- `checkTarget` for the targets `t₀, t₀ + 1, …` with the claimed numbers of automorphisms
`ws`. -/
def checkTargets (Bs : Base σ) (c e fuel : Nat) (twists : List (σ → σ)) (trie : Trie σ)
    (listed : List (List σ)) : Nat → List Nat → Bool
  | _, [] => true
  | t, w :: ws =>
    checkTarget Bs c e fuel twists trie listed w t &&
      checkTargets Bs c e fuel twists trie listed (t + 1) ws

/-- A listed polynomial is given by `e` codes in reduced form, all divisible by `p`, the constant
one not by `p ^ 2`; and the precision is large enough for its different exponent to be seen. -/
def polyOK (Bs : Base σ) (c e : Nat) (phi : List σ) : Bool :=
  1 < c && phi.length == e && phi.all (fun a => Bs.ok a && 1 ≤ Bs.vp a) &&
    Bs.vp (phi.headD Bs.ops.zero) == 1 && discExp Bs c e phi < e * c

/-- `∑ₜ (W / wₜ) * q ^ (D - Dₜ)`: the numerator of `∑ₜ 1 / (wₜ q ^ Dₜ)` over the common
denominator `W q ^ D`. -/
def massNum (q W D : Nat) : List Nat → List Nat → Nat
  | w :: ws, d :: ds => W / w * q ^ (D - d) + massNum q W D ws ds
  | _, _ => 0

/-- `∑ₜ 1 / (wₜ q ^ Dₜ) = 1 / (f q ^ (e - 1))`, cleared of denominators: with `W` a common
multiple of the `wₜ` and `D` a bound for the `Dₜ`,
`f q ^ (e - 1) ∑ₜ (W / wₜ) q ^ (D - Dₜ) = W q ^ D`. Here `q = p ^ f` and `Dₜ` is the different
exponent over the base, so that `q ^ Dₜ = p ^ (f Dₜ)` is the discriminant of the field. -/
def massOK (q f e : Nat) (ws Ds : List Nat) : Bool :=
  let W := ws.foldl Nat.lcm 1
  let D := Ds.foldl max 0
  W != 0 && ws.all (fun w => w != 0 && W % w == 0) && Ds.all (· ≤ D) &&
    f * q ^ (e - 1) * massNum q W D ws Ds == W * q ^ D

/-- The static part of the check of the class of ramification index `e` and residue degree `f`
given by `listed`, with claimed automorphism counts `ws`. -/
def classOK (Bs : Base σ) (q f c e : Nat) (listed : List (List σ)) (ws : List Nat) : Bool :=
  2 ≤ e && ws.length == listed.length && listed.all (polyOK Bs c e) &&
    massOK q f e ws (listed.map (discExp Bs c e))

/-! ### The unramified base: certificates

For `f > 1` the base is `ℤ_p[t] / (ν)`. The kernel checks that `ν` is irreducible modulo `p`, and
is given the conjugates of `t`. -/

/-- The code of `n`, as an element of `R[t] / (ν)` (`f` the degree of `ν`). -/
def constCode (G : Ops (List Nat)) (n : Nat) : List Nat := G.nsmul n G.one

/-- `∑ aⱼ sʲ` for the code `a` of an element of the base and the code `s` of a conjugate of `t`:
the image of `a` under the automorphism `t ↦ s`. -/
def twist (G : Ops (List Nat)) (s a : List Nat) : List Nat :=
  a.foldl (fun acc x => G.add (G.mul acc s) (constCode G x)) G.zero

/-- `ν(s)`. -/
def evalNu (G : Ops (List Nat)) (nuR s : List Nat) : List Nat :=
  twist G s (1 :: nuR)

/-- Are the codes `s₁, s₂, …` pairwise distinct modulo `p`? -/
def pairwiseDistinct (Bs : Base (List Nat)) : List (List Nat) → Bool
  | [] => true
  | s :: ss => ss.all (fun s' => !Bs.eqMod 1 s s') && pairwiseDistinct Bs ss

/-- `conjs` lists the codes of the `f` conjugates of `t` modulo `p ^ c`: `f` roots of `ν`,
pairwise distinct modulo `p`; and the coefficients of `ν` are reduced modulo `p ^ c`. -/
def conjOK (p c : Nat) (nuR : List Nat) (conjs : List (List Nat)) : Bool :=
  let Bs := grBase p c nuR
  nuR.all (· < p ^ c) && conjs.length == nuR.length &&
    conjs.all (fun s => Bs.ok s && Bs.ops.isZero (evalNu Bs.ops nuR s)) && pairwiseDistinct Bs conjs

/-! ### The residue field `𝔽_p[t] / (ν)`

The tests that compute in the residue field of the base (that `ν` is irreducible, and the power
test of the tame classes) use it through an implementation, so that they run on lists of
coefficients or on any faster representation with the same specification
(`ResImpl.Sound` in `Enumeration/Irreducible.lean`). -/

/-- An implementation of the field `𝔽_p[t] / (ν)`: the ring operations on some type of codes,
and the passage from and to the list of the coefficients of `t ^ (f - 1), …, 1`. -/
structure ResImpl (τ : Type) where
  ops : Ops τ
  /-- the element with the given coefficients (any natural numbers) -/
  ofList : List Nat → τ
  /-- the coefficients, reduced modulo `p` -/
  toList : τ → List Nat

/-- The implementation by lists of coefficients. -/
def listRes (p : Nat) (nuR : List Nat) : ResImpl (List Nat) where
  ops := (natOps p).ext (nuR.map (· % p))
  ofList l := l.map (· % p)
  toList l := l

/-! Packed numbers: the element `∑ aᵢ tⁱ` of `𝔽_p[t] / (ν)`, `aᵢ < p`, is the natural number
`∑ aᵢ Bⁱ` for a base `B > 2 f p ^ 2`. The product of two elements is then one product of natural
numbers, in which no coefficient reaches `B`, followed by the reduction modulo `ν` and modulo
`p`. The kernel multiplies natural numbers in one step, so this is much faster than lists. -/

/-- The base of the packed numbers: a power of `2` above `2 f p ^ 2`. -/
def packBase (p f : Nat) : Nat := 2 ^ (Nat.log2 (2 * f * p * p) + 1)

/-- Remove the coefficients of `t ^ (f + n - 1), …, t ^ f`, replacing `t ^ f` by `-ν`, whose
packed number is `negNu`. -/
def packReduce (p f B negNu : Nat) : Nat → Nat → Nat
  | 0, z => z
  | n + 1, z =>
    let d := z / B ^ (f + n)
    packReduce p f B negNu n (z - d * B ^ (f + n) + d % p * negNu * B ^ n)

/-- Reduce the `n` lowest coefficients modulo `p`, and drop the others. -/
def packNorm (p B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, z => z % B % p + B * packNorm p B n (z / B)

/-- The packed number of a list of coefficients (highest first), reduced modulo `p`. -/
def packList (p B : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | a :: l, acc => packList p B l (acc * B + a % p)

/-- The `n` lowest coefficients of a packed number, highest first. -/
def unpackList (B : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, z, acc => unpackList B n (z / B) (z % B :: acc)

/-- The implementation by packed numbers. -/
def packedRes (p : Nat) (nuR : List Nat) : ResImpl Nat :=
  let f := nuR.length
  let B := packBase p f
  let negNu := packList p B (nuR.map fun a => p - a % p) 0
  { ops :=
      { zero := 0
        one := 1
        add := fun a b => packNorm p B f (a + b)
        sub := fun a b => packNorm p B f (a + (p - 1) * b)
        mul := fun a b => packNorm p B f (packReduce p f B negNu (f - 1) (a * b))
        nsmul := fun n a => packNorm p B f (n % p * a)
        isZero := fun a => a == 0 }
    ofList := fun l => packList p B l 0
    toList := fun z => unpackList B f z [] }

/-- The code of `t` in `R[t] / (ν)`, `ν` of degree `f ≥ 1`. -/
def tCode (R : Ops Nat) (nuR : List Nat) : List Nat :=
  mulX R nuR (oneVec R nuR.length)

/-- `[x, x ^ p, …, x ^ (p ^ n)]`. -/
def frobList (G : Ops σ) (p : Nat) : Nat → σ → List σ
  | 0, x => [x]
  | n + 1, x => x :: frobList G p n (npow G x p)

variable {τ : Type}

/-- Is `h = (d, v)` with `d < f` and `v` the list of the inverse of `t ^ (p ^ d) - t`? Here `fr`
is the list of the `t ^ (p ^ k)`. -/
def invOK (I : ResImpl τ) (f : Nat) (t : τ) (fr : List τ) (h : Nat × List Nat) : Bool :=
  h.1 < f && h.2.length == f &&
    I.ops.isZero (I.ops.sub
      (I.ops.mul (I.ops.sub (fr.getD h.1 I.ops.zero) t) (I.ofList h.2)) I.ops.one)

/-- **`ν` is irreducible modulo `p`** (Rabin's test): in `𝔽_p[t] / (ν)`, `t ^ (p ^ f) = t`, and
every proper divisor of `f` divides some `d < f` for which `t ^ (p ^ d) - t` is invertible.
`invs` lists such `d`, each with the inverse, which the test only has to multiply. -/
def irredOK (I : ResImpl τ) (p : Nat) (nuR : List Nat) (invs : List (Nat × List Nat)) : Bool :=
  let f := nuR.length
  let t := I.ofList (tCode (natOps p) (nuR.map (· % p)))
  let fr := frobList I.ops p f t
  1 ≤ f && I.ops.isZero (I.ops.sub (fr.getD f I.ops.zero) t) && invs.all (invOK I f t fr) &&
    (List.range f).all fun d => d == 0 || f % d != 0 || invs.any fun h => h.1 % d == 0

end Enumeration
