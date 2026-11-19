/-!
# A root-counting checker for Eisenstein polynomials (totally ramified case, `f = 1`)

Everything in this file is a computation on natural numbers and lists; there is no mathematics
library behind it, so the Lean kernel can evaluate it. The soundness of the checker with respect
to the fields it talks about is proved elsewhere.

## What is computed

Fix a prime `p`, a degree `e ≥ 2` and a precision `c`; put `M = p ^ c`. A monic polynomial of
degree `e` is stored as the list of its coefficients of `1, X, …, X ^ (e - 1)`, each `< M`.

Let `φ` be Eisenstein, `B` the ring of integers of the field `L = ℚ_p(π)`, `φ(π) = 0`. A *node*
is a uniformizer `π'` of `B`, known through a polynomial `χ` with `χ(π') ≡ 0 mod p ^ c`, together
with a depth `m`; it stands for the region `{β ∈ B | β ≡ π' mod π' ^ (m + 1)}`.

* `levelBound` computes a number `V` such that `v_B(χ(β)) ≥ V` for every `β` in the region.
* If a listed monic polynomial `ψ` of degree `e` has a root `β` in the region then
  `e * v_p(ψ_i - χ_i) + i ≥ V` for all `i`; `agrees` tests this necessary condition.
* The region is the disjoint union of the regions of the `p` children
  `π' + γ * π' ^ (m + 1)`, `γ = 0, …, p - 1`, of depth `m + 1`. The polynomial of a child is found
  by `findMinpoly` (an untrusted computation) and then checked by `evalIsZero`.
* A node becomes a leaf once no listed polynomial is left, or once every remaining polynomial has
  at most one root in the region (`m + 1` exceeds its different exponent `discExp`).

`rootLeaves` returns, for a target polynomial, the list of the listed polynomials that survive at
the leaves, with multiplicity: an upper bound for the number of roots of each of them in `L`.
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

/-! ### The level bound -/

/-- For a fixed `i` with coefficient `a`, the minimum of `acc` and of
`e * v_p(C(i, j) * a) + (i - j) + (m + 1) * j` over `j = j₀, j₀ + 1, …`; the list holds
`C(i, j₀), C(i, j₀ + 1), …`. -/
def rowBound (p c M e m i a : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | j, b :: bs, acc =>
    rowBound p c M e m i a (j + 1) bs (min acc (e * vp p c ((b * a) % M) + (i - j) + (m + 1) * j))

/-- The minimum of `acc` and the terms of `rowBound` over all `i ≥ i₀` (coefficients `a_i` and
Pascal rows given from `i₀` on) and `1 ≤ j ≤ i`. -/
def levelBoundAux (p c M e m : Nat) : Nat → List Nat → List (List Nat) → Nat → Nat
  | _, [], _, acc => acc
  | _, _ :: _, [], acc => acc
  | i, a :: as, r :: rs, acc =>
    levelBoundAux p c M e m (i + 1) as rs (rowBound p c M e m i a 1 r.tail acc)

/-- A lower bound for `v_B(χ(β))` on the region of depth `m` around a root of `χ` modulo `p ^ c`:
`min (e * c) (min over 1 ≤ j ≤ i ≤ e of e * v_p(C(i, j) χ_i) + (i - j) + (m + 1) j)`. -/
def levelBound (p c M e m : Nat) (rows : List (List Nat)) (chi : List Nat) : Nat :=
  levelBoundAux p c M e m 0 (chi ++ [1]) rows (e * c)

/-- The exponent of the different of a monic Eisenstein polynomial `φ` of degree `e`:
`v_B(φ'(π)) = min over 1 ≤ i ≤ e of e * v_p(i φ_i) + i - 1` (capped at `e * c`). -/
def discExpAux (p c M e : Nat) : Nat → List Nat → Nat → Nat
  | _, [], acc => acc
  | i, a :: as, acc =>
    discExpAux p c M e (i + 1) as (if i = 0 then acc else min acc (e * vp p c ((i * a) % M) + (i - 1)))

@[inherit_doc discExpAux]
def discExp (p c M e : Nat) (phi : List Nat) : Nat :=
  discExpAux p c M e 0 (phi ++ [1]) (e * c)

/-! ### The necessary condition for a listed polynomial -/

/-- `ψ_i ≡ χ_i mod p ^ min c ⌈(V - i) / e⌉` for all `i` (lists of equal length, from index `i₀`). -/
def agrees (p c e V : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | i, a :: as, b :: bs =>
    (a % p ^ min c ((V - i + (e - 1)) / e) == b % p ^ min c ((V - i + (e - 1)) / e)) &&
      agrees p c e V (i + 1) as bs
  | _, _, _ => false

/-! ### Arithmetic in `(ℤ / M)[X] / (χ)`

Elements are coefficient lists of length `e`, **highest coefficient first**; `chiR` is the list
of the coefficients of `X ^ (e - 1), …, 1` of the monic `χ`. -/

/-- `a - t * f` coefficientwise modulo `M`. -/
def subScaled (M t : Nat) : List Nat → List Nat → List Nat
  | a :: as, f :: fs => (a + (M - (t * f) % M)) % M :: subScaled M t as fs
  | _, _ => []

/-- Multiplication by `X` modulo `χ`. -/
def mulX (M : Nat) (chiR a : List Nat) : List Nat :=
  match a with
  | [] => []
  | t :: rest => subScaled M t (rest ++ [0]) chiR

/-- `a + s * b` coefficientwise modulo `M`. -/
def addScaled (M s : Nat) : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + s * b) % M :: addScaled M s as bs
  | _, _ => []

/-- The product modulo `χ`, by Horner's rule on the first factor. -/
def mul (M : Nat) (chiR a b : List Nat) : List Nat :=
  a.foldl (fun acc ai => addScaled M ai (mulX M chiR acc) b) (List.replicate b.length 0)

/-- `X ^ n * a` modulo `χ`. -/
def mulXPow (M : Nat) (chiR : List Nat) : Nat → List Nat → List Nat
  | 0, a => a
  | n + 1, a => mulXPow M chiR n (mulX M chiR a)

/-- The element `1` of length `e`. -/
def oneVec (e : Nat) : List Nat := List.replicate (e - 1) 0 ++ [1]

/-- `θ = X + γ X ^ (m + 1)` modulo `χ`. -/
def theta (M e : Nat) (chiR : List Nat) (m gamma : Nat) : List Nat :=
  addScaled M gamma (mulX M chiR (oneVec e)) (mulXPow M chiR (m + 1) (oneVec e))

/-- `[cur, cur * θ, …, cur * θ ^ n]`. -/
def powers (M : Nat) (chiR th : List Nat) : Nat → List Nat → List (List Nat)
  | 0, cur => [cur]
  | n + 1, cur => cur :: powers M chiR th n (mul M chiR cur th)

/-- `acc + ∑ c_i v_i` for coefficients `c_i` and vectors `v_i`. -/
def linComb (M : Nat) : List Nat → List (List Nat) → List Nat → List Nat
  | s :: ss, v :: vs, acc => linComb M ss vs (addScaled M s acc v)
  | _, _, acc => acc

/-- Given the powers `[1, θ, …, θ ^ e]`, is `χ'(θ) = θ ^ e + ∑_{i < e} χ'_i θ ^ i` zero? -/
def evalIsZero (M : Nat) (chi' : List Nat) (pows : List (List Nat)) : Bool :=
  (linComb M (chi' ++ [1]) pows (List.replicate chi'.length 0)).all (· == 0)

/-! ### Finding the polynomial of a child (untrusted; its output is checked by `evalIsZero`)

With lowest coefficient first, the vector of `θ ^ i` has a unit at index `i` and multiples of `p`
before it, so the system `∑ c_i θ ^ i = r` is triangular modulo `p`; each pass below solves it
modulo `p` and gains one `p`-adic digit. -/

/-- One pass: `c_k = r_k * (row_k)_k⁻¹` (inverse modulo `p`), `r ← r - c_k * row_k`, for
`k = k₀, k₀ + 1, …`. Returns the `c_k` and the final residual. -/
def passAux (p M : Nat) : Nat → List (List Nat) → List Nat → List Nat × List Nat
  | _, [], r => ([], r)
  | k, row :: rows, r =>
    let ck := (r.getD k 0 * ((row.getD k 0) ^ (p - 2) % p)) % M
    let res := passAux p M (k + 1) rows (subScaled M ck r row)
    (ck :: res.1, res.2)

/-- `n` passes, accumulating the solution. -/
def solve (p M : Nat) (rows : List (List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, sol, _ => sol
  | n + 1, sol, r =>
    let res := passAux p M 0 rows r
    solve p M rows n (addScaled M 1 sol res.1) res.2

/-- The coefficients (lowest first) of the monic polynomial of degree `e` vanishing at `θ`,
from the powers `[1, θ, …, θ ^ e]` (highest coefficient first). -/
def findMinpoly (p c M e : Nat) (pows : List (List Nat)) : List Nat :=
  let low := pows.map List.reverse
  solve p M (low.take e) (c + 1) (List.replicate e 0)
    ((low.getD e []).map fun a => (M - a) % M)

/-! ### The tree -/

/-- The polynomial of the child `π' + γ π' ^ (m + 1)`, or `none` if the check fails. -/
def child (p c M e : Nat) (chi : List Nat) (m gamma : Nat) : Option (List Nat) :=
  if gamma = 0 then some chi
  else
    let chiR := chi.reverse
    let pows := powers M chiR (theta M e chiR m gamma) e (oneVec e)
    let chi' := findMinpoly p c M e pows
    if chi'.length = e ∧ evalIsZero M chi' pows then some chi' else none

/-- `some (l₀ ++ … ++ l_{n-1})` if `f i = some lᵢ` for all `i < n`, and `none` otherwise. -/
def collect (f : Nat → Option (List Nat)) : Nat → Option (List Nat)
  | 0 => some []
  | n + 1 =>
    match collect f n, f n with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- Explore the region of depth `m` around the root `π'` of `chi` modulo `p ^ c`.
`cands` are the indices of the listed polynomials that may still have a root there, `Ds` their
different exponents, `self` the index of the polynomial that defines the field. The result lists
the survivors at the leaves; `none` means that the fuel ran out or a check failed. -/
def explore (p c M e : Nat) (rows listed : List (List Nat)) (Ds : List Nat) (self : Nat) :
    Nat → Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => none
  | fuel + 1, m, chi, cands =>
    let V := levelBound p c M e m rows chi
    let cands' := cands.filter fun j => agrees p c e V 0 chi (listed.getD j [])
    if cands'.isEmpty then some []
    else if cands'.all (fun j => Ds.getD j 0 < m + 1) && (cands'.all (· == self) || e * c ≤ V) then
      some cands'
    else
      collect (fun gamma =>
        match child p c M e chi m gamma with
        | none => none
        | some chi' => explore p c M e rows listed Ds self fuel (m + 1) chi' cands') p

/-- `δ ^ e φ(X / δ)`: the polynomial of `δ π` (coefficients from index `i₀` on). -/
def scalePoly (M e delta : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, a :: as => (a * delta ^ (e - i)) % M :: scalePoly M e delta (i + 1) as

/-- The survivors at the leaves of the whole tree of the field defined by the listed polynomial
of index `self`: every uniformizer is `≡ δ π mod π ^ 2` for exactly one `δ ∈ {1, …, p - 1}`. -/
def rootLeaves (p c e fuel : Nat) (listed : List (List Nat)) (self : Nat) : Option (List Nat) :=
  collect (fun d =>
    explore p c (p ^ c) e (pascalRows e [1]) listed (listed.map (discExp p c (p ^ c) e)) self fuel 1
      (scalePoly (p ^ c) e (d + 1) 0 (listed.getD self [])) (List.range listed.length)) (p - 1)

/-! ### The checks of a class -/

/-- The tree of the field of the listed polynomial `t` has exactly `w` leaves, and only `t`
itself survives at them: no other listed polynomial has a root in that field, and `t` has at most
`w` roots there. -/
def checkTarget (p c e fuel : Nat) (listed : List (List Nat)) (w t : Nat) : Bool :=
  match rootLeaves p c e fuel listed t with
  | none => false
  | some l => l.all (· == t) && l.length == w

/-- `checkTarget` for the targets `t₀, t₀ + 1, …` with the claimed numbers of roots `ws`. -/
def checkTargets (p c e fuel : Nat) (listed : List (List Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | t, w :: ws => checkTarget p c e fuel listed w t && checkTargets p c e fuel listed (t + 1) ws

/-- A listed polynomial is given by `e` coefficients below `p ^ c`, all divisible by `p`, the
constant one not by `p ^ 2`, and its different exponent is visible at precision `c`. -/
def polyOK (p c e : Nat) (phi : List Nat) : Bool :=
  phi.length == e && phi.all (fun a => a < p ^ c && a % p == 0) && phi.headD 0 % (p * p) != 0 &&
    discExp p c (p ^ c) e phi < e * c

/-- `∑ₜ (W / wₜ) * p ^ (D - Dₜ)`: the numerator of `∑ₜ 1 / (wₜ p ^ Dₜ)` over the common
denominator `W p ^ D`. -/
def massNum (p W D : Nat) : List Nat → List Nat → Nat
  | w :: ws, d :: ds => W / w * p ^ (D - d) + massNum p W D ws ds
  | _, _ => 0

/-- `∑ₜ 1 / (wₜ p ^ Dₜ) = 1 / p ^ (e - 1)`, cleared of denominators: with `W` a common multiple of
the `wₜ` and `D` an upper bound of the `Dₜ`,
`p ^ (e - 1) * ∑ₜ (W / wₜ) * p ^ (D - Dₜ) = W * p ^ D`. -/
def massOK (p e : Nat) (ws Ds : List Nat) : Bool :=
  let W := ws.foldl Nat.lcm 1
  let D := Ds.foldl max 0
  W != 0 && ws.all (fun w => w != 0 && W % w == 0) && Ds.all (· ≤ D) &&
    p ^ (e - 1) * massNum p W D ws Ds == W * p ^ D

/-- The static part of the check of the totally ramified class of degree `e` over `ℚ_p` given by
the list of polynomials `listed` with claimed numbers of automorphisms `ws`. The dynamic part is
`checkTargets p c e fuel listed 0 ws`. -/
def classOK (p c e : Nat) (listed : List (List Nat)) (ws : List Nat) : Bool :=
  2 ≤ e && ws.length == listed.length && listed.all (polyOK p c e) &&
    massOK p e ws (listed.map (discExp p c (p ^ c) e))

end Enumeration
