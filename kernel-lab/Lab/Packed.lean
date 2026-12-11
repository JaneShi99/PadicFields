import Enumeration.Checker

/-! Prototype: the check `χ'(θ) ≡ 0` of a child, `θ = X + γ X^(m+1)` in `(ℤ/p^c)[X]/(χ)`, on packed
numbers (Kronecker substitution): a polynomial of degree `< k` with coefficients `aᵢ` is the natural
number `∑ aᵢ 2^(w i)`. A product of polynomials is one product of natural numbers; reduction modulo
`χ` is Barrett's (`μ = ⌊X^(2e-2)/χ⌋`), exact for a monic divisor. Coefficients are reduced modulo
`M = p^c` by a mask (`p = 2`) or by a packed Barrett step (odd `p`). -/

namespace Lab.Pk

/-- `∑ aᵢ 2^(w i)`, lowest first. -/
def pack (w : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => a + (pack w as <<< w)

/-- `∑_{i<k} x 2^(w i)`. -/
def rep (w x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => x + (rep w x k <<< w)

/-- The `k` lowest slots, highest first. -/
def unpack (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, z => (z &&& ((1 <<< w) - 1)) :: unpack w k (z >>> w)

/-- Everything a node's checks need, computed once per node from `χ`. -/
structure Ctx where
  w : Nat        -- slot width
  e : Nat
  M : Nat        -- p ^ c
  two : Bool     -- p = 2: reduce by mask
  maskM : Nat    -- p = 2: slots of 2^c - 1 (4e slots)
  sB : Nat       -- odd p: Barrett shift
  muB : Nat      -- odd p: ⌊2^sB / M⌋
  lowB : Nat     -- odd p: slots of 2^(w - sB) - 1
  repM : Nat     -- odd p: slots of M
  low : Nat      -- the e lowest slots, all ones
  mu : Nat       -- packed ⌊X^(2e-2)/χ⌋ mod M
  negChi : Nat   -- packed -χ mod M (degree e, leading M - 1)

/-- Reduce every slot modulo `M` (exactly for `p = 2`; into `[0, 3M)` for odd `p`). -/
@[inline] def red (C : Ctx) (x : Nat) : Nat :=
  if C.two then x &&& C.maskM
  else
    let q := ((x * C.muB) >>> C.sB) &&& C.lowB
    x - C.M * q

/-- `a * b mod (χ, M)`, inputs with slots `< 3M`, output with slots `< 3M`, `e` slots. -/
@[inline] def mulmod (C : Ctx) (a b : Nat) : Nat :=
  let P := red C (a * b)
  let hi := P >>> (C.w * C.e)
  let q := red C (hi * C.mu) >>> (C.w * (C.e - 2))
  red C (P + q * C.negChi) &&& C.low

/-- Horner: `θ^e + ∑ χ'_k θ^k` from the coefficients highest first. -/
def horner (C : Ctx) (th : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | a :: as, acc => horner C th as (red C (mulmod C acc th + a))

/-- Slot `k`, reduced modulo `M`. -/
@[inline] def slot (w M k z : Nat) : Nat := ((z >>> (w * k)) &&& ((1 <<< w) - 1)) % M

/-- Long division of `X^(2e-2)` by `χ`, packed (untrusted): the quotient `⌊X^(2e-2)/χ⌋ mod M`.
`k` runs down from `2e-2` to `e`. -/
def muAux (w M e : Nat) (negChi : Nat) (redf : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, q => q
  | n + 1, a, q =>
    let k := e + n
    let c := slot w M k a
    muAux w M e negChi redf n (redf (a + c * (negChi <<< (w * n)))) (q + (c <<< (w * n)))

/-- `X ^ k mod (χ, M)`, packed. -/
def xpow (C : Ctx) : Nat → Nat
  | 0 => 1
  | k + 1 => mulmod C (xpow C k) (1 <<< C.w)

def log2ceil (n : Nat) : Nat := Nat.log2 n + 1

/-- The context of a node: `chi` lowest first, without the leading `1`. -/
def mkCtx (p c : Nat) (chi : List Nat) : Ctx :=
  let e := chi.length
  let M := p ^ c
  let lm := log2ceil M
  let two := p == 2
  -- slot width: products of 3M-bounded slots summed e times, plus the odd-p Barrett headroom
  let v := 2 * lm + log2ceil (9 * e) + 1
  let w := if two then v else v + v - lm + 2
  let sB := v
  let negChi := pack w (chi.map (fun a => (M - a % M) % M) ++ [M - 1])
  let C0 : Ctx :=
    { w := w, e := e, M := M, two := two, maskM := rep w (2 ^ c - 1) (4 * e),
      sB := sB, muB := 2 ^ sB / M, lowB := rep w (2 ^ (w - sB) - 1) (4 * e),
      repM := rep w M (4 * e), low := rep w ((1 <<< w) - 1) e, mu := 0, negChi := negChi }
  let mu := muAux w M e negChi (red C0) (e - 1) (1 <<< (w * (2 * e - 2))) 0
  { C0 with mu := mu }

/-- `μ χ ≡ X^(2e-2)` above degree `e - 1`: then Barrett's quotient is exact. -/
def muOK (C : Ctx) : Bool :=
  let t := C.mu * C.negChi + (1 <<< (C.w * (2 * C.e - 2)))
  (unpack C.w (C.e - 1) (t >>> (C.w * C.e))).all (· % C.M == 0)

/-- Does `χ'` vanish at `θ = X + γ X^(m+1)` modulo `(χ, p^c)`? -/
def childOK (p c : Nat) (chi : List Nat) (m gamma : Nat) (chi' : List Nat) : Bool :=
  let C := mkCtx p c chi
  let th := red C ((1 <<< C.w) + gamma * xpow C (m + 1)) &&& C.low
  let r := horner C th chi'.reverse 1
  muOK C && (unpack C.w C.e r).all (· % C.M == 0)

end Lab.Pk
