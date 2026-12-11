import Lab.Packed

/-! The packed child check over the unramified base `A = (ℤ/p^c)[Y]/(ν)`, `f = deg ν ≥ 2`.
An element `∑ a_ij X^i Y^j` of `A[X]` is the natural number `∑ a_ij 2^(w (B i + j))`: block `i`
(`B` slots) holds the coefficient of `X^i`, slot `j` of a block the coefficient of `Y^j`. A product
of elements is one product of natural numbers (`B ≥ 2f - 1`, so a block's `Y`-degree `2f - 2`
stays inside it); every block is then reduced modulo `ν` by Barrett in `Y` (`yred`), and the
whole modulo `χ` by Barrett in `X` with coefficients in `A` (`mulmod`). Both `μ`'s are untrusted
and checked (`nuOK`, `muOK`). -/

namespace Lab.PkG
open Lab.Pk

structure Ctx where
  w : Nat
  B : Nat
  e : Nat
  f : Nat
  M : Nat
  two : Bool
  maskM : Nat
  sB : Nat
  muB : Nat
  lowB : Nat
  blkF : Nat    -- slots 0 … f-1 of every block
  blkF1 : Nat   -- slots 0 … f-2 of every block
  muNu : Nat    -- ⌊Y^(2f-2) / ν⌋, one block
  negNu : Nat   -- -ν, with M - 1 at Y^f
  lowE : Nat    -- slots 0 … f-1 of blocks 0 … e-1
  mu : Nat      -- ⌊X^(2e-2) / χ⌋
  negChi : Nat  -- -χ, with M - 1 at X^e

@[inline] def red (C : Ctx) (x : Nat) : Nat :=
  if C.two then x &&& C.maskM
  else
    let q := ((x * C.muB) >>> C.sB) &&& C.lowB
    x - C.M * q

/-- Every block modulo `ν` (blocks of `Y`-degree at most `2f - 2`). -/
@[inline] def yred (C : Ctx) (x : Nat) : Nat :=
  let x := red C x
  let H := (x >>> (C.w * C.f)) &&& C.blkF1
  let Q := (red C (H * C.muNu) >>> (C.w * (C.f - 2))) &&& C.blkF1
  red C (x + Q * C.negNu) &&& C.blkF

@[inline] def mulmod (C : Ctx) (a b : Nat) : Nat :=
  let P := yred C (a * b)
  let hi := P >>> (C.w * C.B * C.e)
  let q := yred C (hi * C.mu) >>> (C.w * C.B * (C.e - 2))
  yred C (P + q * C.negChi) &&& C.lowE

/-- A code (coefficients of `ζ^(f-1), …, 1`) as one block. -/
def packA (w : Nat) (code : List Nat) : Nat := pack w code.reverse

/-- Coefficients lowest first, as blocks. -/
def packX (w B : Nat) : List (List Nat) → Nat
  | [] => 0
  | a :: as => packA w a + (packX w B as <<< (w * B))

/-- `x ↦ ∑ slot_s (x) 2^(w s)` over `n` slots, each reduced modulo `M`. -/
def normSlots (w M n x : Nat) : Nat := pack w ((unpack w n x).map (· % M))

/-- `⌊Y^(2f-2) / ν⌋ mod M` by long division (untrusted). -/
def muNuAux (w M f negNu : Nat) (redf : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, q => q
  | n + 1, a, q =>
    let c := slot w M (f + n) a
    muNuAux w M f negNu redf n (redf (a + c * (negNu <<< (w * n)))) (q + (c <<< (w * n)))

/-- `⌊X^(2e-2) / χ⌋ mod M` by long division over `A` (untrusted). -/
def muAuxG (C : Ctx) : Nat → Nat → Nat → Nat
  | 0, _, q => q
  | n + 1, a, q =>
    let k := C.e + n
    let c := normSlots C.w C.M C.f (a >>> (C.w * C.B * k))
    muAuxG C n (yred C (a + c * (C.negChi <<< (C.w * C.B * n)))) (q + (c <<< (C.w * C.B * n)))

def xpow (C : Ctx) : Nat → Nat
  | 0 => 1
  | k + 1 => mulmod C (xpow C k) (1 <<< (C.w * C.B))

def mkCtx (p c : Nat) (nuR : List Nat) (chi : List (List Nat)) : Ctx :=
  let e := chi.length
  let f := nuR.length
  let M := p ^ c
  let lm := log2ceil M
  let two := p == 2
  let v := 2 * lm + log2ceil (9 * e * f) + 2
  let w := if two then v else v + v - lm + 2
  let B := 2 * f - 1
  let nb := 2 * e + 2
  let ns := nb * B
  let negNu := pack w (nuR.reverse.map (fun a => (M - a % M) % M) ++ [M - 1])
  let blk (k : Nat) := rep (w * B) (rep w ((1 <<< w) - 1) k)
  let C0 : Ctx :=
    { w := w, B := B, e := e, f := f, M := M, two := two, maskM := rep w (2 ^ c - 1) ns,
      sB := v, muB := 2 ^ v / M, lowB := rep w (2 ^ (w - v) - 1) ns,
      blkF := blk f nb, blkF1 := blk (f - 1) nb, muNu := 0, negNu := negNu,
      lowE := blk f e, mu := 0,
      negChi := packX w B (chi.map (fun a => a.map (fun x => (M - x % M) % M)) ++
        [List.replicate (f - 1) 0 ++ [M - 1]]) }
  let muNu := muNuAux w M f negNu (red C0) (f - 1) (1 <<< (w * (2 * f - 2))) 0
  let C1 := { C0 with muNu := muNu }
  let mu := muAuxG C1 (e - 1) (1 <<< (w * B * (2 * e - 2))) 0
  { C1 with mu := mu }

/-- `μ_ν ν ≡ Y^(2f-2)` above degree `f - 1`. -/
def nuOK (C : Ctx) : Bool :=
  let t := C.muNu * C.negNu + (1 <<< (C.w * (2 * C.f - 2)))
  (unpack C.w (C.f - 1) (t >>> (C.w * C.f))).all (· % C.M == 0)

/-- `μ χ ≡ X^(2e-2)` above degree `e - 1`. -/
def muOK (C : Ctx) : Bool :=
  let t := yred C (C.mu * C.negChi) + (1 <<< (C.w * C.B * (2 * C.e - 2)))
  (unpack C.w ((C.e - 1) * C.B) (t >>> (C.w * C.B * C.e))).all (· % C.M == 0)

def horner (C : Ctx) (th : Nat) : List (List Nat) → Nat → Nat
  | [], acc => acc
  | a :: as, acc => horner C th as (red C (mulmod C acc th + packA C.w a))

/-- Does `χ'` vanish at `θ = X + γ X^(m+1)` modulo `(χ, ν, p^c)`? -/
def childOK (p c : Nat) (nuR : List Nat) (chi : List (List Nat)) (m : Nat) (gamma : List Nat)
    (chi' : List (List Nat)) : Bool :=
  let C := mkCtx p c nuR chi
  let X := 1 <<< (C.w * C.B)
  let th := yred C (X + packA C.w gamma * xpow C (m + 1)) &&& C.lowE
  let r := horner C th chi'.reverse 1
  nuOK C && muOK C && (unpack C.w (C.e * C.B) r).all (· % C.M == 0)

end Lab.PkG
