import Enumeration.Checker

/-!
# A checker for the defining polynomial over `ℚ_p`: computation

A field of the LMFDB with ramification index `e > 1` and residue degree `f > 1` is given twice:
by an unramified polynomial `ν` and an Eisenstein polynomial `φ` over `ℤ_p[t] / (ν)` (columns
`unram` and `eisen`), and by one polynomial `g` of degree `e f` over `ℤ_p` (column `coeffs`).
`linkOK` is a test which implies that a root of `g` generates the field of `(ν, φ)`.

Let `B` be the ring of integers of the field of `(ν, φ)`, with uniformizer `π`, `φ(π) = 0`. The
test is given an element `θ₀` of `B` modulo `p ^ c`, as the list of the `e` codes of its
coefficients of `π ^ (e - 1), …, 1`, and computes in `(A / p ^ c)[X] / (φ)`:

* `v_B(g(θ₀)) > 2 v_B(g'(θ₀))`, so that Newton's method gives a root `θ` of `g` in `B`, with
  `θ ≡ θ₀ mod π ^ 2`;
* `v_B(ν(θ₀)) = 1` and `v_B(ν'(θ₀)) = 0`, so that `ℚ_p(θ)` has ramification index `e` and
  residue degree `f`, and so is the whole field.

Everything in this file is a computation on natural numbers and lists, and the Lean kernel can
evaluate it. The proofs are in `Enumeration/Link.lean`.
-/

namespace Enumeration

variable {σ : Type}

/-- The value at `a` of the polynomial `∑ gᵢ Xⁱ` with natural coefficients (lowest first), in a
ring of codes. -/
def evalNatPoly (R : Ops σ) (g : List Nat) (a : σ) : σ :=
  g.foldr (fun n acc => R.add (R.nsmul n R.one) (R.mul a acc)) R.zero

/-- `[k g₀, (k + 1) g₁, …]`. -/
def derivAux : Nat → List Nat → List Nat
  | _, [] => []
  | k, n :: l => k * n :: derivAux (k + 1) l

/-- The coefficients of the derivative of `∑ gᵢ Xⁱ`. -/
def derivNat (g : List Nat) : List Nat := derivAux 1 g.tail

/-- The minimum of `acc` and of `e * v_p(aⱼ) + (i + j)` over the list `a₀, a₁, …`. -/
def valExtAux (Bs : Base σ) (e : Nat) : Nat → List σ → Nat → Nat
  | _, [], acc => acc
  | i, a :: as, acc => valExtAux Bs e (i + 1) as (min acc (e * Bs.vp a + i))

/-- The valuation in `B` of the element `∑ aᵢ πⁱ` (codes listed highest first), capped at the
precision: `min (e * c) (min over i of e * v_p(aᵢ) + i)`. -/
def valExt (Bs : Base σ) (c e : Nat) (a : List σ) : Nat := valExtAux Bs e 0 a.reverse (e * c)

/-- **The test for a defining polynomial.** `nuR` lists the coefficients of `t ^ (f - 1), …, 1` of
`ν`, `g` those of `1, x, …, x ^ (e f)` of the monic `g` (as in the LMFDB's column `coeffs`), `phi`
the codes of the coefficients of `1, …, X ^ (e - 1)` of `φ`, and `th` the codes of the
coefficients of `π ^ (e - 1), …, 1` of `θ₀`. -/
def linkOK (Bs : Base σ) (c e : Nat) (nuR g : List Nat) (phi th : List σ) : Bool :=
  let R := Bs.ops.ext phi.reverse
  let nu := nuR.reverse ++ [1]
  let k := valExt Bs c e (evalNatPoly R (derivNat g) th)
  let m := valExt Bs c e (evalNatPoly R g th)
  th.length == e && th.all Bs.ok && g.length == e * nuR.length + 1 && g.getLast? == some 1 &&
    decide (2 * k + 1 ≤ m) && decide (k + 2 ≤ m) &&
    valExt Bs c e (evalNatPoly R nu th) == 1 &&
    valExt Bs c e (evalNatPoly R (derivNat nu) th) == 0

/-- The test `linkOK` for every row of a class: the defining polynomials `gs`, the listed
polynomials `phis` and the elements `ths`, row by row. -/
def linksOK (Bs : Base σ) (c e : Nat) (nuR : List Nat) :
    List (List Nat) → List (List σ) → List (List σ) → Bool
  | [], [], [] => true
  | g :: gs, phi :: phis, th :: ths =>
    linkOK Bs c e nuR g phi th && linksOK Bs c e nuR gs phis ths
  | _, _, _ => false

end Enumeration
