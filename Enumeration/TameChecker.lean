import Enumeration.Checker

/-!
# The power test for the tame classes: computation

A class with ramification index `e` prime to `p` (a *tame* class) consists, in the LMFDB, of
binomials `x ^ e + p a` over `ℤ_p[t] / (ν)`, with `a` a unit. For such a class the root bounds
that the trees give for the wild classes come from one power for each field.

Let `q = p ^ f`, `g = gcd(e, q - 1)` and `χ(a) = a ^ ((q - 1) / g)` in the residue field
`𝔽_q = 𝔽_p[t] / (ν)`. If `x ^ e + p a_j`, read through an automorphism of the base, has a root
in the field of `x ^ e + p a_t`, then `χ(a_j)` is the image of `χ(a_t)` under that automorphism,
and then it has at most `g` roots there. `tameOK` computes the `χ(a_t)` once, and compares.

The arithmetic of `𝔽_q` is used through an implementation `ResImpl`
(`Enumeration/Checker.lean`), so that the same test runs on lists of coefficients (`listRes`) or
on any faster representation with the same specification.
-/

namespace Enumeration

variable {τ : Type}

/-- `χ(a)` for the polynomial `x ^ e + p a`: the list of the coefficients of
`a ^ N` in `𝔽_p[t] / (ν)`. -/
def chiCode (I : ResImpl τ) (p N : Nat) (phi : List (List Nat)) : List Nat :=
  I.toList (npow I.ops (I.ofList ((phi.headD []).map (· / p))) N)

/-- Is `phi` of the form `x ^ e + p a`? -/
def binomialOK (p : Nat) (phi : List (List Nat)) : Bool :=
  (phi.headD []).all (· % p == 0) && phi.tail.all (·.all (· == 0))

/-- The test for the field number `t`: the conjugates of `χ(a_t)` equal to `χ(a_t)` are at most
`w / g`, and no conjugate of `χ(a_t)` is the `χ` of another field. -/
def tameTarget (Bs : Base (List Nat)) (g : Nat) (conjs chis : List (List Nat)) (w t : Nat) :
    Bool :=
  let tw := conjs.map fun s => twist Bs.ops s (chis.getD t [])
  Nat.ble ((tw.filter fun y => Bs.eqMod 1 y (chis.getD t [])).length * g) w &&
    (List.range chis.length).all fun j =>
      j == t || tw.all fun y => !Bs.eqMod 1 y (chis.getD j [])

/-- **The power test for a tame class**: `e` is prime to `p`, the listed polynomials are
binomials `x ^ e + p a`, and every field passes `tameTarget` for its claimed number of
automorphisms. -/
def tameOK (I : ResImpl τ) (p c e : Nat) (nuR : List Nat) (conjs : List (List Nat))
    (listed : List (List (List Nat))) (ws : List Nat) : Bool :=
  let Bs := grBase p c nuR
  let q := p ^ nuR.length
  let g := Nat.gcd e (q - 1)
  let chis := listed.map (chiCode I p ((q - 1) / g))
  e % p != 0 && listed.all (binomialOK p) &&
    (List.range listed.length).all fun t => tameTarget Bs g conjs chis (ws.getD t 0) t

end Enumeration
