import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.ZMod.Basic

/-!
# Panayi certificates: residue-branching root exclusion

Let `O` be a commutative ring with a nonzero element `π`, a reduction map `ρ : O →+* k` to a
residue ring `k` with kernel `(π)`, and a system of representatives `rep : k → O`; this is a
`ResidueData O k`. In the application `O` is the ring of integers of a `p`-adic field, `π` a
uniformizer and `k` the (finite) residue field.

A certificate `Cert O k` is a finite tree. A node carries a polynomial `H ∈ O[X]` and, for every
residue `c : k`, a normalization exponent `m c` and a child. The child `reject` claims that the
reduction of `H` does not vanish at `c`; a child `node G _ _` claims the exact identity
`H (rep c + π X) = π ^ (m c) * G`, so that an integral root `x = rep c + π y` of `H` would produce
the root `y` of `G`. `Valid D t` records these local conditions, and `t.poly` is the node
polynomial. Node polynomials need not be monic, and no maximality of `m c` is required.

The intended soundness statement, proved in a later step, is: if `O` is a domain and `Valid D t`,
then `t.poly` has no root in `O`. Its local ingredients are `ResidueData.exists_eq_rep_add_mul`
(every element is a representative plus a multiple of `π`) and the two branch conditions.
-/

noncomputable section

namespace PadicFields.Panayi

open Polynomial

universe u v

/-- Residue data: a nonzero element `π`, a reduction map `ρ` with kernel `(π)`, and a
representative `rep c` of every residue `c`. -/
structure ResidueData (O : Type u) [CommRing O] (k : Type v) [CommRing k] where
  /-- The uniformizer. -/
  π : O
  /-- Reduction to the residue ring. -/
  ρ : O →+* k
  /-- A representative in `O` of each residue. -/
  rep : k → O
  ρ_rep : ∀ c, ρ (rep c) = c
  ker_ρ : RingHom.ker ρ = Ideal.span {π}
  π_ne_zero : π ≠ 0

variable {O : Type u} [CommRing O] {k : Type v}

namespace ResidueData

variable [CommRing k] (D : ResidueData O k)

theorem ρ_surjective : Function.Surjective D.ρ := fun c => ⟨D.rep c, D.ρ_rep c⟩

theorem ρ_eq_zero_iff (x : O) : D.ρ x = 0 ↔ D.π ∣ x := by
  rw [← RingHom.mem_ker, D.ker_ρ, Ideal.mem_span_singleton]

/-- Every element of `O` is the representative of its residue plus a multiple of `π`. -/
theorem exists_eq_rep_add_mul (x : O) : ∃ y, x = D.rep (D.ρ x) + D.π * y := by
  obtain ⟨y, hy⟩ := (D.ρ_eq_zero_iff (x - D.rep (D.ρ x))).1 (by simp [D.ρ_rep])
  exact ⟨y, by rw [← hy]; ring⟩

end ResidueData

/-- A finite residue-branching certificate. -/
inductive Cert (O : Type u) [CommRing O] (k : Type v) : Type (max u v)
  /-- A rejected branch: the parent's polynomial has nonzero reduction at this residue. -/
  | reject : Cert O k
  /-- A node with polynomial `H` and, for every residue `c`, a normalization exponent `m c` and a
  child certificate. -/
  | node (H : O[X]) (m : k → ℕ) (child : k → Cert O k) : Cert O k

namespace Cert

/-- The node polynomial; `0` at a rejected branch. -/
def poly : Cert O k → O[X]
  | reject => 0
  | node H _ _ => H

@[simp] theorem poly_reject : (reject : Cert O k).poly = 0 := rfl

@[simp] theorem poly_node (H : O[X]) (m : k → ℕ) (child : k → Cert O k) :
    (node H m child).poly = H := rfl

variable [CommRing k]

/-- The local correctness conditions of a certificate with respect to the residue data `D`: at
every residue `c`, a rejected branch has nonzero reduced value, and a continuing branch satisfies
the exact substitution identity `H (rep c + π X) = π ^ (m c) * G` and is itself valid. A bare
`reject` is not a certificate. -/
def Valid (D : ResidueData O k) : Cert O k → Prop
  | reject => False
  | node H m child => ∀ c, match child c with
    | reject => (H.map D.ρ).eval c ≠ 0
    | node G _ _ => H.comp (C (D.rep c) + C D.π * X) = C (D.π ^ m c) * G ∧ Valid D (child c)

variable (D : ResidueData O k)

@[simp] theorem not_valid_reject : ¬ Valid D (reject : Cert O k) := id

theorem valid_node_iff (H : O[X]) (m : k → ℕ) (child : k → Cert O k) :
    Valid D (node H m child) ↔ ∀ c,
      (child c = reject → (H.map D.ρ).eval c ≠ 0) ∧
      ∀ G m' child', child c = node G m' child' →
        H.comp (C (D.rep c) + C D.π * X) = C (D.π ^ m c) * G ∧ Valid D (child c) := by
  simp only [Valid]
  refine forall_congr' fun c => ?_
  rcases hc : child c with _ | ⟨G, m', child'⟩ <;> simp

variable {D}

/-- The rejection condition at a residue `c`. -/
theorem Valid.map_eval_ne_zero {H : O[X]} {m : k → ℕ} {child : k → Cert O k}
    (hv : Valid D (node H m child)) {c : k} (hc : child c = reject) :
    (H.map D.ρ).eval c ≠ 0 :=
  (((valid_node_iff D H m child).1 hv c).1 hc)

/-- The substitution identity at a continuing residue `c`. -/
theorem Valid.comp_eq {H : O[X]} {m : k → ℕ} {child : k → Cert O k}
    (hv : Valid D (node H m child)) {c : k} {G : O[X]} {m' : k → ℕ} {child' : k → Cert O k}
    (hc : child c = node G m' child') :
    H.comp (C (D.rep c) + C D.π * X) = C (D.π ^ m c) * G :=
  (((valid_node_iff D H m child).1 hv c).2 G m' child' hc).1

/-- The child at a continuing residue `c` is valid. -/
theorem Valid.child {H : O[X]} {m : k → ℕ} {child : k → Cert O k}
    (hv : Valid D (node H m child)) {c : k} {G : O[X]} {m' : k → ℕ} {child' : k → Cert O k}
    (hc : child c = node G m' child') : Valid D (child c) :=
  (((valid_node_iff D H m child).1 hv c).2 G m' child' hc).2

end Cert

/-- The shape of the certificate for `X² + 6` over a ring with residue field `𝔽₃`: residues `1`
and `2` are rejected; at residue `0` the substitution `X = π Y` divided by `π ^ 2` leads to
`Y² − 2`, all of whose residues are rejected. Its validity in the ring of integers of
`ℚ₃(√−3)` is a later step. -/
def certXSqAddSix (O : Type u) [CommRing O] : Cert O (ZMod 3) :=
  .node (X ^ 2 + 6) (fun _ => 2) fun c =>
    if c = 0 then .node (X ^ 2 - 2) (fun _ => 0) (fun _ => .reject) else .reject

end PadicFields.Panayi

end
