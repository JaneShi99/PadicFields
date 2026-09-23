import PadicFields.example5

/-!
# Soundness of Panayi certificates

A valid certificate excludes roots: if `O` is a domain, `D : ResidueData O k`, and
`Cert.Valid D t`, then the node polynomial `t.poly` has no root in `O`
(`Cert.Valid.eval_ne_zero`). The proof is the induction on `t` that the certificate tree was
designed for. Given a root `x` of the node polynomial `H`, let `c = ρ x`; the branch at `c` is the
one the root must enter, because `ResidueData.exists_eq_rep_add_mul` writes `x = rep c + π y`.

* If that branch is `reject`, validity says the reduction of `H` does not vanish at `c`, while
  evaluation commutes with reduction: `(H.map ρ).eval (ρ x) = ρ (H.eval x) = 0`.
* If it continues with `G`, evaluating the normalization identity
  `H (rep c + π Y) = π ^ m G(Y)` at `y` gives `0 = π ^ m * G.eval y`. As `π ≠ 0` and `O` is a
  domain, `G.eval y = 0`, which the induction hypothesis for the valid child forbids.

Nothing here bounds the depth of the tree or shows that a certificate can be found: finiteness is
built into `Cert`, and search is left to the generator.

Applying this to `Example5.valid_certXSqAddSix` yields `Example6.no_root_X_sq_add_six`: the
polynomial `X² + 6` has no root in the ring of integers of `ℚ₃(√−3)`. Passing from the ring of
integers to the whole field, and deducing non-isomorphism, is the next step.
-/

open Polynomial

namespace PadicFields.Panayi

variable {O : Type*} [CommRing O] {k : Type*} [CommRing k]

/-- **Soundness of a certificate.** A valid certificate for `t` shows that the node polynomial
`t.poly` has no root in the domain `O`. -/
theorem Cert.Valid.eval_ne_zero [IsDomain O] {D : ResidueData O k} {t : Cert O k}
    (hv : Cert.Valid D t) (x : O) : t.poly.eval x ≠ 0 := by
  induction t generalizing x with
  | reject => exact absurd hv (Cert.not_valid_reject D)
  | node H m child ih =>
    intro hx
    rw [Cert.poly_node] at hx
    -- the root lies in the branch of its own residue
    obtain ⟨y, hy⟩ := D.exists_eq_rep_add_mul x
    rcases hchild : child (D.ρ x) with _ | ⟨G, m', child'⟩
    · -- a rejected branch: evaluation commutes with reduction
      exact hv.map_eval_ne_zero hchild (by rw [eval_map, eval₂_at_apply, hx, map_zero])
    · -- a continuing branch: cancel `π ^ m` and recurse
      have h := congrArg (Polynomial.eval y) (hv.comp_eq hchild)
      rw [eval_comp, eval_add, eval_mul, eval_C, eval_C, eval_X, ← hy, hx, eval_mul, eval_C] at h
      have hG : G.eval y = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.π_ne_zero)
      refine ih (D.ρ x) (hv.child hchild) y ?_
      rw [hchild]
      exact hG

end PadicFields.Panayi

namespace PadicFields.Example6

open PadicFields.Example5

/-- The Panayi conclusion for the example: `X² + 6` has no root in the ring of integers of
`ℚ₃(√−3)`. -/
theorem no_root_X_sq_add_six (x : OK) : x ^ 2 + 6 ≠ 0 := by
  have h := valid_certXSqAddSix.eval_ne_zero x
  simpa [Panayi.certXSqAddSix] using h

end PadicFields.Example6
