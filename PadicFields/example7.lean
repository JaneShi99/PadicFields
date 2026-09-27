import PadicFields.example6

/-!
# `ℚ₃(√−3)` and `ℚ₃(√−6)` are not isomorphic

The last step of the Panayi argument. `Example6.no_root_X_sq_add_six` says that `X² + 6` has no
root in the ring of integers of `K' = ℚ₃(√−3)`; since the polynomial is monic over `𝒪[ℚ₃]`, any
root in the field `K'` is integral and so lies in that ring, hence there is none
(`no_root_K'`). A `ℚ₃`-algebra isomorphism `L' → K'` would carry the generator `√−6` of
`L' = ℚ₃(√−6)` to such a root, so no isomorphism exists, in either direction
(`isEmpty_algEquiv_L'_K'`, `isEmpty_algEquiv_K'_L'`). The equivalences `Example2.equiv_K` and
`Example2.equiv_L` transfer the conclusion to the original quotient fields `Example1.K` and
`Example1.L`.

Together with `Example3` (different `(e, f)` excludes an isomorphism) this completes Part 1 for
the pair: both fields have `e = 2`, `f = 1`, and the certificate separates them.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField

namespace PadicFields.Example7

/-- A root of `X² + 6` in `K'` is integral over `𝒪[ℚ₃]`, so it lies in the ring of integers,
where `Example6.no_root_X_sq_add_six` forbids it. -/
theorem no_root_K' (x : Example2.K') : x ^ 2 + 6 ≠ 0 := fun hx =>
  Example6.no_root_X_sq_add_six
    ⟨x, (mem_integralClosure_iff _ _).2
      ⟨X ^ 2 + C (6 : 𝒪[ℚ_[3]]), monic_X_pow_add_C _ two_ne_zero, by simpa [map_ofNat] using hx⟩⟩
    (Subtype.ext hx)

theorem root6_sq : Example2.root6 ^ 2 + 6 = 0 := by
  simpa [map_ofNat] using Example2.aeval_root6

/-- The generator `√−6` of `L'` satisfies `X² + 6`; the `Subtype.ext` crosses the coercion
`L' → SeparableClosure ℚ_[3]`, along which the generator is `root6` by definition. -/
theorem gen_root6_sq : (AdjoinSimple.gen ℚ_[3] Example2.root6) ^ 2 + 6 = 0 :=
  Subtype.ext root6_sq

/-- No `ℚ₃`-algebra isomorphism `ℚ₃(√−6) → ℚ₃(√−3)`: it would send `√−6` to a root of
`X² + 6` in `K'`. -/
theorem isEmpty_algEquiv_L'_K' : IsEmpty (Example2.L' ≃ₐ[ℚ_[3]] Example2.K') :=
  ⟨fun φ => no_root_K' (φ (AdjoinSimple.gen ℚ_[3] Example2.root6))
    (by simpa [map_ofNat] using congrArg φ gen_root6_sq)⟩

theorem isEmpty_algEquiv_K'_L' : IsEmpty (Example2.K' ≃ₐ[ℚ_[3]] Example2.L') :=
  ⟨fun φ => isEmpty_algEquiv_L'_K'.false φ.symm⟩

/-- The original quotient fields `ℚ₃[x]/(x² + 6)` and `ℚ₃[x]/(x² + 3)` are not isomorphic. -/
theorem isEmpty_algEquiv_L_K : IsEmpty (Example1.L ≃ₐ[ℚ_[3]] Example1.K) :=
  ⟨fun φ => isEmpty_algEquiv_L'_K'.false ((Example2.equiv_L.symm.trans φ).trans Example2.equiv_K)⟩

theorem isEmpty_algEquiv_K_L : IsEmpty (Example1.K ≃ₐ[ℚ_[3]] Example1.L) :=
  ⟨fun φ => isEmpty_algEquiv_L_K.false φ.symm⟩

end PadicFields.Example7

end
