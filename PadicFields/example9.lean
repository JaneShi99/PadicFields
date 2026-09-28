import PadicFields.example8

/-!
# The automorphism counts of `ℚ₃(√−3)` and `ℚ₃(√−6)`

Part 2, step 2. A separable quadratic extension `E / F` is Galois (`Algebra.IsQuadraticExtension`
is normal, and separable plus normal is Galois), so it has as many `F`-automorphisms as its degree:
`Nat.card (E ≃ₐ[F] E) = 2` (`natCard_algEquiv_eq_two`). Concretely these are the identity and
conjugation, which for `X² + 3` and `X² + 6` sends the generator to its negative.

Applied to the intermediate-field models `K'`, `L'` of milestone 2, whose degree over `ℚ₃` is `2`
by `K'_mem_sigma`/`L'_mem_sigma` and which are separable as subfields of the separable closure,
this gives `MassFormula.w K' = 2` and `MassFormula.w L' = 2` (`w_K'`, `w_L'`). The general lemma
applies equally to the unramified quadratic extension once it is constructed.
-/

open ValuativeRel MassFormula

namespace PadicFields.Example9

/-- A separable quadratic extension has exactly two automorphisms. -/
theorem natCard_algEquiv_eq_two (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] (h : Module.finrank F E = 2) : Nat.card (E ≃ₐ[F] E) = 2 := by
  have : Algebra.IsQuadraticExtension F E := ⟨h⟩
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ h
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
  rw [IsGalois.card_aut_eq_finrank, h]

/-- `ℚ₃(√−3)` has exactly two `ℚ₃`-automorphisms. -/
theorem w_K' : w Example2.K' = 2 :=
  natCard_algEquiv_eq_two ℚ_[3] Example2.K' (mem_sigma.1 Example2.K'_mem_sigma).1

/-- `ℚ₃(√−6)` has exactly two `ℚ₃`-automorphisms. -/
theorem w_L' : w Example2.L' = 2 :=
  natCard_algEquiv_eq_two ℚ_[3] Example2.L' (mem_sigma.1 Example2.L'_mem_sigma).1

end PadicFields.Example9
