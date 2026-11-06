import Mathlib.FieldTheory.Galois.Basic

/-!
# Automorphisms of a separable quadratic extension

A separable quadratic extension `E / F` is Galois (`Algebra.IsQuadraticExtension` is normal, and
separable plus normal is Galois), so it has as many `F`-automorphisms as its degree:
`Nat.card (E ≃ₐ[F] E) = 2` (`natCard_algEquiv_eq_two`). Concretely these are the identity and
conjugation. For a subextension of the separable closure of a local field this is the weight
`MassFormula.w` of the mass formula.
-/

namespace PadicFields.Quadratic

/-- A separable quadratic extension has exactly two automorphisms. -/
theorem natCard_algEquiv_eq_two (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsSeparable F E] (h : Module.finrank F E = 2) : Nat.card (E ≃ₐ[F] E) = 2 := by
  have : Algebra.IsQuadraticExtension F E := ⟨h⟩
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ h
  have : IsGalois F E := Algebra.IsQuadraticExtension.isGalois F E
  rw [IsGalois.card_aut_eq_finrank, h]

end PadicFields.Quadratic
