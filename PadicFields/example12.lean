import PadicFields.example11

/-!
# The unramified quadratic candidate `ℚ₃[X]/(X² + 2X + 2)`

Part 2, step 5. The third quadratic extension of `ℚ₃` is defined by `g = X² + 2X + 2`. Reduced
modulo `3`, `g` takes the values `2, 2, 1` at `0, 1, 2`, so it has no root in `𝔽₃` and is
irreducible there; a monic polynomial over `ℤ₃` with irreducible reduction is irreducible over
`ℤ₃`, and Gauss's lemma passes irreducibility to `ℚ₃` (`irreducible_g`). Hence
`U = ℚ₃[X]/(g)` is a field of degree `2` (`finrank_U`).

As in `example2.lean`, a root `rootU` of `g` in the separable closure generates the intermediate
field `U' = ℚ₃(rootU)`, also of degree `2` (`finrank_U'`), with `g` as minimal polynomial
(`minpoly_rootU`) and `rootU` integral over `𝒪[ℚ₃]` (`isIntegral_rootU`); `equiv_U` identifies the
two models. That `U'` is unramified (`e = 1`, `f = 2`) is the next step.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField

namespace PadicFields.Example12

/-- The defining polynomial `X² + 2X + 2` over `ℚ₃`. -/
abbrev g : ℚ_[3][X] := X ^ 2 + 2 * X + 2

/-- The same polynomial over `ℤ₃`. -/
abbrev gInt : ℤ_[3][X] := X ^ 2 + 2 * X + 2

theorem gInt_monic : gInt.Monic := by
  unfold gInt
  monicity!

theorem g_monic : g.Monic := by
  unfold g
  monicity!

theorem natDegree_g : g.natDegree = 2 := by
  unfold g
  compute_degree!

/-- The reduction of `X² + 2X + 2` modulo `3` has no root in `𝔽₃`, hence is irreducible. -/
theorem irreducible_map_toZMod : Irreducible (gInt.map PadicInt.toZMod) := by
  have h : gInt.map PadicInt.toZMod = (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]) := by simp [gInt]
  rw [h]
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x => ?_
  · rw [show (X ^ 2 + 2 * X + 2 : (ZMod 3)[X]).natDegree = 2 by compute_degree!]
    decide
  · suffices h : ∀ x : ZMod 3, x ^ 2 + 2 * x + 2 ≠ 0 by simpa [IsRoot] using h x
    decide

/-- `X² + 2X + 2` is irreducible over `ℚ₃`: its reduction is irreducible over `𝔽₃`, so it is
irreducible over `ℤ₃`, and Gauss's lemma passes to the fraction field. -/
theorem irreducible_g : Irreducible g := by
  have hZ : Irreducible gInt :=
    gInt_monic.irreducible_of_irreducible_map PadicInt.toZMod gInt irreducible_map_toZMod
  have h := (gInt_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[3])).mp hZ
  simpa [gInt] using h

instance : Fact (Irreducible g) := ⟨irreducible_g⟩

/-- `U = ℚ₃[X]/(X² + 2X + 2)`. -/
abbrev U : Type := AdjoinRoot g

example : Field U := inferInstance

instance : FiniteDimensional ℚ_[3] U := g_monic.finite_adjoinRoot

theorem finrank_U : Module.finrank ℚ_[3] U = 2 :=
  finrank_quotient_span_eq_natDegree.trans natDegree_g

theorem degree_g_ne_zero : g.degree ≠ 0 := by
  rw [degree_eq_natDegree g_monic.ne_zero, natDegree_g]
  decide

/-- A root of `X² + 2X + 2` in the separable closure of `ℚ₃`. -/
def rootU : SeparableClosure ℚ_[3] :=
  Classical.choose (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3]) g degree_g_ne_zero
    irreducible_g.separable)

theorem aeval_rootU : aeval rootU g = 0 :=
  Classical.choose_spec (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3]) g
    degree_g_ne_zero irreducible_g.separable)

/-- `X² + 2X + 2` is the minimal polynomial of `rootU`. -/
theorem minpoly_rootU : g = minpoly ℚ_[3] rootU :=
  minpoly.eq_of_irreducible_of_monic irreducible_g aeval_rootU g_monic

/-- `rootU` is integral over the valuation ring `𝒪[ℚ₃]`. -/
theorem isIntegral_rootU : IsIntegral 𝒪[ℚ_[3]] rootU :=
  ⟨X ^ 2 + 2 * X + 2, by monicity!, by simpa [g, map_ofNat] using aeval_rootU⟩

/-- `U' = ℚ₃(rootU)`, as a subfield of the separable closure. -/
abbrev U' : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) := ℚ_[3]⟮rootU⟯

theorem finrank_U' : Module.finrank ℚ_[3] U' = 2 := by
  rw [IntermediateField.adjoin.finrank isIntegral_rootU.tower_top, ← minpoly_rootU, natDegree_g]

/-- The quotient model is the intermediate-field model. -/
def equiv_U : U ≃ₐ[ℚ_[3]] U' :=
  (AdjoinRoot.algEquivOfEq ℚ_[3] _ _ minpoly_rootU).trans
    (adjoinRootEquivAdjoin ℚ_[3] isIntegral_rootU.tower_top)

end PadicFields.Example12

end
