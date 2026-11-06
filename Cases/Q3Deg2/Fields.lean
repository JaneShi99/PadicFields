import PadicFields.Eisenstein

/-!
# The case `(p, n) = (3, 2)`: the three quadratic fields over `ℚ₃`

The candidate quadratic extensions of `ℚ₃`, as quotient models and as subfields of the separable
closure (the framework of `MassFormula`). Everything else in `Cases/Q3Deg2/` is about these fields.

* **The ramified pair.** `X² + 3` and `X² + 6` are Eisenstein, hence irreducible
  (`irreducible_three`, `irreducible_six`, from `PadicFields.Eisenstein`). This gives the quotient
  fields `K = ℚ₃[x]/(x² + 3)`, `L = ℚ₃[x]/(x² + 6)` of degree `2` (`finrank_K`, `finrank_L`) and,
  for chosen roots `root3`, `root6` in the separable closure, the subfields `K' = ℚ₃(√−3)`,
  `L' = ℚ₃(√−6)` of degree `2` (`finrank_K'`, `finrank_L'`), identified with the quotient models by
  `equiv_K`, `equiv_L`. Their invariants are read off in `Ramified.lean`.
* **The unramified candidate.** `g = X² + 2X + 2` takes the values `2, 2, 1` modulo `3`, so it has
  no root in `𝔽₃` and is irreducible there; a monic polynomial over `ℤ₃` with irreducible
  reduction is irreducible over `ℤ₃`, and Gauss's lemma passes to `ℚ₃` (`irreducible_g`). Hence
  `U = ℚ₃[X]/(g)` is a field of degree `2` (`finrank_U`), a root `rootU` of `g` in the separable
  closure generates `U' = ℚ₃(rootU)` of degree `2` (`finrank_U'`) with minimal polynomial `g`
  (`minpoly_rootU`) and `rootU` integral over `𝒪[ℚ₃]` (`isIntegral_rootU`), and `equiv_U`
  identifies the two models. Its invariants `e = 1`, `f = 2` are computed in `Unramified.lean`.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField PadicFields

namespace Q3Deg2

/-! ### The ramified pair: `X² + 3` and `X² + 6` -/

theorem irreducible_three : Irreducible (X ^ 2 + C (3 : ℚ_[3])) :=
  Eisenstein.irreducible_X_sq_add_C (p := 3) 3 (by decide) (by decide)

theorem irreducible_six : Irreducible (X ^ 2 + C (6 : ℚ_[3])) :=
  Eisenstein.irreducible_X_sq_add_C (p := 3) 6 (by decide) (by decide)

instance : Fact (Irreducible (X ^ 2 + C (3 : ℚ_[3]))) := ⟨irreducible_three⟩
instance : Fact (Irreducible (X ^ 2 + C (6 : ℚ_[3]))) := ⟨irreducible_six⟩

/-- `K = ℚ₃[x]/(x² + 3)`. -/
abbrev K : Type := AdjoinRoot (X ^ 2 + C (3 : ℚ_[3]))

/-- `L = ℚ₃[x]/(x² + 6)`. -/
abbrev L : Type := AdjoinRoot (X ^ 2 + C (6 : ℚ_[3]))

example : Field K := inferInstance
example : Field L := inferInstance

instance : FiniteDimensional ℚ_[3] K := (monic_X_pow_add_C _ two_ne_zero).finite_adjoinRoot
instance : FiniteDimensional ℚ_[3] L := (monic_X_pow_add_C _ two_ne_zero).finite_adjoinRoot

theorem finrank_K : Module.finrank ℚ_[3] K = 2 :=
  finrank_quotient_span_eq_natDegree.trans natDegree_X_pow_add_C

theorem finrank_L : Module.finrank ℚ_[3] L = 2 :=
  finrank_quotient_span_eq_natDegree.trans natDegree_X_pow_add_C

theorem degree_X_sq_add_C_ne_zero (a : ℚ_[3]) : (X ^ 2 + C a).degree ≠ 0 := by
  rw [degree_X_pow_add_C two_pos]; decide

/-- A root of `x² + 3` in the separable closure of `ℚ₃`. -/
def root3 : SeparableClosure ℚ_[3] :=
  Classical.choose (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (3 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 3) irreducible_three.separable)

theorem aeval_root3 : aeval root3 (X ^ 2 + C (3 : ℚ_[3])) = 0 :=
  Classical.choose_spec (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (3 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 3) irreducible_three.separable)

/-- A root of `x² + 6` in the separable closure of `ℚ₃`. -/
def root6 : SeparableClosure ℚ_[3] :=
  Classical.choose (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (6 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 6) irreducible_six.separable)

theorem aeval_root6 : aeval root6 (X ^ 2 + C (6 : ℚ_[3])) = 0 :=
  Classical.choose_spec (IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[3])
    (X ^ 2 + C (6 : ℚ_[3])) (degree_X_sq_add_C_ne_zero 6) irreducible_six.separable)

/-- `K' = ℚ₃(√-3)`, as a subfield of the separable closure. -/
abbrev K' : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) := ℚ_[3]⟮root3⟯

/-- `L' = ℚ₃(√-6)`, as a subfield of the separable closure. -/
abbrev L' : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) := ℚ_[3]⟮root6⟯

theorem finrank_K' : Module.finrank ℚ_[3] K' = 2 :=
  Eisenstein.finrank_adjoin 3 (by decide) (by decide) aeval_root3

theorem finrank_L' : Module.finrank ℚ_[3] L' = 2 :=
  Eisenstein.finrank_adjoin 6 (by decide) (by decide) aeval_root6

/-- The quotient model `K` is `K'`. -/
def equiv_K : K ≃ₐ[ℚ_[3]] K' := Eisenstein.adjoinRootEquiv 3 (by decide) (by decide) aeval_root3

/-- The quotient model `L` is `L'`. -/
def equiv_L : L ≃ₐ[ℚ_[3]] L' := Eisenstein.adjoinRootEquiv 6 (by decide) (by decide) aeval_root6

/-! ### The unramified candidate: `X² + 2X + 2` -/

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

end Q3Deg2

end
