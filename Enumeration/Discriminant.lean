import Enumeration.Fields
import GeneralMassFormula.Discriminant

/-!
# The discriminant exponent of the field of a listed polynomial

For a root `x` of a listed polynomial `g`, MassFormula gives `discIdeal ℚ_[p]⟮x⟯ = (N₀)` with
`N₀` the norm of `g'(x)` (`MassFormula.discIdeal_eq_span`), and `N₀ ∼ p ^ d`
(`MassFormula.associated_pow_d`). In a totally ramified extension the valuation of the norm of an
integer is the valuation of that integer (`addVal_intNorm`), so `d = v(g'(x))`, which the
checker's `discExp` bounds (`Enumeration.addVal_derivative_le`):

* `d_le_discExp`: `d ℚ_[p]⟮x⟯ ≤ discExp (natBase p c) c e phi`.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField IsDiscreteValuationRing

namespace Enumeration

variable {p : ℕ} [Fact p.Prime] {c e : ℕ} {phi : List ℕ} (hok : polyOK (natBase p c) c e phi = true)
  {x : SeparableClosure ℚ_[p]} (hx : aeval x (monicPoly (natι p) phi) = 0)

include hok hx

set_option synthInstance.maxHeartbeats 400000 in
-- The ring of integers is an `integralClosure` subtype, where instance search is expensive.
set_option maxHeartbeats 4000000 in
-- Same reason: elaboration inside the `integralClosure` subtype.
/-- The discriminant exponent of the field of a listed polynomial is at most `discExp`. -/
theorem d_le_discExp : MassFormula.d ℚ_[p]⟮x⟯ ≤ discExp (natBase p c) c e phi := by
  have hπ := PadicFields.Qp.irreducible_p (p := p)
  have hint := isIntegral_root hx
  have hintK : IsIntegral ℚ_[p] x := hint.tower_top
  have hei := isEisensteinAt_minpoly hok hx
  obtain ⟨N₀, hN₀ne, -, hnorm, hspan⟩ := MassFormula.discIdeal_eq_span ℚ_[p] hπ hint hei
  have hassoc := MassFormula.associated_pow_d ℚ_[p] hπ hN₀ne hspan
  obtain ⟨inst, hs⟩ := exists_setting hok hx
  have : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮x⟯ :=
    (IntermediateField.adjoin.powerBasis hintK).finite
  -- the generator as an element of the ring of integers, and the value of the derivative there
  have hgen := aeval_algEquiv_gen hx (AlgEquiv.refl (A₁ := ↥ℚ_[p]⟮x⟯))
  set ξ : ↥(MassFormula.integers ℚ_[p]⟮x⟯) := integralRoot hgen with hξ
  have hξroot : aeval ξ (monicPoly (natι p) phi) = 0 := aeval_integralRoot hgen
  have hξ1 := addVal_root_eq_one hs hok hξroot
  set y : ↥(MassFormula.integers ℚ_[p]⟮x⟯) := aeval ξ (derivative (monicPoly (natι p) phi)) with hy
  have hyle : addVal ↥(MassFormula.integers ℚ_[p]⟮x⟯) y ≤ (discExp (natBase p c) c e phi : ℕ) :=
    addVal_derivative_le hs hok hξroot
  -- `N₀` is the norm of `y`
  have hN : N₀ = Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮x⟯) y := by
    apply IsFractionRing.injective 𝒪[ℚ_[p]] ℚ_[p]
    rw [hnorm, Algebra.algebraMap_intNorm (A := 𝒪[ℚ_[p]]) (K := ℚ_[p]) (L := ↥ℚ_[p]⟮x⟯)
      (B := ↥(MassFormula.integers ℚ_[p]⟮x⟯)) y]
    congr 1
    rw [IntermediateField.minpoly_gen, minpoly_field_eq hok hx, derivative_map,
      aeval_map_algebraMap, hy]
    exact aeval_algebraMap_apply (A := ↥(MassFormula.integers ℚ_[p]⟮x⟯)) (B := ↥ℚ_[p]⟮x⟯) ξ
      (derivative (monicPoly (natι p) phi))
  -- the valuation of the norm of `ξ` is `1`
  have hnξ : addVal 𝒪[ℚ_[p]] (Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮x⟯) ξ) = 1 := by
    have h1 : Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮x⟯) ξ =
        (-1) ^ (IntermediateField.adjoin.powerBasis hintK).dim *
          (monicPoly (natι p) phi).coeff 0 := by
      apply IsFractionRing.injective 𝒪[ℚ_[p]] ℚ_[p]
      rw [Algebra.algebraMap_intNorm (A := 𝒪[ℚ_[p]]) (K := ℚ_[p]) (L := ↥ℚ_[p]⟮x⟯)
        (B := ↥(MassFormula.integers ℚ_[p]⟮x⟯)) ξ, map_mul, map_pow, map_neg, map_one]
      have h2 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
        (IntermediateField.adjoin.powerBasis hintK)
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
        minpoly_field_eq hok hx, coeff_map] at h2
      exact h2
    rw [h1, addVal_mul, addVal_eq_zero_iff.2 ((isUnit_neg_one (α := 𝒪[ℚ_[p]])).pow _), zero_add]
    exact addVal_coeff_zero hs hok
  -- hence the valuation of the norm of `y` is the valuation of `y`
  have hy0 : y ≠ 0 := fun h0 => by
    rw [h0, addVal_zero] at hyle
    exact absurd hyle (by simp)
  have hξirr : Irreducible ξ := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ↥(MassFormula.integers ℚ_[p]⟮x⟯)
    exact ((addVal_eq_iff_associated _ _).1 ((addVal_uniformizer hϖ).trans hξ1.symm)).irreducible hϖ
  obtain ⟨k, u, hyk⟩ := eq_unit_mul_pow_irreducible hy0 hξirr
  have hvy : addVal ↥(MassFormula.integers ℚ_[p]⟮x⟯) y = k := addVal_def y u hξirr k hyk
  have hvN : addVal 𝒪[ℚ_[p]] N₀ = k := by
    rw [hN, hyk, map_mul, map_pow, addVal_mul, addVal_pow, hnξ,
      addVal_eq_zero_iff.2 (u.isUnit.map _), zero_add, nsmul_eq_mul, mul_one]
  -- and `N₀ ∼ p ^ d`
  have hd : addVal 𝒪[ℚ_[p]] N₀ = (MassFormula.d ℚ_[p]⟮x⟯ : ℕ) := by
    rw [(addVal_eq_iff_associated _ _).2 hassoc, addVal_pow, addVal_uniformizer hπ, nsmul_eq_mul,
      mul_one]
  rw [hvy] at hyle
  rw [hvN] at hd
  have hkd : k = MassFormula.d ℚ_[p]⟮x⟯ := by exact_mod_cast hd
  rw [← hkd]
  exact_mod_cast hyle

end Enumeration

end
