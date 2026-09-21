import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.AdjoinRoot

/-!
# The quadratic fields `ℚ₃[x]/(x² + 3)` and `ℚ₃[x]/(x² + 6)`

`x² + a` is Eisenstein over `ℤ_[p]` whenever `p ∣ a` and `p² ∤ a`, hence irreducible over
`ℤ_[p]`, and Gauss's lemma transfers irreducibility to `ℚ_[p]`. Applied to `a = 3, 6` over
`ℚ_[3]`, the quotients `K` and `L` are fields of degree `2` over `ℚ_[3]`.
-/

noncomputable section

namespace PadicFields.Example1

open Polynomial

section Eisenstein

variable {p : ℕ} [Fact p.Prime]

theorem isEisensteinAt_X_sq_add_C (a : ℤ) (h1 : (p : ℤ) ∣ a) (h2 : ¬ (p : ℤ) ^ 2 ∣ a) :
    (X ^ 2 + C (a : ℤ_[p])).IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[p]) := by
  have h0 : (X ^ 2 + C (a : ℤ_[p])).coeff 0 = (a : ℤ_[p]) := by
    rw [coeff_add, coeff_X_pow, coeff_C_zero]; norm_num
  have hc1 : (X ^ 2 + C (a : ℤ_[p])).coeff 1 = 0 := by
    rw [coeff_add, coeff_X_pow, coeff_C_of_ne_zero one_ne_zero]; norm_num
  refine (monic_X_pow_add_C _ two_ne_zero).isEisensteinAt_of_mem_of_notMem
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top ?_ ?_
  · intro i hi
    rw [natDegree_X_pow_add_C] at hi
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    interval_cases i
    · rw [h0]; exact_mod_cast Int.cast_dvd_cast _ _ h1
    · rw [hc1]; exact dvd_zero _
  · rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton, h0,
      PadicInt.pow_p_dvd_int_iff]

theorem irreducible_X_sq_add_C (a : ℤ) (h1 : (p : ℤ) ∣ a) (h2 : ¬ (p : ℤ) ^ 2 ∣ a) :
    Irreducible (X ^ 2 + C (a : ℚ_[p])) := by
  have hmonic : (X ^ 2 + C (a : ℤ_[p])).Monic := monic_X_pow_add_C _ two_ne_zero
  have hirr : Irreducible (X ^ 2 + C (a : ℤ_[p])) :=
    (isEisensteinAt_X_sq_add_C a h1 h2).irreducible (IsLocalRing.maximalIdeal.isMaximal _).isPrime
      hmonic.isPrimitive (by rw [natDegree_X_pow_add_C]; exact two_pos)
  simpa using (hmonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp hirr

end Eisenstein

theorem irreducible_three : Irreducible (X ^ 2 + C (3 : ℚ_[3])) :=
  irreducible_X_sq_add_C (p := 3) 3 (by decide) (by decide)

theorem irreducible_six : Irreducible (X ^ 2 + C (6 : ℚ_[3])) :=
  irreducible_X_sq_add_C (p := 3) 6 (by decide) (by decide)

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

end PadicFields.Example1
