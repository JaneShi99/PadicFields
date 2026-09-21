import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# The two quadratic extensions of Q₃ used in the first example

Both defining polynomials are Eisenstein over Z₃. Gauss's lemma transfers their
irreducibility to Q₃, and `AdjoinRoot` supplies the quotient fields and their degrees.
-/

noncomputable section

namespace PadicFields.Examples.QuadraticThree

open Polynomial

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The integral polynomial whose constant coefficient is `a`. -/
def integralPolynomial (a : ℤ) : Polynomial ℤ_[3] := X ^ 2 + C (a : ℤ_[3])

/-- The same polynomial over Q₃. -/
def definingPolynomial (a : ℤ) : Polynomial ℚ_[3] := X ^ 2 + C (a : ℚ_[3])

/-- The Eisenstein coefficient test for the quadratics in this example. -/
theorem integralPolynomial_eisenstein (a : ℤ) (h3 : 3 ∣ a) (h9 : ¬9 ∣ a) :
    (integralPolynomial a).IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[3]) := by
  have hmonic : (integralPolynomial a).Monic := monic_X_pow_add_C _ (by decide)
  apply hmonic.isEisensteinAt_of_mem_of_notMem (Ideal.IsMaximal.ne_top inferInstance)
  · intro i hi
    have hi2 : i < 2 := by simpa only [integralPolynomial, natDegree_X_pow_add_C] using hi
    interval_cases i
    · simp only [integralPolynomial, coeff_add, coeff_X_pow, coeff_C, ↓reduceIte]
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      simpa using (PadicInt.pow_p_dvd_int_iff (p := 3) 1 a).mpr (by simpa using h3)
    · have hcoeff : (integralPolynomial a).coeff 1 = 0 := by
        simp only [integralPolynomial, coeff_add, coeff_X_pow, coeff_C]
        norm_num
      rw [hcoeff]
      exact Ideal.zero_mem _
  · rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    simpa [integralPolynomial] using
      (show ¬(3 : ℤ_[3]) ^ 2 ∣ (a : ℤ_[3]) from
        fun h => h9 (by simpa using (PadicInt.pow_p_dvd_int_iff (p := 3) 2 a).mp h))

/-- Eisenstein over Z₃ gives irreducibility over its fraction field Q₃. -/
theorem definingPolynomial_irreducible (a : ℤ) (h3 : 3 ∣ a) (h9 : ¬9 ∣ a) :
    Irreducible (definingPolynomial a) := by
  have hmonic : (integralPolynomial a).Monic := monic_X_pow_add_C _ (by decide)
  have hirr := (integralPolynomial_eisenstein a h3 h9).irreducible
    (inferInstance : (IsLocalRing.maximalIdeal ℤ_[3]).IsPrime)
    hmonic.isPrimitive (by simp only [integralPolynomial, natDegree_X_pow_add_C]; decide)
  have hmap := (hmonic.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[3])).mp hirr
  simpa [integralPolynomial, definingPolynomial] using hmap

theorem irreducible_three : Irreducible (definingPolynomial 3) :=
  definingPolynomial_irreducible 3 (by norm_num) (by norm_num)

theorem irreducible_six : Irreducible (definingPolynomial 6) :=
  definingPolynomial_irreducible 6 (by norm_num) (by norm_num)

instance : Fact (Irreducible (definingPolynomial 3)) := ⟨irreducible_three⟩
instance : Fact (Irreducible (definingPolynomial 6)) := ⟨irreducible_six⟩

/-- Q₃[x]/(x² + 3). -/
abbrev K := AdjoinRoot (definingPolynomial 3)

/-- Q₃[x]/(x² + 6). -/
abbrev L := AdjoinRoot (definingPolynomial 6)

noncomputable instance : Field K := AdjoinRoot.instField
noncomputable instance : Field L := AdjoinRoot.instField

instance : FiniteDimensional ℚ_[3] K :=
  (show (definingPolynomial 3).Monic from monic_X_pow_add_C _ (by decide)).finite_adjoinRoot

instance : FiniteDimensional ℚ_[3] L :=
  (show (definingPolynomial 6).Monic from monic_X_pow_add_C _ (by decide)).finite_adjoinRoot

/-- The first field is quadratic over Q₃. -/
theorem finrank_K : Module.finrank ℚ_[3] K = 2 := by
  change Module.finrank ℚ_[3]
    (ℚ_[3][X] ⧸ Ideal.span {definingPolynomial 3}) = 2
  rw [finrank_quotient_span_eq_natDegree]
  simp [definingPolynomial]

/-- The second field is quadratic over Q₃. -/
theorem finrank_L : Module.finrank ℚ_[3] L = 2 := by
  change Module.finrank ℚ_[3]
    (ℚ_[3][X] ⧸ Ideal.span {definingPolynomial 6}) = 2
  rw [finrank_quotient_span_eq_natDegree]
  simp [definingPolynomial]

end PadicFields.Examples.QuadraticThree
