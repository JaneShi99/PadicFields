import Cases.Q3Deg2.Certificate
import Cases.Q3Deg2.Unramified
import PadicFields.Quadratic
import GeneralMassFormula.Partition

/-!
# The invariant values and weights of `K'`, `L'`, `U'`

The numerical data of the three candidates that enter the mass formulas, together with the
partition memberships and the sums of the weights.

* **The base.** `q ℚ_[3] = 3` (`q_eq`) and the residue characteristic is `3`
  (`ringChar_residueField`), from `PadicFields.Qp`.
* **Tameness.** On the totally ramified quadratic class `sigma ℚ_[3] 2`, `c E = 0` since `3 ∤ 2`,
  and then `d E = 1` from the bound `1 ≤ d E` (`c_eq_zero`, `d_eq_one`, MassFormula's `Tame`).
* **Automorphism counts.** `w = 2` for all three (`w_K'`, `w_L'`, `w_U'`): a separable quadratic
  extension is Galois (`PadicFields.Quadratic`).
* **The discriminant exponent of `U'`.** `d U' = 0` (`discIdeal_U'`, `d_U'`): the discriminant of
  an integral basis of an unramified extension is a unit, because `𝓂 B` is maximal
  (`Unramified.isMaximal_I`, G3b's `isUnit_discr_of_isMaximal_map`).
* **Weights.** The normalized weight `1 / (w E 3^{c E})` is `1/2` for `K'`, `L'` (`weight_K'`,
  `weight_L'`); the discriminant weight `1 / (w E 3^{d E})` is `1/6` for `K'`, `L'`
  (`discWeight_K'`, `discWeight_L'`) and `1/2` for `U'` (`discWeight_U'`).
* **Partitions.** `K', L' ∈ partition ℚ_[3] 2 1` and `U' ∈ partition ℚ_[3] 1 2`
  (`K'_mem_partition`, `L'_mem_partition`, `U'_mem_partition`).
* **Sums.** Over the distinct fields `{K', L'}` the weights sum to `1` and `1/3`
  (`sum_weight_ramified`, `sum_discWeight_ramified`); over `{K', L', U'}` the discriminant
  weights sum to `1/6 + 1/6 + 1/2 = 5/6` (`sum_discWeight`), which is also the degree-`2` mass
  of the general formula, `∑_{f ∣ 2} 1 / (f 3^{2 − f}) = 1/3 + 1/2` (`sum_divisors_two`).
-/

noncomputable section

open ValuativeRel MassFormula GeneralMassFormula PadicFields Module
open scoped ENNReal

namespace Q3Deg2.Weights

/-! ### The residue field of `ℚ₃` -/

/-- The residue field of `ℚ₃` has cardinality `3`. -/
theorem q_eq : q ℚ_[3] = 3 := Qp.q_eq

/-- The residue characteristic of `ℚ₃` is `3`. -/
theorem ringChar_residueField : ringChar 𝓀[ℚ_[3]] = 3 := Qp.ringChar_residueField

/-! ### Tameness: `c = 0` and `d = 1` on the totally ramified quadratic class -/

section Tame

variable {E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])}

/-- Totally ramified quadratic extensions of `ℚ₃` are tame: `c E = 0`. -/
theorem c_eq_zero (hE : E ∈ sigma ℚ_[3] 2) : c E = 0 :=
  (c_eq_zero_iff ℚ_[3] 2 two_pos E hE).2 (by rw [ringChar_residueField]; decide)

/-- Totally ramified quadratic extensions of `ℚ₃` have discriminant exponent `d E = 1`. -/
theorem d_eq_one (hE : E ∈ sigma ℚ_[3] 2) : d E = 1 := by
  have h1 := sub_one_le_d ℚ_[3] 2 two_pos E hE
  have h2 := c_eq_zero hE
  unfold c at h2
  rw [(mem_sigma.1 hE).1] at h2
  omega

end Tame

/-! ### Automorphism counts: `w = 2` -/

/-- `ℚ₃(√−3)` has exactly two `ℚ₃`-automorphisms. -/
theorem w_K' : w K' = 2 := Quadratic.natCard_algEquiv_eq_two ℚ_[3] K' finrank_K'

/-- `ℚ₃(√−6)` has exactly two `ℚ₃`-automorphisms. -/
theorem w_L' : w L' = 2 := Quadratic.natCard_algEquiv_eq_two ℚ_[3] L' finrank_L'

/-- `ℚ₃(√−1)` has exactly two `ℚ₃`-automorphisms. -/
theorem w_U' : w U' = 2 := Quadratic.natCard_algEquiv_eq_two ℚ_[3] U' finrank_U'

/-! ### The discriminant exponent of `U'`: `d = 0` -/

/-- The discriminant ideal of the unramified quadratic extension is the unit ideal: the
discriminant of an integral basis is a unit, because `𝓂 B` is maximal (`Unramified.isMaximal_I`,
G3b's `isUnit_discr_of_isMaximal_map`). -/
theorem discIdeal_U' : discIdeal U' = ⊤ := by
  rw [discIdeal_eq_span_discr U' (finBasis 𝒪[ℚ_[3]] (B U')), Ideal.span_singleton_eq_top]
  have := Unramified.isMaximal_I
  exact isUnit_discr_of_isMaximal_map _

/-- `d(U') = 0`. -/
theorem d_U' : d U' = 0 := by
  rw [MassFormula.d, discIdeal_U']
  exact multiplicity_of_isUnit_right (Ideal.isUnit_iff.2 rfl)

/-! ### The weights -/

theorem weight_K' : 1 / ((w K' : ℝ≥0∞) * 3 ^ c K') = 1 / 2 := by
  rw [w_K', c_eq_zero Ramified.K'_mem_sigma, pow_zero, mul_one, Nat.cast_ofNat]

theorem weight_L' : 1 / ((w L' : ℝ≥0∞) * 3 ^ c L') = 1 / 2 := by
  rw [w_L', c_eq_zero Ramified.L'_mem_sigma, pow_zero, mul_one, Nat.cast_ofNat]

theorem discWeight_K' : 1 / ((w K' : ℝ≥0∞) * 3 ^ d K') = 1 / 6 := by
  rw [w_K', d_eq_one Ramified.K'_mem_sigma, pow_one, Nat.cast_ofNat]
  norm_num

theorem discWeight_L' : 1 / ((w L' : ℝ≥0∞) * 3 ^ d L') = 1 / 6 := by
  rw [w_L', d_eq_one Ramified.L'_mem_sigma, pow_one, Nat.cast_ofNat]
  norm_num

/-- The discriminant weight of `U'` is `1 / 2`. -/
theorem discWeight_U' : 1 / ((w U' : ℝ≥0∞) * 3 ^ d U') = 1 / 2 := by
  rw [w_U', d_U', pow_zero, mul_one, Nat.cast_ofNat]

/-! ### The three fields in the `(e, f)` partitions -/

theorem K'_mem_partition : K' ∈ partition ℚ_[3] 2 1 :=
  ⟨by rw [mul_one]; exact finrank_K', Ramified.inertiaDeg_K'⟩

theorem L'_mem_partition : L' ∈ partition ℚ_[3] 2 1 :=
  ⟨by rw [mul_one]; exact finrank_L', Ramified.inertiaDeg_L'⟩

theorem U'_mem_partition : U' ∈ partition ℚ_[3] 1 2 :=
  ⟨by rw [one_mul]; exact finrank_U', Unramified.inertiaDeg_U'⟩

/-! ### Sums of the weights over the ramified pair -/

section RamifiedSums

variable [DecidableEq (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))]

/-- The normalized weights of the two ramified candidates sum to `1`. -/
theorem sum_weight_ramified :
    ∑ E ∈ ({K', L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ c E) = 1 := by
  rw [Finset.sum_pair Certificate.K'_ne_L', weight_K', weight_L', one_div,
    ENNReal.inv_two_add_inv_two]

/-- The discriminant weights of the two ramified candidates sum to `1 / 3`. -/
theorem sum_discWeight_ramified :
    ∑ E ∈ ({K', L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) = 1 / 3 := by
  rw [Finset.sum_pair Certificate.K'_ne_L', discWeight_K', discWeight_L', ENNReal.div_add_div_same,
    ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end RamifiedSums

/-! ### Arithmetic in `ℝ≥0∞`, and the degree-`2` mass -/

theorem one_div_three_add_one_div_two : (1 : ℝ≥0∞) / 3 + 1 / 2 = 5 / 6 := by
  have h3 : (1 : ℝ≥0∞) / 3 = 2 / 6 := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h2 : (1 : ℝ≥0∞) / 2 = 3 / 6 := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [h3, h2, ENNReal.div_add_div_same]
  norm_num

theorem one_div_six_add_one_div_six_add_one_div_two :
    (1 : ℝ≥0∞) / 6 + 1 / 6 + 1 / 2 = 5 / 6 := by
  have h2 : (1 : ℝ≥0∞) / 2 = 3 / 6 := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [h2, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
  norm_num

/-- The degree-`2` mass of the general formula over `ℚ₃`: `∑_{f ∣ 2} 1 / (f 3^{2 − f}) = 5 / 6`. -/
theorem sum_divisors_two :
    ∑ f ∈ Nat.divisors 2, 1 / ((f : ℝ≥0∞) * 3 ^ (2 - f)) = 5 / 6 := by
  rw [Nat.prime_two.divisors, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, Nat.cast_ofNat,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  exact one_div_three_add_one_div_two

/-! ### The sum of the three certified weights -/

open scoped Classical in
/-- The certified weights sum to `1 / 6 + 1 / 6 + 1 / 2 = 5 / 6`. -/
theorem sum_discWeight :
    ∑ E ∈ ({K', L', U'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) = 5 / 6 := by
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Certificate.K'_ne_L', Unramified.K'_ne_U'⟩),
    Finset.sum_pair Unramified.L'_ne_U', discWeight_K', discWeight_L', discWeight_U', ← add_assoc]
  exact one_div_six_add_one_div_six_add_one_div_two

open scoped Classical in
theorem coe_finset_eq :
    ((({K', L', U'} : Finset _) : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])))) =
      {K', L', U'} := by
  simp only [Finset.coe_insert, Finset.coe_singleton]

open scoped Classical in
theorem coe_finset_eq_ramified :
    ((({K', L'} : Finset _) : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])))) =
      {K', L'} := by
  simp only [Finset.coe_insert, Finset.coe_singleton]

end Q3Deg2.Weights

end
