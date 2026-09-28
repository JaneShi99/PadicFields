import PadicFields.example9

/-!
# The candidate weights and their sum

Part 2, step 3. For the two candidates `K' = ℚ₃(√−3)` and `L' = ℚ₃(√−6)` we evaluate the two
mass-formula weights of `example8.lean` from the invariants already certified — `c = 0`, `d = 1`
(`Example8`), `w = 2` (`Example9`):

* the normalized weight `1 / (w E * 3 ^ c E)` is `1 / 2` for each (`weight_K'`, `weight_L'`);
* the discriminant weight `1 / (w E * 3 ^ d E)` is `1 / 6` for each (`discWeight_K'`,
  `discWeight_L'`).

The candidates are distinct as intermediate fields (`K'_ne_L'`, from the non-isomorphism theorem of
`example7.lean`), so over the finite collection `C = {K', L'}` the weights sum to `1` and `1 / 3`
(`sum_weight`, `sum_discWeight`). These are exactly the totals that `Example8` proves for any
complete set `R` of representatives of the totally ramified quadratic class
(`sum_weight_eq_tsum`, `sum_discWeight_eq_tsum`). `R` stays abstract here: that `C` itself is a
complete set of representatives is the next step.
-/

open ValuativeRel MassFormula
open scoped ENNReal

namespace PadicFields.Example10

/-- The two candidates are distinct intermediate fields: equality would give a `ℚ₃`-isomorphism. -/
theorem K'_ne_L' : Example2.K' ≠ Example2.L' :=
  fun h => Example7.isEmpty_algEquiv_K'_L'.false (IntermediateField.equivOfEq h)

/-! ### Individual weights -/

theorem weight_K' : 1 / ((w Example2.K' : ℝ≥0∞) * 3 ^ c Example2.K') = 1 / 2 := by
  rw [Example9.w_K', Example8.c_eq_zero Example2.K'_mem_sigma, pow_zero, mul_one, Nat.cast_ofNat]

theorem weight_L' : 1 / ((w Example2.L' : ℝ≥0∞) * 3 ^ c Example2.L') = 1 / 2 := by
  rw [Example9.w_L', Example8.c_eq_zero Example2.L'_mem_sigma, pow_zero, mul_one, Nat.cast_ofNat]

theorem discWeight_K' : 1 / ((w Example2.K' : ℝ≥0∞) * 3 ^ d Example2.K') = 1 / 6 := by
  rw [Example9.w_K', Example8.d_eq_one Example2.K'_mem_sigma, pow_one, Nat.cast_ofNat]
  norm_num

theorem discWeight_L' : 1 / ((w Example2.L' : ℝ≥0∞) * 3 ^ d Example2.L') = 1 / 6 := by
  rw [Example9.w_L', Example8.d_eq_one Example2.L'_mem_sigma, pow_one, Nat.cast_ofNat]
  norm_num

/-! ### The candidate sums -/

variable [DecidableEq (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))]

/-- The normalized weights of the two candidates sum to `1`. -/
theorem sum_weight :
    ∑ E ∈ ({Example2.K', Example2.L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ c E) = 1 := by
  rw [Finset.sum_pair K'_ne_L', weight_K', weight_L', one_div, ENNReal.inv_two_add_inv_two]

/-- The discriminant weights of the two candidates sum to `1 / 3`. -/
theorem sum_discWeight :
    ∑ E ∈ ({Example2.K', Example2.L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) = 1 / 3 := by
  rw [Finset.sum_pair K'_ne_L', discWeight_K', discWeight_L', ENNReal.div_add_div_same,
    ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-! ### Comparison with the expected mass -/

variable (R : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])))
  (hR : IsRepresentativeSet 2 R)
include hR

/-- The candidates' normalized mass equals the expected mass over any complete representative
set. -/
theorem sum_weight_eq_tsum :
    ∑ E ∈ ({Example2.K', Example2.L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ c E) =
      ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ c M.1) := by
  rw [sum_weight, Example8.tsum_one_div_w_mul_three_pow_c R hR]

/-- The candidates' discriminant mass equals the expected discriminant mass over any complete
representative set. -/
theorem sum_discWeight_eq_tsum :
    ∑ E ∈ ({Example2.K', Example2.L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) =
      ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ d M.1) := by
  rw [sum_discWeight, Example8.tsum_one_div_w_mul_three_pow_d R hR]

end PadicFields.Example10
