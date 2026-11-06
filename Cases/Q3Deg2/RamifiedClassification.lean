import Cases.Q3Deg2.Weights

/-!
# The totally ramified quadratic partition from MassFormula's own formulas

The earlier route (Part 2, steps 1–4) for the `(2, 1)` partition, using the two mass formulas
imported from `MassFormula` directly rather than the general `(e, f)` formula.

* **The expected mass** (`tsum_one_div_w_mul_three_pow_c`, `tsum_one_div_w`,
  `tsum_one_div_w_mul_three_pow_d`): for any complete set `R` of representatives of the
  `ℚ₃`-isomorphism classes in `sigma ℚ_[3] 2`, MassFormula's second formula gives
  `∑ 1 / (w E 3^{c E}) = 1`, and with `c = 0`, `d = 1` on the class (`Weights`),
  `∑ 1 / w E = 1` and `∑ 1 / (w E 3^{d E}) = 1 / 3`.
* **Comparison with the candidates** (`sum_weight_eq_tsum`, `sum_discWeight_eq_tsum`): the sums
  of the certified weights of `K'`, `L'` equal these totals.
* **Classification** (`sigma_eq`): MassFormula's first formula sums `1 / q^{c E}` over the members
  of `sigma ℚ_[3] 2` themselves; with `c = 0` the total `2` is the number of members
  (`tsum_one`, `encard_sigma`), and the class contains the two distinct fields `K'`, `L'`, so
  `sigma ℚ_[3] 2 = {K', L'}`. Hence `{K', L'}` is a complete set of representatives
  (`isRepresentativeSet`), `K'` and `L'` being non-isomorphic (`Certificate`).

These results are preserved from the earlier development; the classification from the general
mass `5/6` (`Completeness.lean`) does not use them.
-/

noncomputable section

open ValuativeRel MassFormula
open scoped ENNReal

namespace Q3Deg2.RamifiedClassification

/-! ### The expected mass over any complete set of representatives -/

section Representatives

variable (R : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])))
  (hR : IsRepresentativeSet 2 R)
include hR

/-- The mass formula for `ℚ₃` with the residue cardinality written out. -/
theorem tsum_one_div_w_mul_three_pow_c : ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ c M.1) = 1 := by
  have h := tsum_one_div_w_mul_q_pow_c ℚ_[3] 2 two_pos R hR
  rwa [Weights.q_eq, Nat.cast_ofNat] at h

/-- **The expected mass.** Over a complete set of representatives of the totally ramified
quadratic extensions of `ℚ₃`, `∑ 1 / w E = 1`. -/
theorem tsum_one_div_w : ∑' M : R, 1 / (w M.1 : ℝ≥0∞) = 1 :=
  (tsum_congr fun M => by rw [Weights.c_eq_zero (hR.1 M.2), pow_zero, mul_one]).trans
    (tsum_one_div_w_mul_three_pow_c R hR)

/-- The discriminant-weighted mass `∑ 1 / (w E * 3 ^ d E)` of the same class is `1 / 3`. -/
theorem tsum_one_div_w_mul_three_pow_d :
    ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ d M.1) = 1 / 3 := by
  calc ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ d M.1)
      = ∑' M : R, 1 / (w M.1 : ℝ≥0∞) * (1 / 3) := by
        refine tsum_congr fun M => ?_
        rw [Weights.d_eq_one (hR.1 M.2), pow_one, one_div, one_div, one_div,
          ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
    _ = 1 / 3 := by rw [ENNReal.tsum_mul_right, tsum_one_div_w R hR, one_mul]

variable [DecidableEq (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))]

/-- The candidates' normalized mass equals the expected mass over any complete representative
set. -/
theorem sum_weight_eq_tsum :
    ∑ E ∈ ({K', L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ c E) =
      ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ c M.1) := by
  rw [Weights.sum_weight_ramified, tsum_one_div_w_mul_three_pow_c R hR]

/-- The candidates' discriminant mass equals the expected discriminant mass over any complete
representative set. -/
theorem sum_discWeight_eq_tsum :
    ∑ E ∈ ({K', L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) =
      ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * 3 ^ d M.1) := by
  rw [Weights.sum_discWeight_ramified, tsum_one_div_w_mul_three_pow_d R hR]

end Representatives

/-! ### The classification of the partition, from the first mass formula -/

/-- The first mass formula for `ℚ₃` in degree `2`: with `c = 0` throughout, it is a sum of ones
equal to `2`. -/
theorem tsum_one : ∑' _ : sigma ℚ_[3] 2, (1 : ℝ≥0∞) = 2 := by
  have h := tsum_one_div_q_pow_c ℚ_[3] 2 two_pos
  rw [Weights.q_eq, Nat.cast_ofNat, Nat.cast_ofNat] at h
  refine (tsum_congr fun E => ?_).symm.trans h
  rw [Weights.c_eq_zero E.2, pow_zero, one_div, inv_one]

/-- The totally ramified quadratic class of `ℚ₃` has exactly two members. -/
theorem encard_sigma : (sigma ℚ_[3] 2).encard = 2 := by
  have h := tsum_one
  rw [ENNReal.tsum_set_one] at h
  exact_mod_cast h

/-- **Classification.** The totally ramified quadratic extensions of `ℚ₃` inside the separable
closure are exactly `K' = ℚ₃(√−3)` and `L' = ℚ₃(√−6)`. -/
theorem sigma_eq : sigma ℚ_[3] 2 = {K', L'} :=
  (Set.Finite.eq_of_subset_of_encard_le (Set.toFinite {K', L'})
    (Set.insert_subset Ramified.K'_mem_sigma (Set.singleton_subset_iff.2 Ramified.L'_mem_sigma))
    (by rw [encard_sigma, Set.encard_pair Certificate.K'_ne_L'])).symm

/-- **Completeness.** `{K', L'}` is a complete set of representatives of the `ℚ₃`-isomorphism
classes of totally ramified quadratic extensions of `ℚ₃`. -/
theorem isRepresentativeSet : IsRepresentativeSet 2 ({K', L'} : Set _) := by
  refine ⟨sigma_eq.ge, fun E hE => ?_⟩
  rw [sigma_eq] at hE
  refine ⟨E, ⟨hE, ⟨AlgEquiv.refl⟩⟩, fun M ⟨hM, ⟨φ⟩⟩ => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE hM
  rcases hE with rfl | rfl <;> rcases hM with rfl | rfl
  · rfl
  · exact (Certificate.isEmpty_algEquiv_K'_L'.false φ).elim
  · exact (Certificate.isEmpty_algEquiv_L'_K'.false φ).elim
  · rfl

end Q3Deg2.RamifiedClassification

end
