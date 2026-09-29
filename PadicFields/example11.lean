import PadicFields.example10

/-!
# Completeness of the totally ramified quadratic partition

Part 2, step 4. MassFormula's first mass formula, `tsum_one_div_q_pow_c`, sums `1 / q ^ c E` over
the members `E` of `sigma ℚ_[3] 2` themselves — no representative set is involved. Since `c E = 0`
throughout the class (`Example8.c_eq_zero`), every term is `1` and the total is `2`
(`tsum_one`), so the class has extended cardinality `2` (`encard_sigma`). It contains the two
distinct fields `K'`, `L'`, hence consists of them exactly:
`sigma ℚ_[3] 2 = {K', L'}` (`sigma_eq`).

Consequently `{K', L'}` is a complete set of representatives of the `ℚ₃`-isomorphism classes of
the totally ramified quadratic extensions of `ℚ₃` (`isRepresentativeSet`): every member of the class
is one of them, and it is isomorphic to exactly one of them because `K'` and `L'` are not isomorphic
(`Example7`). This joins Part 1's distinctness with the mass calculation of steps 1–3 and completes
the totally ramified quadratic partition; the unramified quadratic extension is later work.
-/

open ValuativeRel MassFormula
open scoped ENNReal

namespace PadicFields.Example11

/-- The first mass formula for `ℚ₃` in degree `2`: with `c = 0` throughout, it is a sum of ones
equal to `2`. -/
theorem tsum_one : ∑' _ : sigma ℚ_[3] 2, (1 : ℝ≥0∞) = 2 := by
  have h := tsum_one_div_q_pow_c ℚ_[3] 2 two_pos
  rw [Example8.q_eq, Nat.cast_ofNat, Nat.cast_ofNat] at h
  refine (tsum_congr fun E => ?_).symm.trans h
  rw [Example8.c_eq_zero E.2, pow_zero, one_div, inv_one]

/-- The totally ramified quadratic class of `ℚ₃` has exactly two members. -/
theorem encard_sigma : (sigma ℚ_[3] 2).encard = 2 := by
  have h := tsum_one
  rw [ENNReal.tsum_set_one] at h
  exact_mod_cast h

/-- **Classification.** The totally ramified quadratic extensions of `ℚ₃` inside the separable
closure are exactly `K' = ℚ₃(√−3)` and `L' = ℚ₃(√−6)`. -/
theorem sigma_eq : sigma ℚ_[3] 2 = {Example2.K', Example2.L'} :=
  (Set.Finite.eq_of_subset_of_encard_le (Set.toFinite {Example2.K', Example2.L'})
    (Set.insert_subset Example2.K'_mem_sigma (Set.singleton_subset_iff.2 Example2.L'_mem_sigma))
    (by rw [encard_sigma, Set.encard_pair Example10.K'_ne_L'])).symm

/-- **Completeness.** `{K', L'}` is a complete set of representatives of the `ℚ₃`-isomorphism
classes of totally ramified quadratic extensions of `ℚ₃`. -/
theorem isRepresentativeSet : IsRepresentativeSet 2 ({Example2.K', Example2.L'} : Set _) := by
  refine ⟨sigma_eq.ge, fun E hE => ?_⟩
  rw [sigma_eq] at hE
  refine ⟨E, ⟨hE, ⟨AlgEquiv.refl⟩⟩, fun M ⟨hM, ⟨φ⟩⟩ => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE hM
  rcases hE with rfl | rfl <;> rcases hM with rfl | rfl
  · rfl
  · exact (Example7.isEmpty_algEquiv_K'_L'.false φ).elim
  · exact (Example7.isEmpty_algEquiv_L'_K'.false φ).elim
  · rfl

end PadicFields.Example11
