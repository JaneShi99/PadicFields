import Cases.Q3Deg2.Weights
import GeneralMassFormula.Completeness

/-!
# The classification of the quadratic extensions of `ℚ₃`, from the mass `5/6`

The final classification of the case. `K'`, `L'`, `U'` are quadratic (`finrank_eq_two`), pairwise
non-isomorphic (`eq_of_nonempty_algEquiv`: Part 1's Panayi certificate for `K'`, `L'` and the
ramification index for `U'`), and their certified weights `1/6 + 1/6 + 1/2` equal the degree-`2`
mass `1/3 + 1/2` of the general theorem (`sum_discWeight_eq_sum_divisors`, both `5/6`). The
general criterion `GeneralMassFormula.existsUnique_of_sum_eq_degree` then gives
**`existsUnique_algEquiv_of_mass`**: every quadratic subextension of the separable closure of
`ℚ₃` is isomorphic to exactly one of them. The partition versions
`existsUnique_algEquiv_of_mass_ramified` (`{K', L'}` from `1/3`) and
`existsUnique_algEquiv_of_mass_unramified` (`{U'}` from `1/2`) use
`existsUnique_of_sum_eq_partition`.

This file imports only `Weights` (and through it `Fields`, `Ramified`, `Unramified`,
`Certificate`) and the general criterion. It does not use the earlier classification
(`Classification.existsUnique_algEquiv`, `UnramifiedUniqueness.nonempty_algEquiv_U'`,
`RamifiedClassification.sigma_eq`) nor the G6 wrappers of `MassTest`; `scripts/DependencyAudit.lean`
checks this at the level of proof terms.
-/

noncomputable section

open ValuativeRel MassFormula GeneralMassFormula Module
open scoped ENNReal

namespace Q3Deg2.Completeness

open scoped Classical in
/-- The three candidates are pairwise non-isomorphic: Part 1 (`Certificate`, Panayi's algorithm)
for `K'` and `L'`, and the ramification index (`Unramified`) for `U'`. -/
theorem eq_of_nonempty_algEquiv :
    ∀ E ∈ ({K', L', U'} : Finset _), ∀ E' ∈ ({K', L', U'} : Finset _),
      Nonempty (E ≃ₐ[ℚ_[3]] E') → E = E' := by
  intro E hE E' hE' h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE hE'
  rcases hE with rfl | rfl | rfl <;> rcases hE' with rfl | rfl | rfl
  · rfl
  · exact (Certificate.isEmpty_algEquiv_K'_L'.false (Classical.choice h)).elim
  · exact (Unramified.isEmpty_algEquiv_K'_U'.false (Classical.choice h)).elim
  · exact (Certificate.isEmpty_algEquiv_L'_K'.false (Classical.choice h)).elim
  · rfl
  · exact (Unramified.isEmpty_algEquiv_L'_U'.false (Classical.choice h)).elim
  · exact (Unramified.isEmpty_algEquiv_U'_K'.false (Classical.choice h)).elim
  · exact (Unramified.isEmpty_algEquiv_U'_L'.false (Classical.choice h)).elim
  · rfl

open scoped Classical in
/-- The three candidates are quadratic. -/
theorem finrank_eq_two : ∀ E ∈ ({K', L', U'} : Finset _), finrank ℚ_[3] E = 2 := by
  intro E hE
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl
  · exact finrank_K'
  · exact finrank_L'
  · exact finrank_U'

open scoped Classical in
/-- The certified weights `1/6 + 1/6 + 1/2` are the degree-`2` mass `1/3 + 1/2` of the general
theorem (both are `5/6`). -/
theorem sum_discWeight_eq_sum_divisors :
    ∑ E ∈ ({K', L', U'} : Finset _), 1 / ((w E : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d E) =
      ∑ f ∈ Nat.divisors 2, 1 / ((f : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ (2 - f)) := by
  rw [Weights.q_eq, Nat.cast_ofNat, Weights.sum_discWeight, Weights.sum_divisors_two]

/-- **The classification of the quadratic extensions of `ℚ₃`, from the mass.** Every quadratic
subextension of the separable closure of `ℚ₃` is `ℚ₃`-isomorphic to exactly one of
`K' = ℚ₃(√−3)`, `L' = ℚ₃(√−6)`, `U' = ℚ₃(√−1)`: the three are pairwise non-isomorphic and their
certified weights sum to the degree-`2` mass `5/6`. -/
theorem existsUnique_algEquiv_of_mass (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))
    (hE : finrank ℚ_[3] E = 2) :
    ∃! F, F ∈ ({K', L', U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧
      Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  classical
  have h := existsUnique_of_sum_eq_degree 2 two_pos _ finrank_eq_two eq_of_nonempty_algEquiv
    sum_discWeight_eq_sum_divisors E hE
  simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using h

open scoped Classical in
/-- The `(2, 1)` partition from the mass `1/3`: every totally ramified quadratic subextension is
isomorphic to exactly one of `K'`, `L'`. -/
theorem existsUnique_algEquiv_of_mass_ramified
    (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])) (hE : E ∈ partition ℚ_[3] 2 1) :
    ∃! F, F ∈ ({K', L'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧
      Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  have hmem : ∀ F ∈ ({K', L'} : Finset _), F ∈ partition ℚ_[3] 2 1 := by
    intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact Weights.K'_mem_partition
    · exact Weights.L'_mem_partition
  have hpair : ∀ F ∈ ({K', L'} : Finset _), ∀ F' ∈ ({K', L'} : Finset _),
      Nonempty (F ≃ₐ[ℚ_[3]] F') → F = F' := by
    intro F hF F' hF' h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF hF'
    rcases hF with rfl | rfl <;> rcases hF' with rfl | rfl
    · rfl
    · exact (Certificate.isEmpty_algEquiv_K'_L'.false (Classical.choice h)).elim
    · exact (Certificate.isEmpty_algEquiv_L'_K'.false (Classical.choice h)).elim
    · rfl
  have hsum : ∑ F ∈ ({K', L'} : Finset _), 1 / ((w F : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d F) =
      1 / (((1 : ℕ) : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ (1 * (2 - 1))) := by
    rw [Weights.q_eq, Nat.cast_ofNat, Weights.sum_discWeight_ramified]
    norm_num
  have h := existsUnique_of_sum_eq_partition 2 1 two_pos _ hmem hpair hsum E hE
  simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using h

open scoped Classical in
/-- The `(1, 2)` partition from the mass `1/2`: every unramified quadratic subextension is
isomorphic to `U'`. -/
theorem existsUnique_algEquiv_of_mass_unramified
    (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])) (hE : E ∈ partition ℚ_[3] 1 2) :
    ∃! F, F ∈ ({U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧
      Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  have hmem : ∀ F ∈ ({U'} : Finset _), F ∈ partition ℚ_[3] 1 2 := by
    intro F hF
    rw [Finset.mem_singleton] at hF
    rw [hF]
    exact Weights.U'_mem_partition
  have hpair : ∀ F ∈ ({U'} : Finset _), ∀ F' ∈ ({U'} : Finset _),
      Nonempty (F ≃ₐ[ℚ_[3]] F') → F = F' := by
    intro F hF F' hF' _
    rw [Finset.mem_singleton] at hF hF'
    rw [hF, hF']
  have hsum : ∑ F ∈ ({U'} : Finset _), 1 / ((w F : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d F) =
      1 / (((2 : ℕ) : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ (2 * (1 - 1))) := by
    rw [Weights.q_eq, Nat.cast_ofNat, Finset.sum_singleton, Weights.discWeight_U']
    norm_num
  have h := existsUnique_of_sum_eq_partition 1 2 one_pos _ hmem hpair hsum E hE
  simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using h

end Q3Deg2.Completeness

end
