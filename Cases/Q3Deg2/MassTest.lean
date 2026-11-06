import Cases.Q3Deg2.Classification
import Cases.Q3Deg2.Weights

/-!
# The test of the general mass formula on the quadratic extensions of `ℚ₃` (G6)

The three quadratic extensions `K' = ℚ₃(√−3)`, `L' = ℚ₃(√−6)`, `U' = ℚ₃(√−1)` are a set of
representatives of the `ℚ₃`-isomorphism classes of quadratic extensions
(`Classification.existsUnique_algEquiv`), with certified invariants `e = 2, f = 1, w = 2, d = 1`
for `K'`, `L'` and `e = 1, f = 2, w = 2, d = 0` for `U'` (`Ramified`, `Unramified`, `Weights`).

* **Partition totals.** `{K', L'}` represents the `(2, 1)` partition and `{U'}` the `(1, 2)`
  partition (`isPartitionRepresentativeSet_ramified`, `isPartitionRepresentativeSet_unramified`);
  the general theorem (G5) gives the totals `1/3` and `1/2` (`tsum_ramified`,
  `tsum_unramified`), which are the sums of the certified weights
  (`sum_discWeight_ramified_eq_tsum`).
* **The degree-`2` mass.** `{K', L', U'}` represents the classes of degree `2`
  (`isDegreeRepresentativeSet`); the general theorem gives `∑_{f ∣ 2} 1 / (f 3^{2 − f}) = 5/6`
  (`tsum_degree_two`), and the certified weights sum to `1/6 + 1/6 + 1/2 = 5/6`
  (`Weights.sum_discWeight`); the two sums are the same sum (`sum_discWeight_eq_tsum`).

These wrappers use the earlier classification; the classification from the mass
(`Completeness.lean`) does not use them.
-/

noncomputable section

open ValuativeRel MassFormula GeneralMassFormula PadicFields Module
open scoped ENNReal

namespace Q3Deg2.MassTest

/-! ### Representative sets -/

/-- `{K', L', U'}` is a set of representatives of the `ℚ₃`-isomorphism classes of the quadratic
extensions: the classification `Classification.existsUnique_algEquiv`. -/
theorem isDegreeRepresentativeSet :
    IsDegreeRepresentativeSet ℚ_[3] 2
      ({K', L', U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) :=
  ⟨fun M hM => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl | rfl
      · exact finrank_K'
      · exact finrank_L'
      · exact finrank_U',
    fun E hE => Classification.existsUnique_algEquiv E hE⟩

/-- `{K', L'}` is a set of representatives of the `(2, 1)` partition: a quadratic extension of
residue degree `1` is isomorphic to exactly one of `K', L', U'`, and not to `U'`. -/
theorem isPartitionRepresentativeSet_ramified :
    IsPartitionRepresentativeSet ℚ_[3] 2 1
      ({K', L'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) := by
  refine ⟨fun M hM => ?_, fun E hE => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact Weights.K'_mem_partition
    · exact Weights.L'_mem_partition
  · obtain ⟨F, ⟨hF, ⟨ψ⟩⟩, huniq⟩ :=
      Classification.existsUnique_algEquiv E (by rw [hE.1, mul_one])
    have hf : (maximalIdealAbove F).inertiaDeg 𝒪[ℚ_[3]] = 1 :=
      (Invariants.inertiaDeg_eq ψ).symm.trans hE.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    have hF' : F = K' ∨ F = L' := by
      rcases hF with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [Unramified.inertiaDeg_U'] at hf
        omega
    refine ⟨F, ⟨?_, ⟨ψ⟩⟩, fun M ⟨hM, hiso⟩ => huniq M ⟨?_, hiso⟩⟩
    · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hF'
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM ⊢
      exact hM.imp_right Or.inl

/-- `{U'}` is a set of representatives of the `(1, 2)` partition: a quadratic extension of
residue degree `2` is isomorphic to exactly one of `K', L', U'`, and not to `K'` or `L'`. -/
theorem isPartitionRepresentativeSet_unramified :
    IsPartitionRepresentativeSet ℚ_[3] 1 2
      ({U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) := by
  refine ⟨fun M hM => ?_, fun E hE => ?_⟩
  · rw [Set.mem_singleton_iff] at hM
    rw [hM]
    exact Weights.U'_mem_partition
  · obtain ⟨F, ⟨hF, ⟨ψ⟩⟩, -⟩ :=
      Classification.existsUnique_algEquiv E (by rw [hE.1, one_mul])
    have hf : (maximalIdealAbove F).inertiaDeg 𝒪[ℚ_[3]] = 2 :=
      (Invariants.inertiaDeg_eq ψ).symm.trans hE.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    have hFU : F = U' := by
      rcases hF with rfl | rfl | rfl
      · rw [Ramified.inertiaDeg_K'] at hf
        omega
      · rw [Ramified.inertiaDeg_L'] at hf
        omega
      · rfl
    subst hFU
    exact ⟨U', ⟨rfl, ⟨ψ⟩⟩, fun M ⟨hM, _⟩ => Set.mem_singleton_iff.1 hM⟩

/-! ### The general theorem on the three fields -/

/-- **The `(2, 1)` partition total**, from the general theorem: `1 / 3`. -/
theorem tsum_ramified :
    ∑' M : ({K', L'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) = 1 / 3 := by
  rw [tsum_one_div_w_mul_q_pow_d 2 1 two_pos _ isPartitionRepresentativeSet_ramified,
    Weights.q_eq]
  norm_num

/-- **The `(1, 2)` partition total**, from the general theorem: `1 / 2`. -/
theorem tsum_unramified :
    ∑' M : ({U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) = 1 / 2 := by
  rw [tsum_one_div_w_mul_q_pow_d 1 2 one_pos _ isPartitionRepresentativeSet_unramified,
    Weights.q_eq]
  norm_num

/-- **The degree-`2` total**, from the general theorem: `5 / 6`. -/
theorem tsum_degree_two :
    ∑' M : ({K', L', U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) = 5 / 6 := by
  rw [tsum_one_div_w_mul_q_pow_d_degree 2 two_pos _ isDegreeRepresentativeSet, Weights.q_eq,
    Nat.cast_ofNat]
  exact Weights.sum_divisors_two

/-! ### The certified weights are the general totals -/

open scoped Classical in
/-- **The test.** The sum of the certified weights is the degree-`2` mass of the general
theorem: both are `5 / 6`. -/
theorem sum_discWeight_eq_tsum :
    ∑ E ∈ ({K', L', U'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) =
    ∑' M : ({K', L', U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) := by
  rw [Weights.q_eq, Nat.cast_ofNat,
    ← Finset.tsum_subtype' _ fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) =>
      1 / ((w E : ℝ≥0∞) * 3 ^ d E)]
  exact tsum_congr_set_coe
    (fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) => 1 / ((w E : ℝ≥0∞) * 3 ^ d E))
    Weights.coe_finset_eq

open scoped Classical in
/-- The same for the `(2, 1)` partition: the certified weights `1 / 6 + 1 / 6` are the general
total `1 / 3`. -/
theorem sum_discWeight_ramified_eq_tsum :
    ∑ E ∈ ({K', L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) =
    ∑' M : ({K', L'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) := by
  rw [Weights.q_eq, Nat.cast_ofNat,
    ← Finset.tsum_subtype' _ fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) =>
      1 / ((w E : ℝ≥0∞) * 3 ^ d E)]
  exact tsum_congr_set_coe
    (fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) => 1 / ((w E : ℝ≥0∞) * 3 ^ d E))
    Weights.coe_finset_eq_ramified

end Q3Deg2.MassTest

end
