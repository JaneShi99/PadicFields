import PadicFields.example15
import GeneralMassFormula.Partition

/-!
# The test: the quadratic extensions of `ℚ₃`

Step G6 of the general mass formula. The three quadratic extensions `K' = ℚ₃(√−3)`,
`L' = ℚ₃(√−6)`, `U' = ℚ₃(√−1)` of `ℚ₃` (`PadicFields`, Examples 2 and 12) are a set of
representatives of the `ℚ₃`-isomorphism classes of quadratic extensions
(`Example15.existsUnique_algEquiv`). Their invariants are certified: `e = 2, f = 1, w = 2, d = 1`
for `K'` and `L'` (Examples 2, 8, 9), and `e = 1, f = 2` for `U'` (Example 13), with `w U' = 2`
(`w_U'`, a separable quadratic extension is Galois) and `d U' = 0` (`d_U'`: the discriminant of
an integral basis of an unramified extension is a unit, G3b's `isUnit_discr_of_isMaximal_map`,
so the discriminant ideal is the unit ideal).

* **Weights.** `1 / (w q^d)` is `1/6` for `K'` and `L'` (`Example10.discWeight_K'`,
  `discWeight_L'`) and `1/2` for `U'` (`discWeight_U'`).
* **Partition totals.** `{K', L'}` represents the `(2, 1)` partition and `{U'}` the `(1, 2)`
  partition (`isPartitionRepresentativeSet_ramified`, `isPartitionRepresentativeSet_unramified`);
  the general theorem (G5) gives the totals `1/3` and `1/2` (`tsum_ramified`,
  `tsum_unramified`), which are the sums of the certified weights (`Example10.sum_discWeight`,
  `discWeight_U'`).
* **The degree-`2` mass.** `{K', L', U'}` represents the classes of degree `2`
  (`isDegreeRepresentativeSet`); the general theorem gives `∑_{f ∣ 2} 1 / (f 3^{2 − f}) = 5/6`
  (`tsum_degree_two`), and the certified weights sum to `1/6 + 1/6 + 1/2 = 5/6`
  (`sum_discWeight`); the two sums are the same sum (`sum_discWeight_eq_tsum`).
-/

noncomputable section

open ValuativeRel MassFormula Module PadicFields
open scoped ENNReal

namespace GeneralMassFormula.QuadraticTest

/-! ### The invariants of `U' = ℚ₃(√−1)`: `w = 2`, `d = 0` -/

/-- `ℚ₃(√−1)` has exactly two `ℚ₃`-automorphisms. -/
theorem w_U' : w Example12.U' = 2 :=
  Example9.natCard_algEquiv_eq_two ℚ_[3] Example12.U' Example12.finrank_U'

/-- The discriminant ideal of the unramified quadratic extension is the unit ideal: the
discriminant of an integral basis is a unit, because `𝓂 B` is maximal (`Example13.isMaximal_I`,
G3b's `isUnit_discr_of_isMaximal_map`). -/
theorem discIdeal_U' : discIdeal Example12.U' = ⊤ := by
  rw [discIdeal_eq_span_discr Example12.U' (finBasis 𝒪[ℚ_[3]] (B Example12.U')),
    Ideal.span_singleton_eq_top]
  have := Example13.isMaximal_I
  exact isUnit_discr_of_isMaximal_map _

/-- `d(U') = 0`. -/
theorem d_U' : d Example12.U' = 0 := by
  rw [MassFormula.d, discIdeal_U']
  exact multiplicity_of_isUnit_right (Ideal.isUnit_iff.2 rfl)

/-- The discriminant weight of `U'` is `1 / 2`. -/
theorem discWeight_U' : 1 / ((w Example12.U' : ℝ≥0∞) * 3 ^ d Example12.U') = 1 / 2 := by
  rw [w_U', d_U', pow_zero, mul_one, Nat.cast_ofNat]

/-! ### The three fields in the partitions -/

theorem K'_mem_partition : Example2.K' ∈ partition ℚ_[3] 2 1 :=
  ⟨by rw [mul_one]; exact (mem_sigma.1 Example2.K'_mem_sigma).1, Example2.inertiaDeg_K'⟩

theorem L'_mem_partition : Example2.L' ∈ partition ℚ_[3] 2 1 :=
  ⟨by rw [mul_one]; exact (mem_sigma.1 Example2.L'_mem_sigma).1, Example2.inertiaDeg_L'⟩

theorem U'_mem_partition : Example12.U' ∈ partition ℚ_[3] 1 2 :=
  ⟨by rw [one_mul]; exact Example12.finrank_U', Example13.inertiaDeg_U'⟩

theorem K'_ne_U' : Example2.K' ≠ Example12.U' :=
  fun h => Example13.isEmpty_algEquiv_K'_U'.false (IntermediateField.equivOfEq h)

theorem L'_ne_U' : Example2.L' ≠ Example12.U' :=
  fun h => Example13.isEmpty_algEquiv_L'_U'.false (IntermediateField.equivOfEq h)

/-- `{K', L', U'}` is a set of representatives of the `ℚ₃`-isomorphism classes of the quadratic
extensions: the classification `Example15.existsUnique_algEquiv`. -/
theorem isDegreeRepresentativeSet :
    IsDegreeRepresentativeSet ℚ_[3] 2
      ({Example2.K', Example2.L', Example12.U'} :
        Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) :=
  ⟨fun M hM => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
      rcases hM with rfl | rfl | rfl
      · exact (mem_sigma.1 Example2.K'_mem_sigma).1
      · exact (mem_sigma.1 Example2.L'_mem_sigma).1
      · exact Example12.finrank_U',
    fun E hE => Example15.existsUnique_algEquiv (E := E) hE⟩

/-- `{K', L'}` is a set of representatives of the `(2, 1)` partition: a quadratic extension of
residue degree `1` is isomorphic to exactly one of `K', L', U'`, and not to `U'`. -/
theorem isPartitionRepresentativeSet_ramified :
    IsPartitionRepresentativeSet ℚ_[3] 2 1
      ({Example2.K', Example2.L'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) := by
  refine ⟨fun M hM => ?_, fun E hE => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
    rcases hM with rfl | rfl
    · exact K'_mem_partition
    · exact L'_mem_partition
  · obtain ⟨F, ⟨hF, ⟨ψ⟩⟩, huniq⟩ :=
      Example15.existsUnique_algEquiv (E := E) (by rw [hE.1, mul_one])
    have hf : (maximalIdealAbove F).inertiaDeg 𝒪[ℚ_[3]] = 1 :=
      (Example3.inertiaDeg_eq ψ).symm.trans hE.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    have hF' : F = Example2.K' ∨ F = Example2.L' := by
      rcases hF with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [Example13.inertiaDeg_U'] at hf
        omega
    refine ⟨F, ⟨?_, ⟨ψ⟩⟩, fun M ⟨hM, hiso⟩ => huniq M ⟨?_, hiso⟩⟩
    · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hF'
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM ⊢
      exact hM.imp_right Or.inl

/-- `{U'}` is a set of representatives of the `(1, 2)` partition: a quadratic extension of
residue degree `2` is isomorphic to exactly one of `K', L', U'`, and not to `K'` or `L'`. -/
theorem isPartitionRepresentativeSet_unramified :
    IsPartitionRepresentativeSet ℚ_[3] 1 2
      ({Example12.U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) := by
  refine ⟨fun M hM => ?_, fun E hE => ?_⟩
  · rw [Set.mem_singleton_iff] at hM
    rw [hM]
    exact U'_mem_partition
  · obtain ⟨F, ⟨hF, ⟨ψ⟩⟩, -⟩ :=
      Example15.existsUnique_algEquiv (E := E) (by rw [hE.1, one_mul])
    have hf : (maximalIdealAbove F).inertiaDeg 𝒪[ℚ_[3]] = 2 :=
      (Example3.inertiaDeg_eq ψ).symm.trans hE.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    have hFU : F = Example12.U' := by
      rcases hF with rfl | rfl | rfl
      · rw [Example2.inertiaDeg_K'] at hf
        omega
      · rw [Example2.inertiaDeg_L'] at hf
        omega
      · rfl
    subst hFU
    exact ⟨Example12.U', ⟨rfl, ⟨ψ⟩⟩, fun M ⟨hM, _⟩ => Set.mem_singleton_iff.1 hM⟩

/-! ### Arithmetic in `ℝ≥0∞` -/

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

/-! ### The general theorem on the three fields -/

/-- **The `(2, 1)` partition total**, from the general theorem: `1 / 3`. -/
theorem tsum_ramified :
    ∑' M : ({Example2.K', Example2.L'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) = 1 / 3 := by
  rw [tsum_one_div_w_mul_q_pow_d 2 1 two_pos _ isPartitionRepresentativeSet_ramified,
    Example8.q_eq]
  norm_num

/-- **The `(1, 2)` partition total**, from the general theorem: `1 / 2`. -/
theorem tsum_unramified :
    ∑' M : ({Example12.U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) = 1 / 2 := by
  rw [tsum_one_div_w_mul_q_pow_d 1 2 one_pos _ isPartitionRepresentativeSet_unramified,
    Example8.q_eq]
  norm_num

/-- **The degree-`2` total**, from the general theorem: `5 / 6`. -/
theorem tsum_degree_two :
    ∑' M : ({Example2.K', Example2.L', Example12.U'} :
        Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) = 5 / 6 := by
  rw [tsum_one_div_w_mul_q_pow_d_degree 2 two_pos _ isDegreeRepresentativeSet, Example8.q_eq,
    Nat.cast_ofNat]
  exact sum_divisors_two

/-! ### The certified weights -/

open scoped Classical in
/-- The certified weights sum to `1 / 6 + 1 / 6 + 1 / 2 = 5 / 6`. -/
theorem sum_discWeight :
    ∑ E ∈ ({Example2.K', Example2.L', Example12.U'} : Finset _),
      1 / ((w E : ℝ≥0∞) * 3 ^ d E) = 5 / 6 := by
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Example10.K'_ne_L', K'_ne_U'⟩),
    Finset.sum_pair L'_ne_U', Example10.discWeight_K', Example10.discWeight_L', discWeight_U',
    ← add_assoc]
  exact one_div_six_add_one_div_six_add_one_div_two

open scoped Classical in
theorem coe_finset_eq :
    ((({Example2.K', Example2.L', Example12.U'} : Finset _) :
      Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])))) =
      {Example2.K', Example2.L', Example12.U'} := by
  simp only [Finset.coe_insert, Finset.coe_singleton]

open scoped Classical in
/-- **The test.** The sum of the certified weights is the degree-`2` mass of the general
theorem: both are `5 / 6`. -/
theorem sum_discWeight_eq_tsum :
    ∑ E ∈ ({Example2.K', Example2.L', Example12.U'} : Finset _),
      1 / ((w E : ℝ≥0∞) * 3 ^ d E) =
    ∑' M : ({Example2.K', Example2.L', Example12.U'} :
        Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) := by
  rw [Example8.q_eq, Nat.cast_ofNat,
    ← Finset.tsum_subtype' _ fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) =>
      1 / ((w E : ℝ≥0∞) * 3 ^ d E)]
  exact tsum_congr_set_coe
    (fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) => 1 / ((w E : ℝ≥0∞) * 3 ^ d E))
    coe_finset_eq

open scoped Classical in
theorem coe_finset_eq_ramified :
    ((({Example2.K', Example2.L'} : Finset _) :
      Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])))) = {Example2.K', Example2.L'} := by
  simp only [Finset.coe_insert, Finset.coe_singleton]

open scoped Classical in
/-- The same for the `(2, 1)` partition: the certified weights `1 / 6 + 1 / 6` are the general
total `1 / 3`. -/
theorem sum_discWeight_ramified_eq_tsum :
    ∑ E ∈ ({Example2.K', Example2.L'} : Finset _), 1 / ((w E : ℝ≥0∞) * 3 ^ d E) =
    ∑' M : ({Example2.K', Example2.L'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))),
      1 / ((w M.1 : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d M.1) := by
  rw [Example8.q_eq, Nat.cast_ofNat,
    ← Finset.tsum_subtype' _ fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) =>
      1 / ((w E : ℝ≥0∞) * 3 ^ d E)]
  exact tsum_congr_set_coe
    (fun E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]) => 1 / ((w E : ℝ≥0∞) * 3 ^ d E))
    coe_finset_eq_ramified

end GeneralMassFormula.QuadraticTest

end
