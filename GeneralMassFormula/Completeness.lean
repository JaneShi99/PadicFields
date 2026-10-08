import GeneralMassFormula.QuadraticTest

/-!
# Completeness from matching mass

The last Part 2 requirement of `roadmap.md`: a finite list of pairwise non-isomorphic
candidates in a counted class, whose certified weights `1 / (w q^d)` sum to the mass of the
class, is a complete list of the `K`-isomorphism classes.

* **The criterion.** `mem_of_sum_eq_tsum`: in `ℝ≥0∞`, a finite subfamily of positive terms whose
  sum is the full finite total is the whole family. `existsUnique_of_sum_eq_tsum`: for a class
  `S` with representatives `R`, candidates `C ⊆ S` that are pairwise non-isomorphic and whose
  weights sum to the (finite) mass of `R` are representatives of all of `S`: the candidates
  inject into `R` preserving weights (`w` and `d` are invariants), so their image has the full
  mass, hence is all of `R`. The class is never assumed finite, and the weights are positive
  without any finiteness hypothesis on the candidates.
* **With the masses of G5.** `existsUnique_of_sum_eq_degree` (degree `n`, mass
  `∑_{f ∣ n} 1 / (f q^{n − f})`) and `existsUnique_of_sum_eq_partition` (the `(e, f)` partition,
  mass `1 / (f q^{f (e − 1)})`), with representative sets chosen independently of the candidates
  (`exists_isDegreeRepresentativeSet`, G5's `exists_isPartitionRepresentativeSet`).
* **The quadratic extensions of `ℚ₃` from the mass.** `K', L', U'` are quadratic, pairwise
  non-isomorphic (Part 1: `Example7`, `Example13`), and their certified weights
  `1/6 + 1/6 + 1/2` (G6's `sum_discWeight`) equal the degree-`2` mass `1/3 + 1/2` (G6's
  `sum_divisors_two`); so **`QuadraticTest.existsUnique_algEquiv_of_mass`**: every quadratic
  subextension of the separable closure of `ℚ₃` is isomorphic to exactly one of them. The proof
  does not use the earlier classification (`Example15.existsUnique_algEquiv`,
  `Example14.nonempty_algEquiv_U'`, `Example11.sigma_eq`) nor G6's representative-set and
  mass-total lemmas. The partition versions `existsUnique_algEquiv_of_mass_ramified` (`{K', L'}`
  from `1/3`) and `existsUnique_algEquiv_of_mass_unramified` (`{U'}` from `1/2`) are included.
-/

noncomputable section

open ValuativeRel MassFormula Module
open scoped ENNReal

namespace GeneralMassFormula

/-! ### The criterion -/

/-- In `ℝ≥0∞`, a finite subfamily of positive terms whose sum is the full, finite, total is the
whole family: a missing term would make a finite subsum exceed the total. -/
theorem mem_of_sum_eq_tsum {ι : Type*} {m : ι → ℝ≥0∞} (hm : ∀ i, 0 < m i)
    (hT : ∑' i, m i ≠ ⊤) (s : Finset ι) (hs : ∑ i ∈ s, m i = ∑' i, m i) (i : ι) : i ∈ s := by
  classical
  by_contra hi
  have h1 : ∑ j ∈ insert i s, m j ≤ ∑' j, m j := ENNReal.sum_le_tsum _
  rw [Finset.sum_insert hi, hs] at h1
  have h2 : m i ≤ 0 := (ENNReal.add_le_add_iff_right hT).1 (by simpa using h1)
  exact (hm i).ne' (nonpos_iff_eq_zero.1 h2)

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]

omit [IsUniformAddGroup K] in
/-- The weight `1 / (w q^d)` of a subextension is positive (its denominator is a finite
natural number). -/
theorem weight_pos (E : IntermediateField K (SeparableClosure K)) :
    0 < 1 / ((w E : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E) :=
  ENNReal.div_pos_iff.2 ⟨one_ne_zero, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top_iff.2 (Or.inl (ENNReal.natCast_ne_top _)))⟩

omit [IsUniformAddGroup K] in
/-- The weight is a `K`-isomorphism invariant. -/
theorem weight_eq_of_algEquiv {E E' : IntermediateField K (SeparableClosure K)}
    (ψ : E ≃ₐ[K] E') :
    1 / ((w E : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E) = 1 / ((w E' : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E') := by
  rw [w_eq_of_algEquiv ψ, d_eq_of_algEquiv ψ]

omit [IsUniformAddGroup K] in
/-- **Completeness from matching mass.** Let `S` be a class of subextensions with a set `R` of
representatives of its `K`-isomorphism classes, of total mass `T < ∞`. If finitely many
candidates `C ⊆ S` are pairwise non-isomorphic and their weights sum to `T`, then every member of
`S` is `K`-isomorphic to exactly one candidate. -/
theorem existsUnique_of_sum_eq_tsum {S R : Set (IntermediateField K (SeparableClosure K))}
    (hR : ∀ E ∈ S, ∃! M, M ∈ R ∧ Nonempty (E ≃ₐ[K] M))
    (C : Finset (IntermediateField K (SeparableClosure K))) (hCS : ∀ E ∈ C, E ∈ S)
    (hC : ∀ E ∈ C, ∀ E' ∈ C, Nonempty (E ≃ₐ[K] E') → E = E') {T : ℝ≥0∞} (hT : T ≠ ⊤)
    (hmass : ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d M.1) = T)
    (hsum : ∑ E ∈ C, 1 / ((w E : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E) = T) :
    ∀ E ∈ S, ∃! F, F ∈ C ∧ Nonempty (E ≃ₐ[K] F) := by
  classical
  -- the representative of a candidate
  let rep : {E // E ∈ C} → ↥R := fun E =>
    ⟨(hR E.1 (hCS E.1 E.2)).choose, ((hR E.1 (hCS E.1 E.2)).choose_spec.1).1⟩
  have hrep_iso : ∀ E : {E // E ∈ C}, Nonempty (E.1 ≃ₐ[K] (rep E).1) := fun E =>
    ((hR E.1 (hCS E.1 E.2)).choose_spec.1).2
  -- pairwise non-isomorphic candidates have distinct representatives
  have hrep_inj : ∀ E ∈ C.attach, ∀ E' ∈ C.attach, rep E = rep E' → E = E' := by
    intro E _ E' _ h
    obtain ⟨ψ⟩ := hrep_iso E
    obtain ⟨ψ'⟩ := hrep_iso E'
    rw [h] at ψ
    exact Subtype.ext (hC E.1 E.2 E'.1 E'.2 ⟨ψ.trans ψ'.symm⟩)
  -- the representatives of the candidates carry the whole mass
  have himage : ∑ M ∈ C.attach.image rep, 1 / ((w M.1 : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d M.1) =
      ∑' M : R, 1 / ((w M.1 : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d M.1) := by
    rw [hmass, ← hsum, Finset.sum_image hrep_inj, ← Finset.sum_attach C]
    exact Finset.sum_congr rfl fun E _ =>
      (weight_eq_of_algEquiv (Classical.choice (hrep_iso E))).symm
  -- hence every representative is the representative of a candidate
  have hall : ∀ M : ↥R, ∃ E : {E // E ∈ C}, rep E = M := fun M => by
    have hmem := mem_of_sum_eq_tsum (fun M : ↥R => weight_pos M.1) (by rw [hmass]; exact hT) _
      himage M
    obtain ⟨E, -, hE⟩ := Finset.mem_image.1 hmem
    exact ⟨E, hE⟩
  intro E hE
  obtain ⟨M, ⟨hMR, ⟨ψ⟩⟩, -⟩ := hR E hE
  obtain ⟨F, hF⟩ := hall ⟨M, hMR⟩
  obtain ⟨φ⟩ := hrep_iso F
  rw [hF] at φ
  exact ⟨F.1, ⟨F.2, ⟨ψ.trans φ.symm⟩⟩,
    fun F' ⟨hF', ⟨ψ'⟩⟩ => hC F' hF' F.1 F.2 ⟨ψ'.symm.trans (ψ.trans φ.symm)⟩⟩

/-! ### Representatives of the degree-`n` classes -/

omit [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
/-- A class of subextensions closed under `K`-isomorphism has a set of representatives: one per
class, through the quotient by `K`-isomorphism (as `exists_isPartitionRepresentativeSet`). -/
theorem exists_representativeSet (S : Set (IntermediateField K (SeparableClosure K)))
    (hS : ∀ E ∈ S, ∀ E' : IntermediateField K (SeparableClosure K),
      Nonempty (E ≃ₐ[K] E') → E' ∈ S) :
    ∃ R ⊆ S, ∀ E ∈ S, ∃! M, M ∈ R ∧ Nonempty (E ≃ₐ[K] M) := by
  classical
  let r : Setoid (IntermediateField K (SeparableClosure K)) :=
    ⟨fun E E' => Nonempty (E ≃ₐ[K] E'),
      ⟨fun _ => ⟨AlgEquiv.refl⟩, fun ⟨ψ⟩ => ⟨ψ.symm⟩, fun ⟨ψ⟩ ⟨ψ'⟩ => ⟨ψ.trans ψ'⟩⟩⟩
  refine ⟨Set.range (fun c : Quotient r => c.out) ∩ S, Set.inter_subset_right, fun E hE => ?_⟩
  have hout : ∀ E' : IntermediateField K (SeparableClosure K),
      Nonempty (E' ≃ₐ[K] (⟦E'⟧ : Quotient r).out) :=
    fun E' => (Quotient.exact (Quotient.out_eq (⟦E'⟧ : Quotient r))).map AlgEquiv.symm
  refine ⟨(⟦E⟧ : Quotient r).out, ⟨⟨⟨_, rfl⟩, hS E hE _ (hout E)⟩, hout E⟩, ?_⟩
  rintro M ⟨⟨⟨c, rfl⟩, -⟩, hiso⟩
  have hc : c = ⟦E⟧ := by
    rw [← Quotient.out_eq c]
    exact Quotient.sound (hiso.map AlgEquiv.symm)
  rw [hc]

omit [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
/-- Sets of representatives of the `K`-isomorphism classes of the extensions of degree `n`
exist. -/
theorem exists_isDegreeRepresentativeSet (n : ℕ) : ∃ R, IsDegreeRepresentativeSet K n R := by
  have key := exists_representativeSet (K := K) {E | finrank K E = n}
    (fun E hE E' hiso => by
      obtain ⟨ψ⟩ := hiso
      change finrank K E' = n
      exact (finrank_eq_of_algEquiv ψ).symm.trans hE)
  obtain ⟨R, hRS, hR⟩ := key
  exact ⟨R, fun M hM => hRS hM, fun E hE => hR E hE⟩

/-! ### With the masses of G5 -/

/-- **Completeness in degree `n` from the mass `∑_{f ∣ n} 1 / (f q^{n − f})`.** Pairwise
non-isomorphic extensions of degree `n` whose weights sum to the degree-`n` mass represent all
the `K`-isomorphism classes of degree `n`. -/
theorem existsUnique_of_sum_eq_degree (n : ℕ) (hn : 0 < n)
    (C : Finset (IntermediateField K (SeparableClosure K))) (hCn : ∀ E ∈ C, finrank K E = n)
    (hC : ∀ E ∈ C, ∀ E' ∈ C, Nonempty (E ≃ₐ[K] E') → E = E')
    (hsum : ∑ E ∈ C, 1 / ((w E : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E) =
      ∑ f ∈ n.divisors, 1 / ((f : ℝ≥0∞) * (q K : ℝ≥0∞) ^ (n - f))) :
    ∀ E : IntermediateField K (SeparableClosure K), finrank K E = n →
      ∃! F, F ∈ C ∧ Nonempty (E ≃ₐ[K] F) := by
  obtain ⟨R, hR⟩ := exists_isDegreeRepresentativeSet (K := K) n
  have hq0 : (q K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_q K)).ne'
  have hT : ∑ f ∈ n.divisors, 1 / ((f : ℝ≥0∞) * (q K : ℝ≥0∞) ^ (n - f)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun f hf => ENNReal.div_ne_top ENNReal.one_ne_top
      (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pos_of_mem_divisors hf).ne') (pow_ne_zero _ hq0))
  exact existsUnique_of_sum_eq_tsum (S := {E | finrank K E = n}) hR.2 C hCn hC hT
    (tsum_one_div_w_mul_q_pow_d_degree n hn R hR) hsum

/-- **Completeness in the `(e, f)` partition from the mass `1 / (f q^{f (e − 1)})`.** -/
theorem existsUnique_of_sum_eq_partition (e f : ℕ) (he : 0 < e) [NeZero f]
    (C : Finset (IntermediateField K (SeparableClosure K))) (hCm : ∀ E ∈ C, E ∈ partition K e f)
    (hC : ∀ E ∈ C, ∀ E' ∈ C, Nonempty (E ≃ₐ[K] E') → E = E')
    (hsum : ∑ E ∈ C, 1 / ((w E : ℝ≥0∞) * (q K : ℝ≥0∞) ^ d E) =
      1 / ((f : ℝ≥0∞) * (q K : ℝ≥0∞) ^ (f * (e - 1)))) :
    ∀ E ∈ partition K e f, ∃! F, F ∈ C ∧ Nonempty (E ≃ₐ[K] F) := by
  obtain ⟨R, hR⟩ := exists_isPartitionRepresentativeSet K e f
  have hq0 : (q K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_q K)).ne'
  have hT : 1 / ((f : ℝ≥0∞) * (q K : ℝ≥0∞) ^ (f * (e - 1))) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.one_ne_top
      (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne f)) (pow_ne_zero _ hq0))
  exact existsUnique_of_sum_eq_tsum hR.2 C hCm hC hT (tsum_one_div_w_mul_q_pow_d e f he R hR)
    hsum

/-! ### The quadratic extensions of `ℚ₃`, from the mass `5/6` -/

namespace QuadraticTest

open PadicFields

open scoped Classical in
/-- The three candidates are pairwise non-isomorphic: Part 1 (`Example7`, Panayi's algorithm) for
`K'` and `L'`, and the ramification index (`Example13`) for `U'`. -/
theorem eq_of_nonempty_algEquiv :
    ∀ E ∈ ({Example2.K', Example2.L', Example12.U'} : Finset _),
      ∀ E' ∈ ({Example2.K', Example2.L', Example12.U'} : Finset _),
        Nonempty (E ≃ₐ[ℚ_[3]] E') → E = E' := by
  intro E hE E' hE' h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE hE'
  rcases hE with rfl | rfl | rfl <;> rcases hE' with rfl | rfl | rfl
  · rfl
  · exact (Example7.isEmpty_algEquiv_K'_L'.false (Classical.choice h)).elim
  · exact (Example13.isEmpty_algEquiv_K'_U'.false (Classical.choice h)).elim
  · exact (Example7.isEmpty_algEquiv_L'_K'.false (Classical.choice h)).elim
  · rfl
  · exact (Example13.isEmpty_algEquiv_L'_U'.false (Classical.choice h)).elim
  · exact (Example13.isEmpty_algEquiv_U'_K'.false (Classical.choice h)).elim
  · exact (Example13.isEmpty_algEquiv_U'_L'.false (Classical.choice h)).elim
  · rfl

open scoped Classical in
/-- The three candidates are quadratic. -/
theorem finrank_eq_two :
    ∀ E ∈ ({Example2.K', Example2.L', Example12.U'} : Finset _), finrank ℚ_[3] E = 2 := by
  intro E hE
  simp only [Finset.mem_insert, Finset.mem_singleton] at hE
  rcases hE with rfl | rfl | rfl
  · exact (mem_sigma.1 Example2.K'_mem_sigma).1
  · exact (mem_sigma.1 Example2.L'_mem_sigma).1
  · exact Example12.finrank_U'

open scoped Classical in
/-- The certified weights `1/6 + 1/6 + 1/2` are the degree-`2` mass `1/3 + 1/2` of the general
theorem (both are `5/6`). -/
theorem sum_discWeight_eq_sum_divisors :
    ∑ E ∈ ({Example2.K', Example2.L', Example12.U'} : Finset _),
        1 / ((w E : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d E) =
      ∑ f ∈ Nat.divisors 2, 1 / ((f : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ (2 - f)) := by
  rw [Example8.q_eq, Nat.cast_ofNat, sum_discWeight, sum_divisors_two]

/-- **The classification of the quadratic extensions of `ℚ₃`, from the mass.** Every quadratic
subextension of the separable closure of `ℚ₃` is `ℚ₃`-isomorphic to exactly one of
`K' = ℚ₃(√−3)`, `L' = ℚ₃(√−6)`, `U' = ℚ₃(√−1)`: the three are pairwise non-isomorphic and their
certified weights sum to the degree-`2` mass `5/6`. The earlier classification
(`Example15.existsUnique_algEquiv`) is not used. -/
theorem existsUnique_algEquiv_of_mass (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))
    (hE : finrank ℚ_[3] E = 2) :
    ∃! F, F ∈ ({Example2.K', Example2.L', Example12.U'} :
      Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧ Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  classical
  have h := existsUnique_of_sum_eq_degree 2 two_pos _ finrank_eq_two eq_of_nonempty_algEquiv
    sum_discWeight_eq_sum_divisors E hE
  simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using h

open scoped Classical in
/-- The `(2, 1)` partition from the mass `1/3`: every totally ramified quadratic subextension is
isomorphic to exactly one of `K'`, `L'` (`Example11.sigma_eq` is not used). -/
theorem existsUnique_algEquiv_of_mass_ramified
    (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])) (hE : E ∈ partition ℚ_[3] 2 1) :
    ∃! F, F ∈ ({Example2.K', Example2.L'} :
      Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧ Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  have hmem : ∀ F ∈ ({Example2.K', Example2.L'} : Finset _), F ∈ partition ℚ_[3] 2 1 := by
    intro F hF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl
    · exact K'_mem_partition
    · exact L'_mem_partition
  have hpair : ∀ F ∈ ({Example2.K', Example2.L'} : Finset _),
      ∀ F' ∈ ({Example2.K', Example2.L'} : Finset _), Nonempty (F ≃ₐ[ℚ_[3]] F') → F = F' := by
    intro F hF F' hF' h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF hF'
    rcases hF with rfl | rfl <;> rcases hF' with rfl | rfl
    · rfl
    · exact (Example7.isEmpty_algEquiv_K'_L'.false (Classical.choice h)).elim
    · exact (Example7.isEmpty_algEquiv_L'_K'.false (Classical.choice h)).elim
    · rfl
  have hsum : ∑ F ∈ ({Example2.K', Example2.L'} : Finset _),
      1 / ((w F : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d F) =
        1 / (((1 : ℕ) : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ (1 * (2 - 1))) := by
    rw [Example8.q_eq, Nat.cast_ofNat, Example10.sum_discWeight]
    norm_num
  have h := existsUnique_of_sum_eq_partition 2 1 two_pos _ hmem hpair hsum E hE
  simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using h

open scoped Classical in
/-- The `(1, 2)` partition from the mass `1/2`: every unramified quadratic subextension is
isomorphic to `U'` (`Example14.nonempty_algEquiv_U'` is not used). -/
theorem existsUnique_algEquiv_of_mass_unramified
    (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])) (hE : E ∈ partition ℚ_[3] 1 2) :
    ∃! F, F ∈ ({Example12.U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧
      Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  have hmem : ∀ F ∈ ({Example12.U'} : Finset _), F ∈ partition ℚ_[3] 1 2 := by
    intro F hF
    rw [Finset.mem_singleton] at hF
    rw [hF]
    exact U'_mem_partition
  have hpair : ∀ F ∈ ({Example12.U'} : Finset _), ∀ F' ∈ ({Example12.U'} : Finset _),
      Nonempty (F ≃ₐ[ℚ_[3]] F') → F = F' := by
    intro F hF F' hF' _
    rw [Finset.mem_singleton] at hF hF'
    rw [hF, hF']
  have hsum : ∑ F ∈ ({Example12.U'} : Finset _),
      1 / ((w F : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ d F) =
        1 / (((2 : ℕ) : ℝ≥0∞) * (q ℚ_[3] : ℝ≥0∞) ^ (2 * (1 - 1))) := by
    rw [Example8.q_eq, Nat.cast_ofNat, Finset.sum_singleton, discWeight_U']
    norm_num
  have h := existsUnique_of_sum_eq_partition 1 2 one_pos _ hmem hpair hsum E hE
  simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using h

end QuadraticTest

end GeneralMassFormula

end
