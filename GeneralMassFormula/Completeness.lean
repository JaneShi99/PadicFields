import GeneralMassFormula.Partition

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
* **Application.** The case `(p, n) = (3, 2)` applies these criteria in
  `Cases/Q3Deg2/Completeness.lean`: the three quadratic extensions of `ℚ₃`, pairwise
  non-isomorphic with certified weights `1/6 + 1/6 + 1/2 = 5/6`, are all the quadratic extensions.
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

end GeneralMassFormula

end
