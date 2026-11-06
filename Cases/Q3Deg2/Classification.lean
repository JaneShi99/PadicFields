import Cases.Q3Deg2.RamifiedClassification
import Cases.Q3Deg2.UnramifiedUniqueness

/-!
# Classification of the quadratic extensions of `ℚ₃` (the earlier route)

Part 2, step 7b. Let `E` be a quadratic subextension of the separable closure of `ℚ₃`.

* **`e f = 2`.** The degree formula `e(E/K) f(E/K) = [E : K]` of
  `GeneralMassFormula.DegreeFormula` at `K = ℚ₃` (`ramificationIdx_mul_inertiaDeg`) gives
  `(e, f) = (2, 1)` or `(1, 2)` (`ramificationIdx_inertiaDeg`).
* **Classification.** In the first case `E ∈ sigma ℚ_[3] 2 = {K', L'}`
  (`RamifiedClassification.sigma_eq`); in the second `E ≅ U'`
  (`UnramifiedUniqueness.nonempty_algEquiv_U'`). Pairwise non-isomorphism of `K'`, `L'`, `U'`
  makes the representative unique (`existsUnique_algEquiv`): every quadratic extension of `ℚ₃` is
  isomorphic to exactly one of `ℚ₃(√−3)`, `ℚ₃(√−6)`, `ℚ₃(√−1)`.

The classification from the mass `5/6` (`Completeness.lean`) reproves `existsUnique_algEquiv`
without this file, `RamifiedClassification.sigma_eq` or `UnramifiedUniqueness`.
-/

noncomputable section

open ValuativeRel MassFormula GeneralMassFormula Module

namespace Q3Deg2.Classification

variable (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])) [FiniteDimensional ℚ_[3] E]

/-- The fundamental identity for the quadratic extension `E`: `e(E/ℚ₃) f(E/ℚ₃) = [E : ℚ₃] = 2`. -/
theorem ramificationIdx_mul_inertiaDeg (hE : finrank ℚ_[3] E = 2) :
    ramificationIdx E * (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2 :=
  (GeneralMassFormula.ramificationIdx_mul_inertiaDeg E).trans hE

/-- **The partition.** A quadratic extension of `ℚ₃` has `(e, f) = (2, 1)` or `(1, 2)`. -/
theorem ramificationIdx_inertiaDeg (hE : finrank ℚ_[3] E = 2) :
    ramificationIdx E = 2 ∧ (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 1 ∨
      ramificationIdx E = 1 ∧ (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2 := by
  have h := ramificationIdx_mul_inertiaDeg E hE
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ (Dvd.intro _ h) with h1 | h1 <;>
    rw [h1] at h ⊢ <;> omega

omit [FiniteDimensional ℚ_[3] E] in
/-- **Classification of the quadratic extensions of `ℚ₃`.** Every quadratic subextension of the
separable closure is `ℚ₃`-isomorphic to exactly one of `K' = ℚ₃(√−3)`, `L' = ℚ₃(√−6)`,
`U' = ℚ₃(√−1)`. -/
theorem existsUnique_algEquiv (hE : finrank ℚ_[3] E = 2) :
    ∃! F, F ∈ ({K', L', U'} : Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧
      Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  rcases ramificationIdx_inertiaDeg E hE with ⟨he, -⟩ | ⟨-, hf⟩
  · -- totally ramified: `E ∈ sigma ℚ_[3] 2 = {K', L'}`
    have hmem : E ∈ sigma ℚ_[3] 2 := ⟨hE, show ramificationIdx E = _ from he.trans hE.symm⟩
    rw [RamifiedClassification.sigma_eq] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    refine ⟨E, ⟨by simpa using hmem.imp_right Or.inl, ⟨AlgEquiv.refl⟩⟩, fun F ⟨hF, ⟨φ⟩⟩ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hmem with rfl | rfl <;> rcases hF with rfl | rfl | rfl
    · rfl
    · exact (Certificate.isEmpty_algEquiv_K'_L'.false φ).elim
    · exact (Unramified.isEmpty_algEquiv_K'_U'.false φ).elim
    · exact (Certificate.isEmpty_algEquiv_L'_K'.false φ).elim
    · rfl
    · exact (Unramified.isEmpty_algEquiv_L'_U'.false φ).elim
  · -- unramified: `E ≅ U'`
    obtain ⟨ψ⟩ := UnramifiedUniqueness.nonempty_algEquiv_U' E hE hf
    refine ⟨U', ⟨by simp, ⟨ψ⟩⟩, fun F ⟨hF, ⟨φ⟩⟩ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl
    · exact (Unramified.isEmpty_algEquiv_U'_K'.false (ψ.symm.trans φ)).elim
    · exact (Unramified.isEmpty_algEquiv_U'_L'.false (ψ.symm.trans φ)).elim
    · rfl

end Q3Deg2.Classification

end
