import Cases.Q3Deg2.Unramified
import PadicFields.AdicComplete

/-!
# Uniqueness of the unramified quadratic extension of `ℚ₃`

Part 2, step 7a. Let `E` be a subfield of the separable closure of `ℚ₃` with `[E : ℚ₃] = 2` and
residue degree `f = 2`. Write `A = 𝒪[ℚ₃]` with maximal ideal `𝓂 = (3)`, `k = A ⧸ 𝓂 ≅ 𝔽₃`,
`B = integers E`, `I = 𝓂 B`, and `M = maximalIdealAbove E = √I`; the general structure of `B`
(free of rank `2`, `B ⧸ I` of `k`-dimension `2`, `I`-adically complete, `M` maximal over `𝓂`)
is `GeneralMassFormula.DegreeFormula` at `K = ℚ₃`.

* `B ⧸ I` has nine elements (`natCard_quotient`). The hypothesis `f = 2` gives `B ⧸ M` also
  `k`-dimension `2`; the surjection `B ⧸ I → B ⧸ M` between finite sets of the same cardinality
  is injective, so `M = I` (`maximalIdealAbove_eq`) and `B ⧸ I` is the field with nine elements.
* In the field with nine elements `−1` is a square, and a square root of `−1` is a simple root of
  `X² + 1`; Hensel's lemma (`PadicFields.AdicComplete`) lifts it to `β ∈ B` with `β² + 1 = 0`
  (`exists_sq_add_one_eq_zero`).
* Then `β − 1` is a root of `X² + 2X + 2`, so evaluation gives a `ℚ₃`-algebra map from the field
  `U = ℚ₃[X]/(X² + 2X + 2)` to `E`, injective since `U` is a field and surjective by dimensions.
  Hence `E ≅ U ≅ U'` (`nonempty_algEquiv_U'`).

This is the earlier route; the classification from the mass `5/6` (`Completeness.lean`) does not
use it.
-/

noncomputable section

open Polynomial ValuativeRel MassFormula GeneralMassFormula PadicFields Module

namespace Q3Deg2.UnramifiedUniqueness

attribute [local instance] Ideal.Quotient.field

theorem natCard_residueField : Nat.card (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]) = 3 := Qp.natCard_residueField

variable (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))

theorem three_mem_I : (3 : B E) ∈ I E := by
  rw [← map_ofNat (algebraMap 𝒪[ℚ_[3]] (B E)) 3]
  exact Ideal.mem_map_of_mem _
    (by rw [Qp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _)

section Finite

variable [FiniteDimensional ℚ_[3] E]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ I`, a quotient of an `integralClosure` subtype, is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason: the cardinality computation unfolds inside the `integralClosure` subtype.
/-- For a quadratic `E`, the ring `B ⧸ 3B` has nine elements. -/
theorem natCard_quotient (hE : finrank ℚ_[3] E = 2) : Nat.card (B E ⧸ I E) = 3 ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := 𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]), finrank_quotient, hE,
    natCard_residueField]

end Finite

/-! ### The maximal ideal is `3B` when `f = 2` -/

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ I`, a quotient of an `integralClosure` subtype, is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason: the cardinality comparison unfolds inside the `integralClosure` subtype.
/-- For a quadratic `E` with residue degree `2`, the maximal ideal of `B` is `3B`: both `B ⧸ 3B`
and `B ⧸ M` have nine elements. -/
theorem maximalIdealAbove_eq (hE : finrank ℚ_[3] E = 2)
    (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2) : maximalIdealAbove E = I E := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  rw [Ideal.inertiaDeg_eq_of_isMaximal (p := 𝓂[ℚ_[3]])] at hf
  have := Module.finite_of_finrank_eq_succ hf
  refine AdicComplete.eq_of_le_of_natCard_quotient_le (I_le_maximalIdealAbove E) ?_
  rw [natCard_quotient E hE, Module.natCard_eq_pow_finrank (K := 𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]), hf,
    natCard_residueField]

/-- `B` contains a square root of `−1`: its residue field has nine elements and characteristic `3`,
and `B` is complete, so `AdicComplete.exists_sq_add_one_eq_zero_of_natCard` applies. -/
theorem exists_sq_add_one_eq_zero (hE : finrank ℚ_[3] E = 2)
    (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2) : ∃ β : B E, β ^ 2 + 1 = 0 := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  have : (I E).IsMaximal := maximalIdealAbove_eq E hE hf ▸ isMaximal_maximalIdealAbove E
  have := isAdicComplete_I E
  exact AdicComplete.exists_sq_add_one_eq_zero_of_natCard (I E) (natCard_quotient E hE)
    (Ideal.Quotient.eq_zero_iff_mem.2 (three_mem_I E))

/-! ### The isomorphism with `U'` -/

/-- **Uniqueness of the unramified quadratic extension of `ℚ₃`.** Every quadratic subextension of
the separable closure with residue degree `2` is `ℚ₃`-isomorphic to `U' = ℚ₃(rootU)`. -/
theorem nonempty_algEquiv_U' (hE : finrank ℚ_[3] E = 2)
    (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2) :
    Nonempty (E ≃ₐ[ℚ_[3]] U') := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨β, hβ⟩ := exists_sq_add_one_eq_zero E hE hf
  have h : algebraMap (B E) E β ^ 2 + 1 = 0 := by simpa using congrArg (algebraMap (B E) E) hβ
  -- `β - 1` is a root of `X² + 2X + 2`, so evaluation at it maps `U` to `E`
  let φ : U →ₐ[ℚ_[3]] E :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ_[3] E) (algebraMap (B E) E β - 1) (by
      simp only [g, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat]
      linear_combination h)
  have hinj : Function.Injective φ := φ.toRingHom.injective
  exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := φ.toLinearMap) (finrank_U.trans hE.symm)).1 hinj⟩).symm.trans equiv_U⟩

end Q3Deg2.UnramifiedUniqueness

end
