import GeneralMassFormula.LocalFieldExtension
import GeneralMassFormula.DegreeFormula
import PadicFields.Invariants

/-!
# The two structures on a finite extension of a local field agree

Step G2d of the general mass formula. Let `K` be a nonarchimedean local field and `M` a finite
extension. `MassFormula` works with the integral closure `integralClosure 𝒪[K] M` and the radical
`maximalIdealAbove` of `𝓂[K]` in it; a local-field structure on `M` (such as the spectral-norm one
of `LocalFieldExtension.lean`) comes with its own valuation ring `𝒪[M]`, maximal ideal `𝓂[M]` and
residue field `𝓀[M]`. This file identifies the two.

* **Uniqueness of the extended valuation.** An element of `M` of spectral norm at most `1` has a
  minimal polynomial with coefficients in `𝒪[K]`, hence is integral over `𝒪[K]`
  (`isIntegral_of_spectralNorm_le_one`); so any valuation `w` of `M` whose restriction to `K` is
  equivalent to the valuation of `K` has `w x ≤ 1` there, and conversely by passing to inverses.
  Hence `w` induces the order of the spectral norm (`spectralNorm_le_iff_valuation`), any two such
  valuations are equivalent (`valuation_isEquiv`), and any valuative relation on `M` extending
  that of `K` is `extValuativeRel K M` (`extValuativeRel_eq`).
* **Rings of integers.** For any valuative relation on `M` extending that of `K`, an element is
  integral over `𝒪[K]` exactly when its valuation is at most `1`
  (`isIntegral_iff_valuation_le_one`), so `𝒪[M]` is the integral closure of `𝒪[K]`
  (`integer_eq_integralClosure`, `integerEquivIntegralClosure`).
* **Maximal ideals, invariants and residue cardinality.** For a finite subextension `E` of the
  separable closure carrying any compatible local-field structure, the isomorphism
  `𝒪[E] ≃ₐ[𝒪[K]] integers E` carries `𝓂[E]` to `maximalIdealAbove E` (`map_maximalIdeal`), so the
  valuation-theoretic `e` and `f` of `𝓂[E]` are MassFormula's (`ramificationIdx'_maximalIdeal`,
  `inertiaDeg_maximalIdeal`), and `q(E) = q(K)^{f(E/K)}` (`natCard_residueField`, `q_eq_pow`).

The uniqueness and integral-closure results are adapted from
`TauCeti/NumberTheory/LocalField/FiniteExtension/Basic.lean` of the Tau Ceti project
(Copyright 2026 The Tau Ceti contributors, Apache License 2.0), with Mathlib's
`Valuation.HasExtension` supplying the algebra structure on rings of integers.
-/

noncomputable section

open ValuativeRel MassFormula Polynomial

namespace GeneralMassFormula

attribute [local instance] Ideal.Quotient.field

section Uniqueness

variable (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (M : Type*) [Field M] [Algebra K M] [Module.Finite K M]

/-- The coefficients of the minimal polynomial of an element of spectral norm at most `1` lie in
`𝒪[K]`. -/
theorem coeff_minpoly_mem_integer_of_spectralNorm_le_one {x : M}
    (hx : letI := extNormedField K M; ‖x‖ ≤ 1) (n : ℕ) : (minpoly K x).coeff n ∈ 𝒪[K] := by
  let _ := nontriviallyNormedField K
  have hmon : (minpoly K x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  exact (Valuation.mem_integer_iff _ _).2
    ((normedField_norm_le_one_iff K _).1 ((spectralValue_le_one_iff hmon).1 hx n))

/-- An element of spectral norm at most `1` is integral over `𝒪[K]`. -/
theorem isIntegral_of_spectralNorm_le_one {x : M} (hx : letI := extNormedField K M; ‖x‖ ≤ 1) :
    IsIntegral 𝒪[K] x := by
  have hmon : (minpoly K x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hlifts : minpoly K x ∈ lifts (algebraMap 𝒪[K] K) :=
    (lifts_iff_coeff_lifts _).2 fun n =>
      ⟨⟨_, coeff_minpoly_mem_integer_of_spectralNorm_le_one K M hx n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlifts hmon
  exact ⟨q, hqm, by rw [← aeval_def, ← aeval_map_algebraMap K, hq, minpoly.aeval]⟩

variable {K M}

section Valuation

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation M Γ}
  (hw : (w.comap (algebraMap K M)).IsEquiv (valuation K))
include hw

/-- A valuation of `M` extending the valuation class of `K` is at most `1` where the spectral
norm is: such an element is integral over `𝒪[K]`, hence over the valuation ring of `w`. -/
theorem valuation_le_one_of_spectralNorm_le_one {x : M}
    (hx : letI := extNormedField K M; ‖x‖ ≤ 1) : w x ≤ 1 :=
  haveI : (valuation K).HasExtension w := ⟨hw.symm⟩
  (Valuation.mem_integer_iff _ _).1 ((Valuation.integer.integers w).mem_of_integral
    ((isIntegral_of_spectralNorm_le_one K M hx).tower_top (A := w.integer)))

theorem valuation_lt_one_of_spectralNorm_lt_one {x : M}
    (hx : letI := extNormedField K M; ‖x‖ < 1) : w x < 1 := by
  let _ := extNormedField K M
  -- compare a power of `x` with an element `y` of `K` with `0 < ‖y‖ < 1`
  obtain ⟨y, hy0, hy1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  have hy0' : algebraMap K M y ≠ 0 := by simpa using hy0
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hy0') hx
  have h : w (x ^ k / algebraMap K M y) ≤ 1 := by
    refine valuation_le_one_of_spectralNorm_le_one hw ?_
    rw [norm_div, norm_pow, div_le_one₀ (norm_pos_iff.2 hy0')]
    exact hk.le
  have hwy : w (algebraMap K M y) < 1 := by simpa using hw.lt_one_iff_lt_one.2 hy1
  have hwy0 : w (algebraMap K M y) ≠ 0 := by simpa using hy0'
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 hwy0)] at h
  by_contra hx1
  exact ((one_le_pow₀ (not_lt.1 hx1)).trans h).not_gt hwy

/-- A valuation of `M` extending the valuation class of `K` has the closed unit ball of the
spectral norm as its valuation ring. -/
theorem spectralNorm_le_one_iff_valuation (x : M) :
    letI := extNormedField K M
    ‖x‖ ≤ 1 ↔ w x ≤ 1 := by
  let _ := extNormedField K M
  refine ⟨valuation_le_one_of_spectralNorm_le_one hw, fun h => ?_⟩
  by_contra hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h' := valuation_lt_one_of_spectralNorm_lt_one hw (x := x⁻¹)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 hx))
  rw [map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using hx0))] at h'
  exact h'.not_ge h

/-- A valuation of `M` extending the valuation class of `K` induces the order of the spectral
norm. -/
theorem spectralNorm_le_iff_valuation (x y : M) :
    letI := extNormedField K M
    ‖x‖ ≤ ‖y‖ ↔ w x ≤ w y := by
  let _ := extNormedField K M
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hwy : w y ≠ 0 := by simpa using hy
  have h := spectralNorm_le_one_iff_valuation hw (x / y)
  rwa [norm_div, div_le_one₀ (norm_pos_iff.2 hy), map_div₀, div_le_one₀ (zero_lt_iff.2 hwy)] at h

omit hw in
/-- **Uniqueness of the extended valuation.** Two valuations of `M` extending the valuation class
of `K` are equivalent. -/
theorem valuation_isEquiv {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂] {w₁ : Valuation M Γ₁} {w₂ : Valuation M Γ₂}
    (h₁ : (w₁.comap (algebraMap K M)).IsEquiv (valuation K))
    (h₂ : (w₂.comap (algebraMap K M)).IsEquiv (valuation K)) : w₁.IsEquiv w₂ := fun x y =>
  (spectralNorm_le_iff_valuation h₁ x y).symm.trans (spectralNorm_le_iff_valuation h₂ x y)

end Valuation

end Uniqueness

/-! ### Rings of integers -/

section ValuativeExtension

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable {M : Type*} [Field M] [Algebra K M] [ValuativeRel M] [ValuativeExtension K M]

/-- The canonical valuation of a valuative extension extends the canonical valuation of the base,
in Mathlib's `Valuation.HasExtension` sense; this provides the `𝒪[K]`-algebra structure on
`𝒪[M]`. -/
instance hasExtension_valuation : (valuation K).HasExtension (valuation M) :=
  ⟨(ValuativeRel.isEquiv ((valuation M).comap (algebraMap K M)) (valuation K)).symm⟩

variable (K M)

omit [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
theorem isEquiv_comap : ((valuation M).comap (algebraMap K M)).IsEquiv (valuation K) :=
  ValuativeRel.isEquiv _ _

variable [Module.Finite K M]

theorem vle_iff_spectralNorm_le (x y : M) :
    letI := extNormedField K M
    x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [(valuation M).vle_iff_le, spectralNorm_le_iff_valuation (isEquiv_comap K M)]

/-- **Uniqueness of the extended valuative relation.** A valuative relation on `M` extending that
of `K` is the one defined by the spectral norm. -/
theorem extValuativeRel_eq : extValuativeRel K M = ‹ValuativeRel M› := by
  ext x y
  exact (extValuativeRel_vle_iff K M x y).trans (vle_iff_spectralNorm_le K M x y).symm

/-- **The integers of a finite extension are the integral elements.** -/
theorem isIntegral_iff_valuation_le_one (x : M) : IsIntegral 𝒪[K] x ↔ valuation M x ≤ 1 :=
  ⟨fun hx => (Valuation.mem_integer_iff _ _).1
      ((Valuation.integer.integers (valuation M)).mem_of_integral (hx.tower_top (A := 𝒪[M]))),
    fun hx => isIntegral_of_spectralNorm_le_one K M
      ((spectralNorm_le_one_iff_valuation (isEquiv_comap K M) x).2 hx)⟩

/-- `𝒪[M]` is the integral closure of `𝒪[K]` in `M`. -/
theorem integer_eq_integralClosure : 𝒪[M] = (integralClosure 𝒪[K] M).toSubring := by
  ext x
  rw [Subalgebra.mem_toSubring, mem_integralClosure_iff, isIntegral_iff_valuation_le_one,
    Valuation.mem_integer_iff]

/-- `𝒪[M]` is the integral closure of `𝒪[K]` in `M`, as `𝒪[K]`-algebras. -/
def integerEquivIntegralClosure : 𝒪[M] ≃ₐ[𝒪[K]] integralClosure 𝒪[K] M :=
  AlgEquiv.ofRingEquiv (f := RingEquiv.subringCongr (integer_eq_integralClosure K M))
    fun _ => Subtype.ext (RingEquiv.coe_subringCongr_apply _ _)

@[simp]
theorem coe_integerEquivIntegralClosure_apply (x : 𝒪[M]) :
    (integerEquivIntegralClosure K M x : M) = x := by
  rw [integerEquivIntegralClosure, AlgEquiv.ofRingEquiv_apply]
  exact RingEquiv.coe_subringCongr_apply _ _

end ValuativeExtension

/-! ### Subextensions of the separable closure -/

section IntermediateField

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E]
  [ValuativeRel E] [UniformSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension K E]

/-- The ring of integers of `E` as a local field is MassFormula's `integers E`. -/
def integerEquiv : 𝒪[E] ≃ₐ[𝒪[K]] B E := integerEquivIntegralClosure K E

/-- The identification of the rings of integers carries `𝓂[E]` to `maximalIdealAbove E`. -/
theorem map_maximalIdeal : Ideal.map (integerEquiv E) 𝓂[E] = maximalIdealAbove E := by
  rw [maximalIdealAbove_eq]
  exact IsLocalRing.map_maximalIdeal_of_surjective (integerEquiv E : 𝒪[E] →+* B E)
    (integerEquiv E).surjective

/-- The residue degree of `𝓂[E]` over `𝒪[K]` is MassFormula's residue degree. -/
theorem inertiaDeg_maximalIdeal :
    𝓂[E].inertiaDeg 𝒪[K] = (maximalIdealAbove E).inertiaDeg 𝒪[K] := by
  rw [← map_maximalIdeal E, PadicFields.Invariants.inertiaDeg_map]

/-- The ramification index of `𝓂[E]` over `𝓂[K]` is MassFormula's ramification index. -/
theorem ramificationIdx'_maximalIdeal : Ideal.ramificationIdx' 𝓂[K] 𝓂[E] = ramificationIdx E := by
  rw [MassFormula.ramificationIdx, ← map_maximalIdeal E, Ideal.ramificationIdx'_map_eq]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ M`, a quotient of an `integralClosure` subtype, is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason: the cardinality computation unfolds inside the `integralClosure` subtype.
/-- The residue field of `E` has `q(K)^{f(E/K)}` elements. -/
theorem natCard_residueField :
    Nat.card 𝓀[E] = Nat.card 𝓀[K] ^ (maximalIdealAbove E).inertiaDeg 𝒪[K] := by
  have e : 𝒪[E] ⧸ 𝓂[E] ≃+* B E ⧸ maximalIdealAbove E :=
    Ideal.quotientEquiv _ _ (integerEquiv E).toRingEquiv (by rw [← map_maximalIdeal E]; rfl)
  change Nat.card (𝒪[E] ⧸ 𝓂[E]) = Nat.card (𝒪[K] ⧸ 𝓂[K]) ^ _
  rw [Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := 𝒪[K] ⧸ 𝓂[K]),
    finrank_quotient_maximalIdealAbove]

/-- `q(E) = q(K)^{f(E/K)}`. -/
theorem q_eq_pow : q E = q K ^ (maximalIdealAbove E).inertiaDeg 𝒪[K] :=
  natCard_residueField E

end IntermediateField

/-- The spectral-norm structures of `LocalFieldExtension.lean` satisfy the hypotheses above: for
every finite subextension `E`, `𝒪[E]` is MassFormula's `integers E`. -/
theorem integer_eq_integralClosure_spectral {K : Type*} [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] :
    letI := extValuativeRel K E
    𝒪[E] = (MassFormula.integers E).toSubring :=
  letI := extValuativeRel K E
  haveI := ext_valuativeExtension K E
  integer_eq_integralClosure K E

end GeneralMassFormula

end
