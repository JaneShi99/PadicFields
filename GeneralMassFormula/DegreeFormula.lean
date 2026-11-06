import MassFormula
import PadicFields.AdicComplete

/-!
# The degree formula `e f = [E : K]` for a finite extension of a local field

Step G2b of the general mass formula: the structure of the ring of integers of a finite
extension of an arbitrary nonarchimedean local field `K`, from the general completeness and
locality lemmas of `PadicFields/AdicComplete.lean`. Let `E` be a finite-dimensional intermediate
field of the separable closure of `K`, `A = 𝒪[K]` with maximal ideal `𝓂 = 𝓂[K]`,
`B = MassFormula.integers E`, `I = 𝓂 B` and `M = maximalIdealAbove E = √I`.

* `B` is a Dedekind domain, free of rank `[E : K]` over `A`; `B ⧸ I` is a finite nontrivial
  `𝓀[K]`-algebra of dimension `[E : K]` (`finrank_quotient`); `B` is `I`-adically complete
  (`isAdicComplete_I`).
* `B` is local (`IsLocalRing (B E)`): the idempotent-lifting argument of `AdicComplete.lean`
  (`isLocalRing_of_isIdempotentElem`, `isLocalRing_of_quotient`). Its maximal ideal is `M`
  (`maximalIdealAbove_eq`).
* Mathlib's degree formula `∑ e(Q) f(Q) = rank_A B` over the primes `Q` of `B` above `𝓂` has the
  single term `Q = M`, which gives `e(E/K) f(E/K) = [E : K]` (`ramificationIdx_mul_inertiaDeg`)
  with MassFormula's `ramificationIdx` and `Ideal.inertiaDeg`. In particular `e, f ≥ 1`, and `E`
  is totally ramified exactly when `f = 1` (`isTotallyRamified_iff_inertiaDeg_eq_one`).
-/

noncomputable section

open ValuativeRel MassFormula

namespace GeneralMassFormula

attribute [local instance] Ideal.Quotient.field

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]

instance isFractionRing_integer : IsFractionRing 𝒪[K] K :=
  inferInstanceAs (IsFractionRing (valuation K).valuationSubring K)

instance : Finite (𝒪[K] ⧸ 𝓂[K]) := inferInstanceAs (Finite 𝓀[K])

variable (E : IntermediateField K (SeparableClosure K))

/-- The ring of integers of `E`. -/
abbrev B : Type _ := MassFormula.integers E

/-- The ideal `𝓂[K] B`. -/
abbrev I : Ideal (B E) := Ideal.map (algebraMap 𝒪[K] (B E)) 𝓂[K]

instance : IsIntegralClosure (B E) 𝒪[K] E :=
  inferInstanceAs (IsIntegralClosure (integralClosure 𝒪[K] E) 𝒪[K] E)

instance : Module.IsTorsionFree 𝒪[K] E := .trans_faithfulSMul 𝒪[K] K E

omit [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
theorem algebraMap_injective : Function.Injective (algebraMap 𝒪[K] (B E)) :=
  Function.Injective.of_comp (f := algebraMap (B E) E) (by
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq 𝒪[K] K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective _ _))

omit [IsUniformAddGroup K] in
theorem I_ne_bot : I E ≠ ⊥ := by
  rw [Ne, Ideal.map_eq_bot_iff_of_injective (algebraMap_injective E)]
  exact IsDiscreteValuationRing.not_a_field _

omit [IsUniformAddGroup K] in
theorem I_le_maximalIdealAbove : I E ≤ maximalIdealAbove E := Ideal.le_radical

section Finite

variable [FiniteDimensional K E]

instance : Module.Finite 𝒪[K] (B E) := IsIntegralClosure.finite 𝒪[K] K E (B E)

instance : Module.Free 𝒪[K] (B E) := IsIntegralClosure.module_free 𝒪[K] K E (B E)

instance : IsDedekindDomain (B E) := integralClosure.isDedekindDomain 𝒪[K] K E

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ I`, a quotient of an `integralClosure` subtype, is expensive.
omit [IsUniformAddGroup K] in
/-- `B ⧸ 𝓂 B` has the same dimension over the residue field as `E` over `K`. -/
theorem finrank_quotient :
    Module.finrank (𝒪[K] ⧸ 𝓂[K]) (B E ⧸ I E) = Module.finrank K E :=
  IsLocalRing.finrank_quotient_map.trans (IsIntegralClosure.rank 𝒪[K] K E (B E))

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason: the dimension bound unfolds inside the `integralClosure` subtype.
instance : Module.Finite (𝒪[K] ⧸ 𝓂[K]) (B E ⧸ I E) :=
  Module.finite_of_finrank_pos (by rw [finrank_quotient]; exact Module.finrank_pos)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
instance : Nontrivial (B E ⧸ I E) :=
  Module.nontrivial_of_finrank_pos (R := 𝒪[K] ⧸ 𝓂[K])
    (by rw [finrank_quotient]; exact Module.finrank_pos)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
instance : Finite (B E ⧸ I E) := Module.finite_of_finite (𝒪[K] ⧸ 𝓂[K])

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
omit [IsUniformAddGroup K] in
theorem I_ne_top : I E ≠ ⊤ := Ideal.Quotient.zero_ne_one_iff.1 zero_ne_one

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason: the two filtrations are compared inside the `integralClosure` subtype.
/-- `B` is complete for the `𝓂`-adic topology: Hausdorff by Krull's intersection theorem, and
precomplete coordinatewise in an `𝒪[K]`-basis. -/
theorem isAdicComplete_I : IsAdicComplete (I E) (B E) where
  toIsHausdorff := IsHausdorff.of_isDomain _ (I_ne_top E)
  toIsPrecomplete :=
    (IsPrecomplete.map_algebraMap_iff (R := 𝒪[K]) (S := B E) (M := B E)).2
      (PadicFields.AdicComplete.isPrecomplete_of_basis _ (Module.Free.chooseBasis 𝒪[K] (B E)))

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
theorem isLocalRing_quotient : IsLocalRing (B E ⧸ I E) :=
  have : IsArtinianRing (B E ⧸ I E) := isArtinian_of_finite
  have := isAdicComplete_I E
  PadicFields.AdicComplete.isLocalRing_of_isIdempotentElem (S := B E ⧸ I E) fun _ =>
    PadicFields.AdicComplete.eq_zero_or_eq_one_of_isIdempotentElem (I E)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- The ring of integers of a finite extension of a local field is local. -/
instance : IsLocalRing (B E) :=
  have := isAdicComplete_I E
  have := isLocalRing_quotient E
  PadicFields.AdicComplete.isLocalRing_of_quotient (I E)

/-- `maximalIdealAbove E` is the maximal ideal of the local Dedekind domain `B`. -/
theorem maximalIdealAbove_eq : maximalIdealAbove E = IsLocalRing.maximalIdeal (B E) := by
  change (I E).radical = _
  refine le_antisymm ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical_le_iff.2
    (IsLocalRing.le_maximalIdeal (I_ne_top E))) ?_
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun J ⟨hIJ, hJ⟩ =>
    (IsLocalRing.eq_maximalIdeal (hJ.isMaximal_of_ne_bot (ne_bot_of_le_ne_bot (I_ne_bot E) hIJ))).ge

/-- **The degree formula.** `M` is the only prime of `B` above `𝓂`, so Mathlib's
`∑ e(Q) f(Q) = rank_A B` reads `e(E/K) f(E/K) = [E : K]`. -/
theorem ramificationIdx_mul_inertiaDeg :
    ramificationIdx E * (maximalIdealAbove E).inertiaDeg 𝒪[K] = Module.finrank K E := by
  have : FaithfulSMul 𝒪[K] (B E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_injective E)
  have hset := IsLocalRing.primesOver_eq (A := B E) (p := 𝓂[K])
    (IsDiscreteValuationRing.not_a_field _)
  have : Fintype (𝓂[K].primesOver (B E)) := by rw [hset]; infer_instance
  have hm : IsLocalRing.maximalIdeal (B E) ∈ 𝓂[K].primesOver (B E) := by
    rw [hset]; exact Set.mem_singleton _
  have h := Ideal.sum_ramification_inertia_eq_finrank 𝓂[K] (B E)
  rw [Fintype.sum_eq_single ⟨_, hm⟩ fun q hq => absurd (Subtype.ext (by simpa [hset] using q.2)) hq,
    IsIntegralClosure.rank 𝒪[K] K E (B E)] at h
  have : (IsLocalRing.maximalIdeal (B E)).LiesOver 𝓂[K] := hm.2
  rw [MassFormula.ramificationIdx, maximalIdealAbove_eq,
    Ideal.ramificationIdx'_eq_ramificationIdx' _ _ (I_ne_bot E)]
  exact h

theorem ramificationIdx_pos : 0 < ramificationIdx E :=
  Nat.pos_of_ne_zero fun h => Module.finrank_pos.ne'
    (by rw [← ramificationIdx_mul_inertiaDeg E, h, zero_mul])

theorem inertiaDeg_pos : 0 < (maximalIdealAbove E).inertiaDeg 𝒪[K] :=
  Nat.pos_of_ne_zero fun h => Module.finrank_pos.ne'
    (by rw [← ramificationIdx_mul_inertiaDeg E, h, mul_zero])

instance isMaximal_maximalIdealAbove : (maximalIdealAbove E).IsMaximal := by
  rw [maximalIdealAbove_eq]
  exact IsLocalRing.maximalIdeal.isMaximal _

instance liesOver_maximalIdealAbove : (maximalIdealAbove E).LiesOver 𝓂[K] :=
  ⟨(IsLocalRing.maximalIdeal.isMaximal _).eq_of_le
    (Ideal.comap_ne_top _ (isMaximal_maximalIdealAbove E).ne_top)
    (Ideal.le_comap_map.trans (Ideal.comap_mono (I_le_maximalIdealAbove E)))⟩

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ M`, a quotient of an `integralClosure` subtype, is expensive.
/-- The residue field of `E` has dimension `f(E/K)` over that of `K`. -/
theorem finrank_quotient_maximalIdealAbove :
    Module.finrank (𝒪[K] ⧸ 𝓂[K]) (B E ⧸ maximalIdealAbove E) =
      (maximalIdealAbove E).inertiaDeg 𝒪[K] :=
  (Ideal.inertiaDeg_eq_of_isMaximal _ _).symm

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ M`, a quotient of an `integralClosure` subtype, is expensive.
instance : Module.Finite (𝒪[K] ⧸ 𝓂[K]) (B E ⧸ maximalIdealAbove E) :=
  Module.finite_of_finrank_pos (by rw [finrank_quotient_maximalIdealAbove]; exact inertiaDeg_pos E)

/-- A finite extension is totally ramified exactly when its residue degree is `1`. -/
theorem isTotallyRamified_iff_inertiaDeg_eq_one :
    IsTotallyRamified E ↔ (maximalIdealAbove E).inertiaDeg 𝒪[K] = 1 := by
  have h := ramificationIdx_mul_inertiaDeg E
  constructor
  · intro he
    rw [IsTotallyRamified] at he
    rw [he] at h
    exact (mul_eq_left₀ Module.finrank_pos.ne').1 h
  · intro hf
    rw [hf, mul_one] at h
    exact h

end Finite

end GeneralMassFormula

end
