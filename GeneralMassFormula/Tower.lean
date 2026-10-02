import GeneralMassFormula.Unramified

/-!
# The tower `K ⊆ K_f ⊆ E`

Step G2e of the general mass formula. Let `K` be a nonarchimedean local field and `K ⊆ L ⊆ E`
finite extensions, each carrying a local-field structure extending that of `K`.

* **Compatibility.** The structure of `E` also extends that of `L`
  (`valuativeExtension_of_isScalarTower`): both the valuation of `E` restricted to `L` and the
  valuation of `L` restrict to the valuation class of `K`, so they are equivalent by the
  uniqueness of G2d. The rings of integers then form
  a tower `𝒪[K] → 𝒪[L] → 𝒪[E]` (`isScalarTower_integer`) in which `𝓂[E]` lies over `𝓂[L]`
  (`liesOver_maximalIdeal_integer`), and residue degrees multiply
  (`inertiaDeg_maximalIdeal_tower`, Mathlib's `Ideal.inertiaDeg_tower`).
* **Subextensions.** For subextensions `L ≤ E` of the separable closure, with `E` an `L`-algebra
  through the inclusion (`inclusionAlgebra`), the relative residue degree `relInertiaDeg h` of
  `E` over `L` satisfies `f(E/K) = f(L/K) · relInertiaDeg h` (`inertiaDeg_eq_mul_relInertiaDeg`).
* **The unramified base.** For `L = K_f`: `f(E/K) = f · f(E/K_f)`, so `E` has residue degree `f`
  exactly when `E` is totally ramified over `K_f` (`inertiaDeg_eq_iff_relInertiaDeg_eq_one`),
  and then `[E : K_f] = e(E/K)` (`finrank_eq_ramificationIdx`).
-/

noncomputable section

open ValuativeRel MassFormula IsLocalRing

namespace GeneralMassFormula

/-! ### Compatible structures in a tower -/

section ValuativeTower

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable {L E : Type*} [Field L] [Field E] [Algebra K L] [Algebra K E] [Algebra L E]
  [IsScalarTower K L E] [Module.Finite K L] [ValuativeRel L] [ValuativeExtension K L]
  [ValuativeRel E] [ValuativeExtension K E]

include K in
/-- In a tower `K ⊆ L ⊆ E` of valuative extensions of a local field, the valuative relation of
`E` extends that of `L`: both restrict to the valuation class of `K` on `L`, so they agree by
uniqueness. -/
theorem valuativeExtension_of_isScalarTower : ValuativeExtension L E := by
  have hw : (((valuation E).comap (algebraMap L E)).comap (algebraMap K L)).IsEquiv
      (valuation K) := by
    rw [← Valuation.comap_comp, ← IsScalarTower.algebraMap_eq]
    exact isEquiv_comap K E
  have h := valuation_isEquiv (K := K) (M := L) hw (isEquiv_comap K L)
  exact ⟨fun a b => ((valuation E).vle_iff_le).trans ((h a b).trans (valuation L).vle_iff_le.symm)⟩

variable [ValuativeExtension L E]

/-- The rings of integers of a tower of valuative extensions form a tower. -/
instance isScalarTower_integer : IsScalarTower 𝒪[K] 𝒪[L] 𝒪[E] :=
  IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply K L E x)

variable [UniformSpace L] [IsNonarchimedeanLocalField L] [UniformSpace E]
  [IsNonarchimedeanLocalField E]

instance liesOver_maximalIdeal_integer : 𝓂[E].LiesOver 𝓂[L] :=
  ⟨(IsLocalRing.maximalIdeal_comap (algebraMap 𝒪[L] 𝒪[E])).symm⟩

omit [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] [Module.Finite K L] in
/-- Residue degrees multiply in the tower `K ⊆ L ⊆ E`. -/
theorem inertiaDeg_maximalIdeal_tower :
    𝓂[E].inertiaDeg 𝒪[K] = 𝓂[L].inertiaDeg 𝒪[K] * 𝓂[E].inertiaDeg 𝒪[L] :=
  Ideal.inertiaDeg_tower 𝓂[L] 𝓂[E]

end ValuativeTower

/-! ### Subextensions of the separable closure -/

section IntermediateField

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable {L E : IntermediateField K (SeparableClosure K)}

/-- The algebra structure of `E` over `L` given by an inclusion `L ≤ E`. -/
abbrev inclusionAlgebra (h : L ≤ E) : Algebra L E :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

omit [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K] in
theorem isScalarTower_inclusion (h : L ≤ E) :
    letI := inclusionAlgebra h
    IsScalarTower K L E :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion h).commutes x).symm

variable [FiniteDimensional K L] [ValuativeRel L] [UniformSpace L]
  [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
variable [FiniteDimensional K E] [ValuativeRel E] [UniformSpace E]
  [IsNonarchimedeanLocalField E] [ValuativeExtension K E]

set_option synthInstance.maxHeartbeats 400000 in
-- The `𝒪[L]`-algebra structure on `𝒪[E]` goes through `ValuativeExtension L E`; the search is
-- expensive in this context.
/-- The residue degree of `E` over `L`, for `L ≤ E` with compatible local-field structures:
`𝓂[E].inertiaDeg 𝒪[L]`, the structure of `E` over `L` being the one of the inclusion. -/
def relInertiaDeg (h : L ≤ E) : ℕ :=
  letI := inclusionAlgebra h
  haveI := isScalarTower_inclusion h
  haveI := valuativeExtension_of_isScalarTower (K := K) (L := L) (E := E)
  𝓂[E].inertiaDeg 𝒪[L]

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- `f(E/K) = f(L/K) · f(E/L)` for subextensions `L ≤ E`. -/
theorem inertiaDeg_eq_mul_relInertiaDeg (h : L ≤ E) :
    (maximalIdealAbove E).inertiaDeg 𝒪[K] =
      (maximalIdealAbove L).inertiaDeg 𝒪[K] * relInertiaDeg h := by
  let _ := inclusionAlgebra h
  have := isScalarTower_inclusion h
  have := valuativeExtension_of_isScalarTower (K := K) (L := L) (E := E)
  rw [← inertiaDeg_maximalIdeal E, ← inertiaDeg_maximalIdeal L]
  exact inertiaDeg_maximalIdeal_tower

end IntermediateField

/-! ### Over the unramified base `K_f` -/

section Unramified

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (f : ℕ) [NeZero f] [ValuativeRel (unramifiedField K f)]
  [UniformSpace (unramifiedField K f)] [IsNonarchimedeanLocalField (unramifiedField K f)]
  [ValuativeExtension K (unramifiedField K f)]
variable (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [ValuativeRel E]
  [UniformSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension K E]

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- `f(E/K) = f · f(E/K_f)` when `K_f ≤ E`. -/
theorem inertiaDeg_eq_mul_relInertiaDeg_unramified (h : unramifiedField K f ≤ E) :
    (maximalIdealAbove E).inertiaDeg 𝒪[K] = f * relInertiaDeg h := by
  rw [inertiaDeg_eq_mul_relInertiaDeg h, inertiaDeg_unramifiedField]

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- **The partition.** A subextension containing `K_f` has residue degree `f` exactly when it is
totally ramified over `K_f`. -/
theorem inertiaDeg_eq_iff_relInertiaDeg_eq_one (h : unramifiedField K f ≤ E) :
    (maximalIdealAbove E).inertiaDeg 𝒪[K] = f ↔ relInertiaDeg h = 1 := by
  rw [inertiaDeg_eq_mul_relInertiaDeg_unramified f E h]
  exact mul_eq_left₀ (NeZero.ne f)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason.
omit [ValuativeRel (unramifiedField K f)] [UniformSpace (unramifiedField K f)]
  [IsNonarchimedeanLocalField (unramifiedField K f)] [ValuativeExtension K (unramifiedField K f)]
  [ValuativeRel E] [UniformSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension K E] in
/-- A subextension of residue degree `f` has degree `e(E/K)` over `K_f`. -/
theorem finrank_eq_ramificationIdx (h : unramifiedField K f ≤ E)
    (hE : (maximalIdealAbove E).inertiaDeg 𝒪[K] = f) :
    letI := inclusionAlgebra h
    Module.finrank (unramifiedField K f) E = ramificationIdx E := by
  let _ := inclusionAlgebra h
  have := isScalarTower_inclusion h
  have h1 := Module.finrank_mul_finrank K (unramifiedField K f) E
  rw [finrank_unramifiedField, ← ramificationIdx_mul_inertiaDeg E, hE] at h1
  exact mul_left_cancel₀ (NeZero.ne f) (h1.trans (mul_comm _ _))

end Unramified

end GeneralMassFormula

end
