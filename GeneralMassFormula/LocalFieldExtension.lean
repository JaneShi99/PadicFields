import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuativeRel

/-!
# Finite extensions of a nonarchimedean local field are local fields

Step G2a of the general mass formula (the feasibility spike). Let `K` be a nonarchimedean local
field and `M` a field that is a finite-dimensional `K`-algebra, with no topology or valuative
relation assumed on `M`. The valuation of `K` is of rank one, so it defines a complete ultrametric
nontrivially normed field structure on `K` whose uniform structure is the given one
(`nontriviallyNormedField`, Mathlib's `Valued.toNormedField`). Mathlib's spectral norm of `M / K`
is then a multiplicative ultrametric norm on `M` extending that of `K`
(`extNormedField`, `extNormedField_norm_algebraMap`), and `M` is complete for it
(`ext_completeSpace`). The valuative relation of this norm (`extValuativeRel`) extends that of
`K` (`ext_valuativeExtension`), the norm topology is its valuative topology
(`ext_isValuativeTopology`), and `M` is locally compact because it is a finite-dimensional normed
space over the locally compact field `K` (`FiniteDimensional.proper`). Hence
`ext_isNonarchimedeanLocalField`: `M` is a nonarchimedean local field.

All structures are named definitions rather than global instances, to be installed locally with
`letI`, so that a field already carrying a topology acquires no diamond. The proof of concept for
the mass formula is `isNonarchimedeanLocalField_intermediateField`: every finite subextension of
the separable closure of a local field is a local field in this way — in particular the unramified
subfield `K_f` over which Serre's formula will be applied.

This is an adaptation of `TauCeti/NumberTheory/LocalField/FiniteExtension/Basic.lean` from the
Tau Ceti project (Copyright 2026 The Tau Ceti contributors, Apache License 2.0), with the
normalized absolute value of that file replaced by Mathlib's `Valued.toNormedField`.
-/

noncomputable section

open ValuativeRel

namespace GeneralMassFormula

section Base

variable (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]

/-- A rank-one structure on the valuation of a nonarchimedean local field (as in Mathlib's
`IsNonarchimedeanLocalField` file). -/
@[instance_reducible]
def rankOne : (Valued.v (R := K)).RankOne :=
  { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }

/-- The nontrivially normed field structure on a nonarchimedean local field defined by its
valuation; its uniform structure is the given one. -/
@[instance_reducible]
def nontriviallyNormedField : NontriviallyNormedField K :=
  letI := rankOne K
  Valued.toNontriviallyNormedField K (ValueGroupWithZero K)

/-- The normed field structure underlying `nontriviallyNormedField K`. -/
@[instance_reducible]
def normedField : NormedField K := (nontriviallyNormedField K).toNormedField

theorem normedField_norm_le_iff (x y : K) :
    letI := normedField K
    ‖x‖ ≤ ‖y‖ ↔ valuation K x ≤ valuation K y :=
  letI := rankOne K
  Valued.toNormedField.norm_le_iff

theorem normedField_norm_le_one_iff (x : K) :
    letI := normedField K
    ‖x‖ ≤ 1 ↔ valuation K x ≤ 1 :=
  letI := rankOne K
  Valued.toNormedField.norm_le_one_iff

theorem normedField_norm_lt_one_iff (x : K) :
    letI := normedField K
    ‖x‖ < 1 ↔ valuation K x < 1 :=
  letI := rankOne K
  Valued.toNormedField.norm_lt_one_iff

/-- The norm of `normedField K` is ultrametric. -/
theorem isUltrametricDist :
    letI := normedField K
    IsUltrametricDist K :=
  letI := rankOne K
  letI := normedField K
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y =>
    Valuation.norm_add_le _ x y

/-- A nonarchimedean local field is complete for `normedField K`: the uniform structure of
`normedField K` is the given one. -/
theorem completeSpace :
    letI := normedField K
    CompleteSpace K :=
  (inferInstance : CompleteSpace K)

set_option linter.unusedSectionVars false in
-- The topology of `normedField K` reduces to the given one, so the elaborated statement no longer
-- mentions `IsUniformAddGroup K`, which is nevertheless needed to form `normedField K`.
/-- A nonarchimedean local field is locally compact for `normedField K`: the topology of
`normedField K` is the given one. -/
theorem locallyCompactSpace :
    letI := normedField K
    LocallyCompactSpace K :=
  (inferInstance : LocallyCompactSpace K)

end Base

section Extension

variable (K : Type*) [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (M : Type*) [Field M] [Algebra K M] [Module.Finite K M]

/-- The normed field structure on a finite extension `M` of a nonarchimedean local field `K`
given by the spectral norm of `M / K`. -/
@[instance_reducible]
def extNormedField : NormedField M :=
  letI := nontriviallyNormedField K
  haveI := isUltrametricDist K
  haveI := completeSpace K
  spectralNorm.normedField K M

/-- The uniform structure of the spectral norm on `M`. -/
@[instance_reducible]
def extUniformSpace : UniformSpace M := (extNormedField K M).toUniformSpace

/-- The topology of the spectral norm on `M`. -/
@[instance_reducible]
def extTopology : TopologicalSpace M := (extUniformSpace K M).toTopologicalSpace

/-- The spectral norm extends the norm of `K`. -/
theorem extNormedField_norm_algebraMap (x : K) :
    letI := extNormedField K M
    letI := normedField K
    ‖algebraMap K M x‖ = ‖x‖ :=
  letI := nontriviallyNormedField K
  spectralNorm_extends x

/-- The spectral norm is ultrametric. -/
theorem ext_isUltrametricDist :
    letI := extNormedField K M
    IsUltrametricDist M :=
  letI := nontriviallyNormedField K
  haveI := isUltrametricDist K
  haveI := completeSpace K
  letI := extNormedField K M
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm

/-- A finite extension of a nonarchimedean local field is complete for the spectral norm. -/
theorem ext_completeSpace :
    letI := extUniformSpace K M
    CompleteSpace M :=
  letI := nontriviallyNormedField K
  haveI := isUltrametricDist K
  haveI := completeSpace K
  spectralNorm.completeSpace K M

theorem ext_isUniformAddGroup :
    letI := extUniformSpace K M
    IsUniformAddGroup M :=
  letI := extNormedField K M
  inferInstance

/-- The valuative relation on `M` defined by the spectral norm: `x ≤ᵥ y` when `‖x‖ ≤ ‖y‖`. -/
@[instance_reducible]
def extValuativeRel : ValuativeRel M :=
  letI := extNormedField K M
  haveI := ext_isUltrametricDist K M
  ValuativeRel.ofValuation (NormedField.valuation (K := M))

theorem extValuativeRel_vle_iff (x y : M) :
    letI := extValuativeRel K M
    letI := extNormedField K M
    x ≤ᵥ y ↔ ‖x‖ ≤ ‖y‖ :=
  NNReal.coe_le_coe

/-- The valuative relation of the spectral norm extends that of `K`. -/
theorem ext_valuativeExtension :
    letI := extValuativeRel K M
    ValuativeExtension K M := by
  let _ := extValuativeRel K M
  let _ := extNormedField K M
  let _ := normedField K
  refine ⟨fun a b => ?_⟩
  rw [extValuativeRel_vle_iff, extNormedField_norm_algebraMap, extNormedField_norm_algebraMap,
    normedField_norm_le_iff, (valuation K).vle_iff_le]

/-- The topology of the spectral norm is the valuative topology of `extValuativeRel K M`. -/
theorem ext_isValuativeTopology :
    @IsValuativeTopology M _ (extValuativeRel K M) (extTopology K M) := by
  let _ := extNormedField K M
  let _ := extValuativeRel K M
  have := ext_isUltrametricDist K M
  have := Valuation.Compatible.ofValuation (NormedField.valuation (K := M))
  exact IsValuativeTopology.of_mem_nhds_zero_iff_vle NormedField.valuation
    fun {s} => NormedField.toValued.is_topological_valuation s

/-- The valuation of `M` is nontrivial: an element of `K` of valuation strictly between `0` and
`1` keeps its norm in `M`. -/
theorem ext_isNontrivial :
    letI := extValuativeRel K M
    IsNontrivial M := by
  let _ := extNormedField K M
  let _ := extValuativeRel K M
  let _ := normedField K
  have := ext_isUltrametricDist K M
  have := Valuation.Compatible.ofValuation (NormedField.valuation (K := M))
  refine (isNontrivial_iff_isNontrivial NormedField.valuation).2 ?_
  obtain ⟨y, hy0, hy1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  refine ⟨⟨algebraMap K M y, by simpa using hy0, fun h => ?_⟩⟩
  have h' : ‖algebraMap K M y‖ = 1 := by simpa using congrArg NNReal.toReal h
  rw [extNormedField_norm_algebraMap] at h'
  exact ((normedField_norm_lt_one_iff K y).2 hy1).ne h'

/-- **Finite extensions of local fields are local fields.** A finite extension `M` of a
nonarchimedean local field `K`, with the topology and valuative relation of the spectral norm, is
a nonarchimedean local field. -/
theorem ext_isNonarchimedeanLocalField :
    @IsNonarchimedeanLocalField M _ (extValuativeRel K M) (extTopology K M) := by
  let _ := extNormedField K M
  let _ := extValuativeRel K M
  let _ := nontriviallyNormedField K
  have := isUltrametricDist K
  have := completeSpace K
  have := locallyCompactSpace K
  have := ext_isValuativeTopology K M
  have := ext_isNontrivial K M
  let _ := spectralNorm.normedSpace K M
  have : ProperSpace M := FiniteDimensional.proper K M
  exact {}

end Extension

/-- **Proof of concept.** Every finite subextension of the separable closure of a nonarchimedean
local field is a nonarchimedean local field for the structures of the spectral norm. -/
theorem isNonarchimedeanLocalField_intermediateField (K : Type*) [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] :
    @IsNonarchimedeanLocalField L _ (extValuativeRel K L) (extTopology K L) :=
  ext_isNonarchimedeanLocalField K L

/-- The instance check for the running example: finite subextensions of the separable closure of
`ℚ₃`. -/
example (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])) [FiniteDimensional ℚ_[3] E] :
    @IsNonarchimedeanLocalField E _ (extValuativeRel ℚ_[3] E) (extTopology ℚ_[3] E) :=
  isNonarchimedeanLocalField_intermediateField ℚ_[3] E

end GeneralMassFormula

end
