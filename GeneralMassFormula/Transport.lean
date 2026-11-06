import GeneralMassFormula.DiscriminantScaling

/-!
# Transport of Serre's mass formula from `K_f` to the `(e, f)` partition over `K`

Step G4 of the general mass formula. Let `K` be a nonarchimedean local field, `f ≥ 1` and
`K_f = unramifiedField K f`.

* **Transport of the invariants along an isomorphism.** For a local field `L`, a finite separable
  extension `E'` with a compatible local-field structure and an `L`-isomorphism `ψ` of `E'` onto a
  subextension `M` of `SeparableClosure L`, the ring of integers of `E'` is carried onto
  `integers M` (`integerEquivOfAlgEquiv`), so MassFormula's invariants of `M` are those of `E'`:
  `d M = relD L E'` (`d_of_algEquiv`), the residue degree of `maximalIdealAbove M` is that of
  `𝓂[E']` (`inertiaDeg_maximalIdealAbove_of_algEquiv`), `w M = Nat.card (E' ≃ₐ[L] E')`
  (`w_of_algEquiv`).
* **The correspondence.** `SeparableClosure K` is a separable closure of `K_f`
  (`isSepClosure_unramifiedField`), hence `K_f`-isomorphic to `SeparableClosure K_f`
  (`sepClosureEquiv`). A subextension `E ⊇ K_f` of `SeparableClosure K` is transported to the
  subextension `transport f h` of `SeparableClosure K_f` (extension of scalars to `K_f`, then
  the image under `sepClosureEquiv`), `E` being `K_f`-isomorphic to it (`transportAlgEquiv`);
  `transportInv` is the inverse construction (`transportInv_transport`, `transport_transportInv`).
* **The invariants of the transport.** `f · [transport : K_f] = [E : K]` (`finrank_transport`),
  `d E = f · d (transport f h)` (`d_eq_mul_d_transport`, through G3b), the transport is totally
  ramified exactly when `f(E/K) = f` (`isTotallyRamified_transport_iff`, through G2e), and
  `w (transport f h) = Nat.card (E ≃ₐ[K_f] E)` (`w_transport`). Hence the transport is a
  bijection from the partition `partition K e f` (subextensions of degree `e f` and residue
  degree `f`) onto `sigma K_f e` (`partitionEquiv`).
* **The transported mass formula.** Serre's Theorem 1 over `K_f`, `∑ 1 / q_f^{c(M)} = e` over
  `sigma K_f e`, becomes **`tsum_partition : ∑ 1 / q^{d(E)} = e / q^{f (e − 1)}`** over
  `partition K e f`, using `q_f = q^f` (G2d) and `d E = f · d M` (`tsum_partition'` is the
  version with the spectral structure on `K_f` built in). This is the embedded-field form of the
  `(e, f)` mass formula over `K`; G5 regroups it into `K`-isomorphism classes.
-/

noncomputable section

open ValuativeRel MassFormula Module
open scoped ENNReal

namespace GeneralMassFormula

/-! ### The canonical instances of a separable closure, for a generic base field

Instance search on `SeparableClosure (unramifiedField K f)` and on its subextensions is
expensive and produces terms that differ from the generic ones: Mathlib's instances `Algebra S T`,
`Module S T`, `SMul S T` for `T : IntermediateField S E` (and `Module S X`, `SMul S X` for `S` an
intermediate field of `L`) ask for a structure on `E` (resp. `X`) over the ambient field
`L = SeparableClosure K` of `S = K_f`, which `SeparableClosure K_f` does not have, and the search
for one does not terminate in reasonable time. The canonical instances are therefore recorded
here for a generic field `L`, and registered for `L = K_f` in the section `Correspondence`, so
that the structures on `K_f` are found first and are the generic ones. -/

section GenericInstances

variable (L : Type*) [Field L]

/-- The field structure of `SeparableClosure L`, for a generic field `L`. -/
abbrev sepClosureField : Field (SeparableClosure L) := inferInstance

/-- The `L`-algebra structure of `SeparableClosure L`, for a generic field `L`. -/
abbrev sepClosureAlgebra : Algebra L (SeparableClosure L) := inferInstance

/-- The `L`-module structure of `SeparableClosure L`, for a generic field `L`. -/
abbrev sepClosureModule : Module L (SeparableClosure L) := inferInstance

variable (M : IntermediateField L (SeparableClosure L))

/-- The `L`-algebra structure of a subextension of `SeparableClosure L`, for a generic `L`. -/
abbrev subextAlgebra : Algebra L M := inferInstance

/-- The `L`-module structure of a subextension of `SeparableClosure L`, for a generic `L`. -/
abbrev subextModule : Module L M := inferInstance

/-- The `L`-action on a subextension of `SeparableClosure L`, for a generic `L`. -/
abbrev subextSMul : SMul L M := inferInstance

end GenericInstances

/-! ### Transport of the invariants along an isomorphism -/

section AlgEquivTransport

variable {L : Type*} [Field L] {E' : Type*} [Field E'] [Algebra L E']
variable {M : IntermediateField L (SeparableClosure L)}

theorem finrank_of_algEquiv (ψ : E' ≃ₐ[L] M) : finrank L M = finrank L E' :=
  ψ.toLinearEquiv.finrank_eq.symm

theorem natCard_algEquiv_of_algEquiv (ψ : E' ≃ₐ[L] M) :
    Nat.card (M ≃ₐ[L] M) = Nat.card (E' ≃ₐ[L] E') :=
  (Nat.card_congr (AlgEquiv.autCongr ψ).toEquiv).symm

/-- The number of automorphisms is invariant. -/
theorem w_of_algEquiv (ψ : E' ≃ₐ[L] M) : w M = Nat.card (E' ≃ₐ[L] E') :=
  natCard_algEquiv_of_algEquiv ψ

theorem finiteDimensional_of_algEquiv [Module.Finite L E'] (ψ : E' ≃ₐ[L] M) :
    FiniteDimensional L M :=
  Module.Finite.equiv ψ.toLinearEquiv

variable [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L] [IsNonarchimedeanLocalField L]
variable [Module.Finite L E'] [Algebra.IsSeparable L E'] [ValuativeRel E'] [ValuativeExtension L E']

/-- An `L`-isomorphism `E' ≃ M` carries the ring of integers of `E'` onto `integers M`. -/
def integerEquivOfAlgEquiv (ψ : E' ≃ₐ[L] M) : 𝒪[E'] ≃ₐ[𝒪[L]] B M :=
  (integerEquivIntegralClosure L E').trans
    ((AlgEquiv.subalgebraMap (ψ.restrictScalars 𝒪[L]) (integralClosure 𝒪[L] E')).trans
      (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv (ψ.restrictScalars 𝒪[L]))))

/-- MassFormula's discriminant valuation of `M` is the relative discriminant valuation of
`E'`. -/
theorem d_of_algEquiv (ψ : E' ≃ₐ[L] M) : d M = relD L E' := by
  have : FiniteDimensional L M := Module.Finite.equiv ψ.toLinearEquiv
  have hmap : ⇑((finBasis 𝒪[L] 𝒪[E']).map (integerEquivOfAlgEquiv ψ).toLinearEquiv) =
      ⇑(integerEquivOfAlgEquiv ψ) ∘ ⇑(finBasis 𝒪[L] 𝒪[E']) :=
    funext fun i => Basis.map_apply _ _ i
  rw [MassFormula.d, discIdeal_eq_span_discr M
    ((finBasis 𝒪[L] 𝒪[E']).map (integerEquivOfAlgEquiv ψ).toLinearEquiv),
    relD_eq L E' (finBasis 𝒪[L] 𝒪[E']), hmap, ← Algebra.discr_eq_discr_of_algEquiv]

omit [Algebra.IsSeparable L E'] in
/-- The residue degree of `maximalIdealAbove M` is that of `𝓂[E']`. -/
theorem inertiaDeg_maximalIdealAbove_of_algEquiv (ψ : E' ≃ₐ[L] M) :
    (maximalIdealAbove M).inertiaDeg 𝒪[L] = 𝓂[E'].inertiaDeg 𝒪[L] := by
  have : FiniteDimensional L M := Module.Finite.equiv ψ.toLinearEquiv
  have hmap : Ideal.map (integerEquivOfAlgEquiv ψ) 𝓂[E'] = IsLocalRing.maximalIdeal (B M) :=
    IsLocalRing.map_maximalIdeal_of_surjective (integerEquivOfAlgEquiv ψ : 𝒪[E'] →+* B M)
      (integerEquivOfAlgEquiv ψ).surjective
  rw [maximalIdealAbove_eq, ← hmap, PadicFields.Invariants.inertiaDeg_map]

end AlgEquivTransport

/-! ### The correspondence between the separable closures -/

section Correspondence

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (f : ℕ) [NeZero f]

/-! The canonical instances on `SeparableClosure K_f` and its subextensions (see the section
`GenericInstances`). -/

instance instFieldSeparableClosureUnramifiedField :
    Field (SeparableClosure (unramifiedField K f)) :=
  sepClosureField _

set_option maxHeartbeats 1000000 in
-- The two `CommSemiring` structures of `K_f` (projection of the field structure, subsemiring)
-- are identified once, here.
instance instAlgebraSeparableClosureUnramifiedField :
    Algebra (unramifiedField K f) (SeparableClosure (unramifiedField K f)) :=
  sepClosureAlgebra _

set_option maxHeartbeats 1000000 in
-- Same reason.
instance instModuleSeparableClosureUnramifiedField :
    Module (unramifiedField K f) (SeparableClosure (unramifiedField K f)) :=
  sepClosureModule _

set_option maxHeartbeats 1000000 in
-- Same reason.
instance instAlgebraUnramifiedFieldIntermediateField
    (M : IntermediateField (unramifiedField K f) (SeparableClosure (unramifiedField K f))) :
    Algebra (unramifiedField K f) M :=
  subextAlgebra _ M

set_option maxHeartbeats 1000000 in
-- Same reason.
instance instModuleUnramifiedFieldIntermediateField
    (M : IntermediateField (unramifiedField K f) (SeparableClosure (unramifiedField K f))) :
    Module (unramifiedField K f) M :=
  subextModule _ M

instance instSMulUnramifiedFieldIntermediateField
    (M : IntermediateField (unramifiedField K f) (SeparableClosure (unramifiedField K f))) :
    SMul (unramifiedField K f) M :=
  subextSMul _ M

/-- The separable closure of `K` is a separable closure of `K_f`. -/
instance isSepClosure_unramifiedField :
    IsSepClosure (unramifiedField K f) (SeparableClosure K) :=
  ⟨inferInstance, inferInstance⟩

variable (K) in
/-- A chosen `K_f`-isomorphism from the separable closure of `K` onto that of `K_f`. -/
def sepClosureEquiv :
    SeparableClosure K ≃ₐ[unramifiedField K f] SeparableClosure (unramifiedField K f) :=
  IsSepClosure.equiv (unramifiedField K f) (SeparableClosure K)
    (SeparableClosure (unramifiedField K f))

variable {E : IntermediateField K (SeparableClosure K)}

/-- The transport of a subextension `E ⊇ K_f` to a subextension of `SeparableClosure K_f`:
`E` viewed over `K_f`, then carried along `sepClosureEquiv`. -/
def transport (h : unramifiedField K f ≤ E) :
    IntermediateField (unramifiedField K f) (SeparableClosure (unramifiedField K f)) :=
  (IntermediateField.extendScalars h).map (sepClosureEquiv K f).toAlgHom

/-- The inverse construction: a subextension of `SeparableClosure K_f` carried back along
`sepClosureEquiv`, then viewed over `K`. -/
def transportInv
    (M : IntermediateField (unramifiedField K f) (SeparableClosure (unramifiedField K f))) :
    IntermediateField K (SeparableClosure K) :=
  (M.map (sepClosureEquiv K f).symm.toAlgHom).restrictScalars K

omit [IsUniformAddGroup K] in
theorem unramifiedField_le_transportInv
    (M : IntermediateField (unramifiedField K f) (SeparableClosure (unramifiedField K f))) :
    unramifiedField K f ≤ transportInv f M := fun x hx =>
  (IntermediateField.mem_map _).2 ⟨algebraMap (unramifiedField K f) _ ⟨x, hx⟩, M.algebraMap_mem _,
    (sepClosureEquiv K f).symm.commutes ⟨x, hx⟩⟩

omit [IsUniformAddGroup K] in
theorem transportInv_transport (h : unramifiedField K f ≤ E) :
    transportInv f (transport f h) = E := by
  unfold transportInv transport
  rw [IntermediateField.map_map, AlgEquiv.symm_comp, IntermediateField.map_id,
    IntermediateField.extendScalars_restrictScalars]

omit [IsUniformAddGroup K] in
theorem transport_transportInv
    (M : IntermediateField (unramifiedField K f) (SeparableClosure (unramifiedField K f))) :
    transport f (unramifiedField_le_transportInv f M) = M := by
  have : IntermediateField.extendScalars (unramifiedField_le_transportInv f M) =
      M.map (sepClosureEquiv K f).symm.toAlgHom := SetLike.coe_injective rfl
  rw [transport, this, IntermediateField.map_map, AlgEquiv.comp_symm, IntermediateField.map_id]

/-- `E`, with the `K_f`-structure of the inclusion, is `E` viewed over `K_f`. -/
def extendScalarsEquiv (h : unramifiedField K f ≤ E) :
    letI := inclusionAlgebra h
    E ≃ₐ[unramifiedField K f] IntermediateField.extendScalars h :=
  letI := inclusionAlgebra h
  { toFun := fun x => ⟨x.1, x.2⟩
    invFun := fun x => ⟨x.1, x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

/-- `E` is `K_f`-isomorphic to its transport. -/
def transportAlgEquiv (h : unramifiedField K f ≤ E) :
    letI := inclusionAlgebra h
    E ≃ₐ[unramifiedField K f] transport f h :=
  letI := inclusionAlgebra h
  (extendScalarsEquiv f h).trans
    (IntermediateField.intermediateFieldMap (sepClosureEquiv K f)
      (IntermediateField.extendScalars h))

end Correspondence

/-! ### The invariants of the transport -/

section Invariants

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]
variable (f : ℕ) [NeZero f]
variable (E : IntermediateField K (SeparableClosure K))

set_option synthInstance.maxHeartbeats 400000 in
-- The `K_f`-structures on `E` go through the inclusion; the search is expensive (as in
-- `Tower.lean`).
set_option maxHeartbeats 1000000 in
-- Same reason, and the identification of the generic and the concrete structures on `K_f`.
omit [IsUniformAddGroup K] in
/-- `f · [transport : K_f] = [E : K]`. -/
theorem finrank_transport (h : unramifiedField K f ≤ E) :
    f * finrank (unramifiedField K f) (transport f h) = finrank K E := by
  let _ := inclusionAlgebra h
  have := isScalarTower_inclusion h
  have h1 := finrank_mul_finrank K (unramifiedField K f) E
  rw [finrank_unramifiedField] at h1
  exact (congrArg (f * ·) (finrank_of_algEquiv (transportAlgEquiv f h))).trans h1

set_option maxHeartbeats 1000000 in
-- The identification of the generic and the concrete structures on `K_f` is expensive.
omit [IsUniformAddGroup K] in
/-- The automorphisms of the transport are the `K_f`-automorphisms of `E`. -/
theorem w_transport (h : unramifiedField K f ≤ E) :
    letI := inclusionAlgebra h
    w (transport f h) = Nat.card (E ≃ₐ[unramifiedField K f] E) :=
  letI := inclusionAlgebra h
  w_of_algEquiv (transportAlgEquiv f h)

variable [ValuativeRel (unramifiedField K f)] [UniformSpace (unramifiedField K f)]
  [IsUniformAddGroup (unramifiedField K f)] [IsNonarchimedeanLocalField (unramifiedField K f)]
  [ValuativeExtension K (unramifiedField K f)]

variable [FiniteDimensional K E] [ValuativeRel E] [UniformSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension K E]

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason.
omit [UniformSpace E] [IsNonarchimedeanLocalField E] in
/-- The discriminant valuation of the transport is the relative one of `E` over `K_f`. -/
theorem d_transport (h : unramifiedField K f ≤ E) :
    d (transport f h) = relDUnramified f E h := by
  let _ := inclusionAlgebra h
  have := isScalarTower_inclusion h
  have := valuativeExtension_of_isScalarTower (K := K) (L := unramifiedField K f) (E := E)
  have := Module.Finite.of_restrictScalars_finite K (unramifiedField K f) E
  have := Algebra.isSeparable_tower_top_of_isSeparable K (unramifiedField K f) E
  exact d_of_algEquiv (transportAlgEquiv f h)

set_option maxHeartbeats 1000000 in
-- Same reason.
omit [UniformSpace E] [IsNonarchimedeanLocalField E] in
/-- `d(E/K) = f · d(transport)`. -/
theorem d_eq_mul_d_transport (h : unramifiedField K f ≤ E) : d E = f * d (transport f h) := by
  rw [d_eq_mul_relDUnramified f E h, d_transport]

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- The residue degree of the transport over `K_f` is the relative residue degree of `E`. -/
theorem inertiaDeg_transport (h : unramifiedField K f ≤ E) :
    (maximalIdealAbove (transport f h)).inertiaDeg 𝒪[unramifiedField K f] = relInertiaDeg h := by
  let _ := inclusionAlgebra h
  have := isScalarTower_inclusion h
  have := valuativeExtension_of_isScalarTower (K := K) (L := unramifiedField K f) (E := E)
  have := Module.Finite.of_restrictScalars_finite K (unramifiedField K f) E
  exact inertiaDeg_maximalIdealAbove_of_algEquiv (transportAlgEquiv f h)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- The transport is totally ramified over `K_f` exactly when `f(E/K) = f`. -/
theorem isTotallyRamified_transport_iff (h : unramifiedField K f ≤ E) :
    IsTotallyRamified (transport f h) ↔ (maximalIdealAbove E).inertiaDeg 𝒪[K] = f := by
  have : FiniteDimensional (unramifiedField K f) (transport f h) :=
    letI := inclusionAlgebra h
    haveI := isScalarTower_inclusion h
    haveI := Module.Finite.of_restrictScalars_finite K (unramifiedField K f) E
    finiteDimensional_of_algEquiv (transportAlgEquiv f h)
  refine (isTotallyRamified_iff_inertiaDeg_eq_one (transport f h)).trans ?_
  refine (Iff.of_eq (congrArg (· = 1) (inertiaDeg_transport f E h))).trans ?_
  exact (inertiaDeg_eq_iff_relInertiaDeg_eq_one f E h).symm

end Invariants

/-! ### The partition and the transported mass formula -/

section Partition

variable {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The `(e, f)` partition: the subextensions of degree `e f` and residue degree `f`. -/
def partition (e f : ℕ) : Set (IntermediateField K (SeparableClosure K)) :=
  {E | finrank K E = e * f ∧ (maximalIdealAbove E).inertiaDeg 𝒪[K] = f}

variable {e f : ℕ} [NeZero f] {E : IntermediateField K (SeparableClosure K)}

omit [IsUniformAddGroup K] in
theorem finiteDimensional_of_mem_partition (he : 0 < e) (hE : E ∈ partition K e f) :
    FiniteDimensional K E :=
  Module.finite_of_finrank_pos (by rw [hE.1]; exact Nat.mul_pos he (NeZero.pos f))

/-- A member of the `(e, f)` partition contains `K_f`. -/
theorem unramifiedField_le_of_mem_partition (he : 0 < e) (hE : E ∈ partition K e f) :
    unramifiedField K f ≤ E :=
  have := finiteDimensional_of_mem_partition he hE
  unramifiedField_le K f E hE.2

variable (f) [ValuativeRel (unramifiedField K f)] [UniformSpace (unramifiedField K f)]
  [IsUniformAddGroup (unramifiedField K f)] [IsNonarchimedeanLocalField (unramifiedField K f)]
  [ValuativeExtension K (unramifiedField K f)]

/-- `d(E/K) = f · d(transport)`, for the spectral structure on `E`. -/
theorem d_eq_mul_d_transport' [FiniteDimensional K E] (h : unramifiedField K f ≤ E) :
    d E = f * d (transport f h) := by
  let _ := extValuativeRel K E
  let _ := extUniformSpace K E
  have := ext_isUniformAddGroup K E
  have := ext_isNonarchimedeanLocalField K E
  have := ext_valuativeExtension K E
  exact d_eq_mul_d_transport f E h

set_option maxHeartbeats 1000000 in
-- The identification of the generic and the concrete structures on `K_f` is expensive.
/-- The transport of `E ⊇ K_f` lies in `sigma K_f e` exactly when `E` lies in the `(e, f)`
partition. -/
theorem transport_mem_sigma_iff (he : 0 < e) (h : unramifiedField K f ≤ E) :
    transport f h ∈ sigma (unramifiedField K f) e ↔ E ∈ partition K e f := by
  constructor
  · rintro ⟨hfr, htr⟩
    have hdeg : finrank K E = e * f :=
      (finrank_transport f E h).symm.trans ((congrArg (f * ·) hfr).trans (mul_comm f e))
    have : FiniteDimensional K E :=
      Module.finite_of_finrank_pos (by rw [hdeg]; exact Nat.mul_pos he (NeZero.pos f))
    let _ := extValuativeRel K E
    let _ := extUniformSpace K E
    have := ext_isUniformAddGroup K E
    have := ext_isNonarchimedeanLocalField K E
    have := ext_valuativeExtension K E
    exact ⟨hdeg, (isTotallyRamified_transport_iff f E h).1 htr⟩
  · intro hE
    have := finiteDimensional_of_mem_partition he hE
    let _ := extValuativeRel K E
    let _ := extUniformSpace K E
    have := ext_isUniformAddGroup K E
    have := ext_isNonarchimedeanLocalField K E
    have := ext_valuativeExtension K E
    refine ⟨?_, (isTotallyRamified_transport_iff f E h).2 hE.2⟩
    have h1 := finrank_transport f E h
    rw [hE.1] at h1
    exact mul_left_cancel₀ (NeZero.ne f) (h1.trans (mul_comm _ _))

/-- **The `(e, f)` partition over `K` corresponds to `sigma K_f e`.** -/
def partitionEquiv (he : 0 < e) : ↥(partition K e f) ≃ ↥(sigma (unramifiedField K f) e) where
  toFun E := ⟨transport f (unramifiedField_le_of_mem_partition he E.2),
    (transport_mem_sigma_iff f he (unramifiedField_le_of_mem_partition he E.2)).2 E.2⟩
  invFun M := ⟨transportInv f M.1,
    (transport_mem_sigma_iff f he (unramifiedField_le_transportInv f M.1)).1
      (by rw [transport_transportInv]; exact M.2)⟩
  left_inv E := Subtype.ext (transportInv_transport f _)
  right_inv M := Subtype.ext (transport_transportInv f M.1)

set_option maxHeartbeats 1000000 in
-- Same reason.
/-- `d(E) = f (e − 1) + f c(M)` for the transport `M` of a member `E` of the partition: the
exponent of `q` in the transported mass formula. -/
theorem d_eq_add_mul_c_transport (he : 0 < e) (hE : E ∈ partition K e f) :
    d E = f * (e - 1) + f * c (transport f (unramifiedField_le_of_mem_partition he hE)) := by
  have := finiteDimensional_of_mem_partition he hE
  have hmem := (transport_mem_sigma_iff f he (unramifiedField_le_of_mem_partition he hE)).2 hE
  have hfr := (mem_sigma.1 hmem).1
  have hle := sub_one_le_d (K := unramifiedField K f) e he _ hmem
  rw [d_eq_mul_d_transport' f (unramifiedField_le_of_mem_partition he hE), MassFormula.c, hfr,
    ← Nat.mul_add]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
-- Same reason.
/-- The same, for the transport as a member of `sigma K_f e` through `partitionEquiv`. -/
theorem d_eq_add_mul_c_partitionEquiv (he : 0 < e) (E : partition K e f) :
    d E.1 = f * (e - 1) + f * c ((partitionEquiv f he) E).1 :=
  d_eq_add_mul_c_transport f he E.2

set_option maxHeartbeats 1000000 in
-- Same reason.
/-- **Serre's mass formula over `K_f`, transported to the `(e, f)` partition over `K`:**
`∑ 1 / q^{d(E)} = e / q^{f (e − 1)}` over the subextensions of degree `e f` and residue degree
`f`. -/
theorem tsum_partition (he : 0 < e) :
    ∑' E : partition K e f, 1 / (q K : ℝ≥0∞) ^ d E.1 =
      e / (q K : ℝ≥0∞) ^ (f * (e - 1)) := by
  have hq0 : (q K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (one_lt_q K)).ne'
  have hqtop : (q K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  -- Serre over `K_f`, reindexed by the partition
  have hS : ∑' E : partition K e f,
      1 / (q (unramifiedField K f) : ℝ≥0∞) ^ c ((partitionEquiv f he) E).1 = e :=
    (Equiv.tsum_eq (partitionEquiv f he)
      fun M : sigma (unramifiedField K f) e =>
        1 / (q (unramifiedField K f) : ℝ≥0∞) ^ c M.1).trans
      (tsum_one_div_q_pow_c (K := unramifiedField K f) e he)
  -- `q_f = q^f`
  have hqf : (q (unramifiedField K f) : ℝ≥0∞) = (q K : ℝ≥0∞) ^ f := by
    rw [q_eq_pow (unramifiedField K f), inertiaDeg_unramifiedField, Nat.cast_pow]
  -- termwise: `1 / q^{d E} = (q^{f (e - 1)})⁻¹ * (1 / q_f^{c M})`
  have hterm : ∀ E : partition K e f,
      1 / (q K : ℝ≥0∞) ^ d E.1 =
        ((q K : ℝ≥0∞) ^ (f * (e - 1)))⁻¹ *
          (1 / (q (unramifiedField K f) : ℝ≥0∞) ^ c ((partitionEquiv f he) E).1) := by
    intro E
    rw [d_eq_add_mul_c_partitionEquiv f he E, hqf, ← pow_mul, pow_add, one_div, one_div,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ hq0))
        (Or.inl (ENNReal.pow_ne_top_iff.2 (Or.inl hqtop)))]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, hS, div_eq_mul_inv, mul_comm]

omit [ValuativeRel (unramifiedField K f)] [UniformSpace (unramifiedField K f)]
  [IsUniformAddGroup (unramifiedField K f)] [IsNonarchimedeanLocalField (unramifiedField K f)]
  [ValuativeExtension K (unramifiedField K f)] in
/-- The transported mass formula, with the spectral local-field structure on `K_f` built in:
no hypothesis on `K_f` remains. -/
theorem tsum_partition' (he : 0 < e) :
    ∑' E : partition K e f, 1 / (q K : ℝ≥0∞) ^ d E.1 =
      e / (q K : ℝ≥0∞) ^ (f * (e - 1)) := by
  let _ := extValuativeRel K (unramifiedField K f)
  let _ := extUniformSpace K (unramifiedField K f)
  have := ext_isUniformAddGroup K (unramifiedField K f)
  have := ext_isNonarchimedeanLocalField K (unramifiedField K f)
  have := ext_valuativeExtension K (unramifiedField K f)
  exact tsum_partition f he

end Partition

end GeneralMassFormula

end
