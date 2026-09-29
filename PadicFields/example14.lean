import PadicFields.example13

/-!
# Uniqueness of the unramified quadratic extension of `ℚ₃`

Part 2, step 7a. Let `E` be a subfield of the separable closure of `ℚ₃` with `[E : ℚ₃] = 2` and
residue degree `f = 2`. Write `A = 𝒪[ℚ₃]` with maximal ideal `𝓂 = (3)`, `k = A ⧸ 𝓂 ≅ 𝔽₃`,
`B = MassFormula.integers E`, `I = 𝓂 B`, and `M = maximalIdealAbove E = √I`.

* `B` is free of rank `2` over `A`, so `B ⧸ I` has `k`-dimension `2` (`finrank_quotient`) and nine
  elements (`natCard_quotient`). The hypothesis `f = 2` makes `M` a nonzero prime, hence maximal,
  lying over `𝓂`, with `B ⧸ M` also of `k`-dimension `2`. The surjection `B ⧸ I → B ⧸ M` between
  finite sets of the same cardinality is injective, so `M = I` (`maximalIdealAbove_eq`) and `B ⧸ I`
  is the field with nine elements.
* `B` is `I`-adically complete (`isAdicComplete_I`): Hausdorff by Krull's intersection theorem in
  the Noetherian domain `B`, and precomplete because `A` is `𝓂`-adically complete and a finite
  `A`-basis of `B` makes coherent sequences and their limits coordinatewise
  (`isPrecomplete_of_basis`).
* In the field with nine elements `−1` is a square, and a square root of `−1` is a simple root of
  `X² + 1`; Hensel's lemma lifts it to `β ∈ B` with `β² + 1 = 0` (`exists_sq_add_one_eq_zero`).
* Then `β − 1` is a root of `X² + 2X + 2`, so evaluation gives a `ℚ₃`-algebra map from the field
  `U = ℚ₃[X]/(X² + 2X + 2)` to `E`, injective since `U` is a field and surjective by dimensions.
  Hence `E ≅ U ≅ U'` (`nonempty_algEquiv_U'`).
-/

noncomputable section

open Polynomial ValuativeRel MassFormula

namespace PadicFields.Example14

attribute [local instance] Ideal.Quotient.field

/-! ### General lemmas: precompleteness of finite free modules, ideals of equal finite index -/

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*} [Finite ι]

/-- Membership in `J • ⊤` reads coefficientwise in any basis. -/
theorem mem_smul_top_iff_of_basis (J : Ideal R) (b : Module.Basis ι R M) (z : M) :
    z ∈ (J • ⊤ : Submodule R M) ↔ ∀ i, b.repr z i ∈ J := by
  cases nonempty_fintype ι
  refine ⟨fun hz => Submodule.smul_induction_on hz (fun r hr m _ i => ?_) fun y₁ y₂ h₁ h₂ i => ?_,
    fun hz => ?_⟩
  · rw [← b.sum_repr z]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hz i) Submodule.mem_top
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  · rw [map_add, Finsupp.add_apply]
    exact J.add_mem (h₁ i) (h₂ i)

/-- `IsPrecomplete` passes from the base ring to any module with a finite basis: a coherent
sequence is coherent coefficientwise, each coefficient sequence has a limit, and the vector of
limits is the limit. -/
theorem isPrecomplete_of_basis (I : Ideal R) (b : Module.Basis ι R M) [hR : IsPrecomplete I R] :
    IsPrecomplete I M := by
  cases nonempty_fintype ι
  refine ⟨fun s hs => ?_⟩
  have hcoord : ∀ i, ∃ ℓ : R, ∀ j, b.repr (s j) i ≡ ℓ [SMOD (I ^ j • ⊤ : Submodule R R)] := by
    intro i
    refine hR.prec fun {m j} hmj => ?_
    have h := (mem_smul_top_iff_of_basis (I ^ m) b _).mp (SModEq.sub_mem.1 (hs hmj)) i
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Finsupp.sub_apply, ← map_sub]
  choose ℓ hℓ using hcoord
  refine ⟨∑ i, ℓ i • b i, fun j => ?_⟩
  rw [SModEq.sub_mem, mem_smul_top_iff_of_basis _ b]
  intro i
  have h := hℓ i j
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  rwa [map_sub, Finsupp.sub_apply, congrFun (b.repr_sum_self ℓ) i]

/-- An ideal `J ⊇ I` with `S ⧸ I` finite and `#(S ⧸ I) ≤ #(S ⧸ J)` is equal to `I`: the surjection
`S ⧸ I → S ⧸ J` is then injective. -/
theorem eq_of_le_of_natCard_quotient_le {S : Type*} [CommRing S] {I J : Ideal S} (h : I ≤ J)
    [Finite (S ⧸ I)] (hc : Nat.card (S ⧸ I) ≤ Nat.card (S ⧸ J)) : J = I := by
  refine le_antisymm (fun x hx => ?_) h
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  exact ((Ideal.Quotient.factor_surjective h).bijective_of_nat_card_le hc).1
    (by rw [map_zero, Ideal.Quotient.factor_mk, hx])

end General

/-! ### Hensel's lemma for `X² + 1` over a complete ring with residue field `𝔽₉` -/

section Hensel

variable {S : Type*} [CommRing S] (J : Ideal S) [J.IsMaximal] [IsAdicComplete J S]

/-- If `S` is `J`-adically complete with residue field of nine elements and characteristic `3`,
then `S` contains a square root of `−1`: `−1` is a square in `𝔽₉`, its square root is a simple root
of `X² + 1`, and Hensel's lemma lifts it. -/
theorem exists_sq_add_one_eq_zero_of_natCard [Finite (S ⧸ J)] (hcard : Nat.card (S ⧸ J) = 9)
    (h3 : Ideal.Quotient.mk J 3 = 0) : ∃ β : S, β ^ 2 + 1 = 0 := by
  have : Fintype (S ⧸ J) := Fintype.ofFinite _
  rw [map_ofNat] at h3
  -- a nonzero square root `i` of `−1` in `𝔽₉`, where `2 ≠ 0` since the characteristic is `3`
  obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := S ⧸ J)).2
    (by rw [← Nat.card_eq_fintype_card, hcard]; decide)
  have h2 : (2 : S ⧸ J) ≠ 0 := fun h => one_ne_zero (by linear_combination h3 - h)
  have hi0 : i ≠ 0 := fun h => by simp [h] at hi
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective i
  -- Hensel's lemma: `i` is a simple root of `X² + 1`
  obtain ⟨β, hβ, -⟩ := HenselianRing.is_henselian (I := J) (X ^ 2 + 1) (by monicity!) a₀
    (by rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [sq, ← hi])
    (by
      rw [derivative_add, derivative_X_sq, derivative_one, add_zero, eval_mul, eval_C, eval_X,
        map_mul, map_ofNat]
      exact (isUnit_iff_ne_zero (G₀ := S ⧸ J)).2 (mul_ne_zero h2 hi0))
  exact ⟨β, by simpa using hβ⟩

end Hensel

/-! ### The ring of integers of a finite extension of `ℚ₃` -/

instance : Finite (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]) := inferInstanceAs (Finite 𝓀[ℚ_[3]])

theorem natCard_residueField : Nat.card (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]) = 3 := Example8.q_eq

variable (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))

/-- The ring of integers of `E`. -/
abbrev B : Type := MassFormula.integers E

/-- The ideal `𝓂 B = 3 B`. -/
abbrev I : Ideal (B E) := Ideal.map (algebraMap 𝒪[ℚ_[3]] (B E)) 𝓂[ℚ_[3]]

instance : IsIntegralClosure (B E) 𝒪[ℚ_[3]] E :=
  inferInstanceAs (IsIntegralClosure (integralClosure 𝒪[ℚ_[3]] E) 𝒪[ℚ_[3]] E)

instance : Module.IsTorsionFree 𝒪[ℚ_[3]] E := .trans_faithfulSMul 𝒪[ℚ_[3]] ℚ_[3] E

theorem algebraMap_injective : Function.Injective (algebraMap 𝒪[ℚ_[3]] (B E)) :=
  Function.Injective.of_comp (f := algebraMap (B E) E) (by
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq 𝒪[ℚ_[3]] ℚ_[3] E]
    exact (algebraMap ℚ_[3] E).injective.comp (IsFractionRing.injective _ _))

theorem I_ne_bot : I E ≠ ⊥ := by
  rw [Ne, Ideal.map_eq_bot_iff_of_injective (algebraMap_injective E), Example2.maximalIdeal_eq,
    Ideal.span_singleton_eq_bot]
  exact (Example2.irreducible_p (p := 3)).ne_zero

theorem I_le_maximalIdealAbove : I E ≤ maximalIdealAbove E := Ideal.le_radical

theorem three_mem_I : (3 : B E) ∈ I E := by
  rw [← map_ofNat (algebraMap 𝒪[ℚ_[3]] (B E)) 3]
  exact Ideal.mem_map_of_mem _
    (by rw [Example2.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _)

section Finite

variable [FiniteDimensional ℚ_[3] E]

instance : Module.Finite 𝒪[ℚ_[3]] (B E) := IsIntegralClosure.finite 𝒪[ℚ_[3]] ℚ_[3] E (B E)

instance : Module.Free 𝒪[ℚ_[3]] (B E) := IsIntegralClosure.module_free 𝒪[ℚ_[3]] ℚ_[3] E (B E)

instance : IsDedekindDomain (B E) := integralClosure.isDedekindDomain 𝒪[ℚ_[3]] ℚ_[3] E

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ I`, a quotient of an `integralClosure` subtype, is expensive.
/-- `B ⧸ 3B` has the same dimension over the residue field as `E` over `ℚ₃`. -/
theorem finrank_quotient :
    Module.finrank (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]) (B E ⧸ I E) = Module.finrank ℚ_[3] E :=
  IsLocalRing.finrank_quotient_map.trans (IsIntegralClosure.rank 𝒪[ℚ_[3]] ℚ_[3] E (B E))

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason: the dimension bound unfolds inside the `integralClosure` subtype.
instance : Module.Finite (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]) (B E ⧸ I E) :=
  Module.finite_of_finrank_pos (by rw [finrank_quotient]; exact Module.finrank_pos)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
instance : Nontrivial (B E ⧸ I E) :=
  Module.nontrivial_of_finrank_pos (R := 𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]])
    (by rw [finrank_quotient]; exact Module.finrank_pos)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
instance : Finite (B E ⧸ I E) := Module.finite_of_finite (𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]])

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
theorem I_ne_top : I E ≠ ⊤ := Ideal.Quotient.zero_ne_one_iff.1 zero_ne_one

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason: the cardinality computation unfolds inside the `integralClosure` subtype.
/-- For a quadratic `E`, the ring `B ⧸ 3B` has nine elements. -/
theorem natCard_quotient (hE : Module.finrank ℚ_[3] E = 2) : Nat.card (B E ⧸ I E) = 3 ^ 2 := by
  rw [Module.natCard_eq_pow_finrank (K := 𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]), finrank_quotient, hE,
    natCard_residueField]

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 1000000 in
-- Same reason: the two filtrations are compared inside the `integralClosure` subtype.
/-- `B` is complete for the `3`-adic topology: Hausdorff by Krull's intersection theorem, and
precomplete coordinatewise in an `𝒪[ℚ₃]`-basis. -/
theorem isAdicComplete_I : IsAdicComplete (I E) (B E) where
  toIsHausdorff := IsHausdorff.of_isDomain _ (I_ne_top E)
  toIsPrecomplete :=
    (IsPrecomplete.map_algebraMap_iff (R := 𝒪[ℚ_[3]]) (S := B E) (M := B E)).2
      (isPrecomplete_of_basis _ (Module.Free.chooseBasis 𝒪[ℚ_[3]] (B E)))

/-! ### The maximal ideal is `3B` when `f = 2` -/

set_option synthInstance.maxHeartbeats 400000 in
-- `Ring.KrullDimLE 1 B` is found through the Dedekind instance on the `integralClosure` subtype.
/-- A nonzero residue degree makes `maximalIdealAbove E` a nonzero prime of the Dedekind domain
`B`, hence maximal. -/
theorem isMaximal_maximalIdealAbove (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] ≠ 0) :
    (maximalIdealAbove E).IsMaximal :=
  Ideal.IsPrime.isMaximal_of_ne_bot (by_contra fun h => hf (Ideal.inertiaDeg_of_not_isPrime _ _ h))
    fun h => I_ne_bot E (eq_bot_iff.2 ((I_le_maximalIdealAbove E).trans h.le))

theorem liesOver_maximalIdealAbove (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] ≠ 0) :
    (maximalIdealAbove E).LiesOver 𝓂[ℚ_[3]] :=
  ⟨(IsLocalRing.maximalIdeal.isMaximal _).eq_of_le
    (Ideal.comap_ne_top _ (isMaximal_maximalIdealAbove E hf).ne_top)
    (Ideal.le_comap_map.trans (Ideal.comap_mono (I_le_maximalIdealAbove E)))⟩

end Finite

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ I`, a quotient of an `integralClosure` subtype, is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason: the cardinality comparison unfolds inside the `integralClosure` subtype.
/-- For a quadratic `E` with residue degree `2`, the maximal ideal of `B` is `3B`: both `B ⧸ 3B`
and `B ⧸ M` have nine elements. -/
theorem maximalIdealAbove_eq (hE : Module.finrank ℚ_[3] E = 2)
    (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2) : maximalIdealAbove E = I E := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  have := isMaximal_maximalIdealAbove E (hf.trans_ne two_ne_zero)
  have := liesOver_maximalIdealAbove E (hf.trans_ne two_ne_zero)
  rw [Ideal.inertiaDeg_eq_of_isMaximal (p := 𝓂[ℚ_[3]])] at hf
  have := Module.finite_of_finrank_eq_succ hf
  refine eq_of_le_of_natCard_quotient_le (I_le_maximalIdealAbove E) ?_
  rw [natCard_quotient E hE, Module.natCard_eq_pow_finrank (K := 𝒪[ℚ_[3]] ⧸ 𝓂[ℚ_[3]]), hf,
    natCard_residueField]

/-- `B` contains a square root of `−1`: its residue field has nine elements and characteristic `3`,
and `B` is complete, so `exists_sq_add_one_eq_zero_of_natCard` applies. -/
theorem exists_sq_add_one_eq_zero (hE : Module.finrank ℚ_[3] E = 2)
    (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2) : ∃ β : B E, β ^ 2 + 1 = 0 := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  have : (I E).IsMaximal :=
    maximalIdealAbove_eq E hE hf ▸ isMaximal_maximalIdealAbove E (hf.trans_ne two_ne_zero)
  have := isAdicComplete_I E
  exact exists_sq_add_one_eq_zero_of_natCard (I E) (natCard_quotient E hE)
    (Ideal.Quotient.eq_zero_iff_mem.2 (three_mem_I E))

/-! ### The isomorphism with `U'` -/

/-- **Uniqueness of the unramified quadratic extension of `ℚ₃`.** Every quadratic subextension of
the separable closure with residue degree `2` is `ℚ₃`-isomorphic to `U' = ℚ₃(rootU)`. -/
theorem nonempty_algEquiv_U' (hE : Module.finrank ℚ_[3] E = 2)
    (hf : (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2) :
    Nonempty (E ≃ₐ[ℚ_[3]] Example12.U') := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨β, hβ⟩ := exists_sq_add_one_eq_zero E hE hf
  have h : algebraMap (B E) E β ^ 2 + 1 = 0 := by simpa using congrArg (algebraMap (B E) E) hβ
  -- `β - 1` is a root of `X² + 2X + 2`, so evaluation at it maps `U` to `E`
  let φ : Example12.U →ₐ[ℚ_[3]] E :=
    AdjoinRoot.liftAlgHom Example12.g (Algebra.ofId ℚ_[3] E) (algebraMap (B E) E β - 1) (by
      simp only [Example12.g, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat]
      linear_combination h)
  have hinj : Function.Injective φ := φ.toRingHom.injective
  exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := φ.toLinearMap) (Example12.finrank_U.trans hE.symm)).1 hinj⟩).symm.trans Example12.equiv_U⟩

end PadicFields.Example14

end
