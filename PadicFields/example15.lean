import PadicFields.example14

/-!
# Classification of the quadratic extensions of `ℚ₃`

Part 2, step 7b. Let `E` be a quadratic subextension of the separable closure of `ℚ₃`, with
`A = 𝒪[ℚ₃]`, `𝓂 = (3)`, `B = MassFormula.integers E`, `I = 𝓂 B`, and `M = maximalIdealAbove E = √I`
as in `example14.lean`.

* **`B` is local.** An idempotent of `B ⧸ I` is a simple root of `X² − X`, so Hensel's lemma
  (`B` is `I`-adically complete) lifts it to an idempotent of the domain `B`, which is `0` or `1`
  (`eq_zero_or_eq_one_of_isIdempotentElem`). A nontrivial Artinian ring with two maximal ideals has
  a nontrivial idempotent, obtained from the coordinate idempotent of the product decomposition of
  its reduction and lifted along the nilradical (`isLocalRing_of_isIdempotentElem`); so `B ⧸ I` is
  local, and since `I` lies in the Jacobson radical of `B`, units lift along `B → B ⧸ I` and `B`
  is local (`isLocalRing_of_quotient`). Its maximal ideal is `M` (`maximalIdealAbove_eq`).
* **`e f = 2`.** Mathlib's degree formula `∑ e(Q) f(Q) = rank_A B = 2` over the primes `Q` of `B`
  above `𝓂` has the single term `Q = M` (`ramificationIdx_mul_inertiaDeg`), so
  `(e, f) = (2, 1)` or `(1, 2)` (`ramificationIdx_inertiaDeg`).
* **Classification.** In the first case `E ∈ sigma ℚ_[3] 2 = {K', L'}` (`Example11.sigma_eq`); in
  the second `E ≅ U'` (`Example14.nonempty_algEquiv_U'`). Pairwise non-isomorphism of `K'`, `L'`,
  `U'` makes the representative unique (`existsUnique_algEquiv`): every quadratic extension of `ℚ₃`
  is isomorphic to exactly one of `ℚ₃(√−3)`, `ℚ₃(√−6)`, `ℚ₃(√−1)`.
-/

noncomputable section

open Polynomial ValuativeRel MassFormula

namespace PadicFields.Example15

attribute [local instance] Ideal.Quotient.field

/-! ### General lemmas: idempotents and locality -/

section General

variable {S : Type*} [CommRing S]

/-- In a domain `S` complete at `J`, the idempotents of `S ⧸ J` are `0` and `1`: Hensel's lemma for
`X² − X`, whose derivative `2X − 1` squares to `1` at an idempotent, lifts them to idempotents of
`S`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem [IsDomain S] (J : Ideal S) [IsAdicComplete J S]
    {e : S ⧸ J} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian (I := J) (X ^ 2 - X) (by monicity!) a
    (by rw [← Ideal.Quotient.eq_zero_iff_mem, eval_sub, eval_pow, eval_X, map_sub, map_pow, sq,
      he.eq, sub_self])
    (by
      rw [derivative_sub, derivative_X_sq, derivative_X, eval_sub, eval_mul, eval_C, eval_X,
        eval_one, map_sub, map_mul, map_ofNat, map_one]
      exact isUnit_iff_exists_inv.2
        ⟨2 * Ideal.Quotient.mk J a - 1, by linear_combination 4 * he.eq⟩)
  rw [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, sq] at hb
  rw [← Ideal.Quotient.eq.2 hba]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hb with rfl | rfl <;> simp

/-- A nontrivial Artinian ring whose only idempotents are `0` and `1` is local: two maximal ideals
would give a coordinate idempotent in the product decomposition of the reduction, which lifts
along the nilradical. -/
theorem isLocalRing_of_isIdempotentElem [Nontrivial S] [IsArtinianRing S]
    (h : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing S := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  refine IsLocalRing.of_unique_max_ideal ⟨m, hm, fun m' (hm' : m'.IsMaximal) =>
    by_contra fun hne => ?_⟩
  let M : MaximalSpectrum S := ⟨m, hm⟩
  let M' : MaximalSpectrum S := ⟨m', hm'⟩
  have hMM' : M ≠ M' := fun h => hne (congrArg MaximalSpectrum.asIdeal h).symm
  -- the coordinate idempotent at `m'`, pulled back to `S ⧸ nilradical S` and lifted to `S`
  let ε : ∀ N : MaximalSpectrum S, S ⧸ N.asIdeal := Pi.single M' 1
  have hε : IsIdempotentElem ε := by rw [IsIdempotentElem, ← Pi.single_mul, one_mul]
  obtain ⟨e, he, hee⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent
    (Ideal.Quotient.mk (nilradical S))
    (fun x hx => mem_nilradical.1 (by rwa [Ideal.mk_ker] at hx))
    ((IsArtinianRing.quotNilradicalEquivPi (R := S)).symm ε)
    (RingHom.mem_range.2 (Ideal.Quotient.mk_surjective _)) (hε.map _)
  have hε' := congrArg (IsArtinianRing.quotNilradicalEquivPi (R := S)) hee
  rw [AlgEquiv.apply_symm_apply] at hε'
  rcases h e he with rfl | rfl
  · rw [map_zero, map_zero] at hε'
    exact zero_ne_one ((congrFun hε' M').trans (Pi.single_eq_same M' 1))
  · rw [map_one, map_one] at hε'
    exact one_ne_zero ((congrFun hε' M).trans (Pi.single_eq_of_ne hMM' 1))

/-- Units lift along the quotient by an ideal contained in the Jacobson radical. -/
theorem isUnit_of_isUnit_mk {J : Ideal S} (hJ : J ≤ (⊥ : Ideal S).jacobson) {a : S}
    (h : IsUnit (Ideal.Quotient.mk J a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h1 := Ideal.mem_jacobson_bot.1 (hJ (Ideal.Quotient.eq_zero_iff_mem.1
    (by rw [map_sub, map_mul, hb, map_one, sub_self] : Ideal.Quotient.mk J (a * b - 1) = 0))) 1
  rw [mul_one, sub_add_cancel] at h1
  exact isUnit_of_mul_isUnit_left h1

/-- A ring complete at `J` with `S ⧸ J` local is local. -/
theorem isLocalRing_of_quotient (J : Ideal S) [IsAdicComplete J S] [IsLocalRing (S ⧸ J)] :
    IsLocalRing S :=
  haveI : IsLocalHom (Ideal.Quotient.mk J) :=
    ⟨fun _ => isUnit_of_isUnit_mk (IsAdicComplete.le_jacobson_bot J)⟩
  (Ideal.Quotient.mk J).domain_isLocalRing

end General

/-! ### The ring of integers of a finite extension of `ℚ₃` is local -/

open Example14

variable (E : IntermediateField ℚ_[3] (SeparableClosure ℚ_[3])) [FiniteDimensional ℚ_[3] E]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in `B ⧸ I`, a quotient of an `integralClosure` subtype, is expensive.
theorem isLocalRing_quotient : IsLocalRing (B E ⧸ I E) :=
  have : IsArtinianRing (B E ⧸ I E) := isArtinian_of_finite
  have := isAdicComplete_I E
  isLocalRing_of_isIdempotentElem (S := B E ⧸ I E) fun _ =>
    eq_zero_or_eq_one_of_isIdempotentElem (I E)

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- The ring of integers of a finite extension of `ℚ₃` is local. -/
instance : IsLocalRing (B E) :=
  have := isAdicComplete_I E
  have := isLocalRing_quotient E
  isLocalRing_of_quotient (I E)

/-- `maximalIdealAbove E` is the maximal ideal of the local Dedekind domain `B`. -/
theorem maximalIdealAbove_eq : maximalIdealAbove E = IsLocalRing.maximalIdeal (B E) := by
  change (I E).radical = _
  refine le_antisymm ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical_le_iff.2
    (IsLocalRing.le_maximalIdeal (I_ne_top E))) ?_
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun J ⟨hIJ, hJ⟩ =>
    (IsLocalRing.eq_maximalIdeal (hJ.isMaximal_of_ne_bot (ne_bot_of_le_ne_bot (I_ne_bot E) hIJ))).ge

/-! ### The degree formula `e f = 2` -/

/-- The fundamental identity for the quadratic extension `E`: `M` is the only prime of `B` above
`𝓂`, so `e(E/ℚ₃) f(E/ℚ₃) = [E : ℚ₃] = 2`. -/
theorem ramificationIdx_mul_inertiaDeg (hE : Module.finrank ℚ_[3] E = 2) :
    ramificationIdx E * (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2 := by
  have : FaithfulSMul 𝒪[ℚ_[3]] (B E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap_injective E)
  have hset := IsLocalRing.primesOver_eq (A := B E) (p := 𝓂[ℚ_[3]])
    (IsDiscreteValuationRing.not_a_field _)
  have : Fintype (𝓂[ℚ_[3]].primesOver (B E)) := by rw [hset]; infer_instance
  have hm : IsLocalRing.maximalIdeal (B E) ∈ 𝓂[ℚ_[3]].primesOver (B E) := by
    rw [hset]; exact Set.mem_singleton _
  have h := Ideal.sum_ramification_inertia_eq_finrank 𝓂[ℚ_[3]] (B E)
  rw [Fintype.sum_eq_single ⟨_, hm⟩ fun q hq => absurd (Subtype.ext (by simpa [hset] using q.2)) hq,
    IsIntegralClosure.rank 𝒪[ℚ_[3]] ℚ_[3] E (B E), hE] at h
  have : (IsLocalRing.maximalIdeal (B E)).LiesOver 𝓂[ℚ_[3]] := hm.2
  rw [MassFormula.ramificationIdx, maximalIdealAbove_eq,
    Ideal.ramificationIdx'_eq_ramificationIdx' _ _ (I_ne_bot E)]
  exact h

/-- **The partition.** A quadratic extension of `ℚ₃` has `(e, f) = (2, 1)` or `(1, 2)`. -/
theorem ramificationIdx_inertiaDeg (hE : Module.finrank ℚ_[3] E = 2) :
    ramificationIdx E = 2 ∧ (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 1 ∨
      ramificationIdx E = 1 ∧ (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[3]] = 2 := by
  have h := ramificationIdx_mul_inertiaDeg E hE
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ (Dvd.intro _ h) with h1 | h1 <;>
    rw [h1] at h ⊢ <;> omega

/-! ### The classification -/

omit [FiniteDimensional ℚ_[3] E] in
/-- **Classification of the quadratic extensions of `ℚ₃`.** Every quadratic subextension of the
separable closure is `ℚ₃`-isomorphic to exactly one of `K' = ℚ₃(√−3)`, `L' = ℚ₃(√−6)`,
`U' = ℚ₃(√−1)`. -/
theorem existsUnique_algEquiv (hE : Module.finrank ℚ_[3] E = 2) :
    ∃! F, F ∈ ({Example2.K', Example2.L', Example12.U'} :
      Set (IntermediateField ℚ_[3] (SeparableClosure ℚ_[3]))) ∧ Nonempty (E ≃ₐ[ℚ_[3]] F) := by
  have : FiniteDimensional ℚ_[3] E := Module.finite_of_finrank_eq_succ hE
  rcases ramificationIdx_inertiaDeg E hE with ⟨he, -⟩ | ⟨-, hf⟩
  · -- totally ramified: `E ∈ sigma ℚ_[3] 2 = {K', L'}`
    have hmem : E ∈ sigma ℚ_[3] 2 := ⟨hE, show ramificationIdx E = _ from he.trans hE.symm⟩
    rw [Example11.sigma_eq] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    refine ⟨E, ⟨by simpa using hmem.imp_right Or.inl, ⟨AlgEquiv.refl⟩⟩, fun F ⟨hF, ⟨φ⟩⟩ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hmem with rfl | rfl <;> rcases hF with rfl | rfl | rfl
    · rfl
    · exact (Example7.isEmpty_algEquiv_K'_L'.false φ).elim
    · exact (Example13.isEmpty_algEquiv_K'_U'.false φ).elim
    · exact (Example7.isEmpty_algEquiv_L'_K'.false φ).elim
    · rfl
    · exact (Example13.isEmpty_algEquiv_L'_U'.false φ).elim
  · -- unramified: `E ≅ U'`
    obtain ⟨ψ⟩ := Example14.nonempty_algEquiv_U' E hE hf
    refine ⟨Example12.U', ⟨by simp, ⟨ψ⟩⟩, fun F ⟨hF, ⟨φ⟩⟩ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl
    · exact (Example13.isEmpty_algEquiv_U'_K'.false (ψ.symm.trans φ)).elim
    · exact (Example13.isEmpty_algEquiv_U'_L'.false (ψ.symm.trans φ)).elim
    · rfl

end PadicFields.Example15

end
