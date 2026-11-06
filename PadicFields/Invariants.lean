import MassFormula

/-!
# Ramification index and residue degree are isomorphism invariants

In the framework of `MassFormula`, a `K`-algebra isomorphism `L ≃ₐ[K] M` between subextensions of
`SeparableClosure K` restricts to an `𝒪[K]`-algebra isomorphism of the rings of integers, carries
`maximalIdealAbove L` to `maximalIdealAbove M`, and therefore preserves the ramification index
`MassFormula.ramificationIdx` and the residue degree `Ideal.inertiaDeg`. Hence two subextensions
with different `e` or different `f` are not `K`-isomorphic, which justifies partitioning candidate
fields by `(e, f)`. No finiteness or total-ramification hypothesis is needed.

The first section transports ideals, primality, and `Ideal.inertiaDeg` along an arbitrary
`R`-algebra isomorphism; Mathlib has the corresponding `Ideal.ramificationIdx'_map_eq` but no
`inertiaDeg` version. `isEmpty_algEquiv_of_equiv` transports non-isomorphism along identifications
of two models of each field.
-/

noncomputable section

open ValuativeRel

namespace PadicFields.Invariants

/-! ### Transport along an algebra isomorphism -/

section Transport

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (f : A ≃ₐ[R] B)

theorem map_radical_map_algebraMap (p : Ideal R) :
    Ideal.map f (Ideal.map (algebraMap R A) p).radical =
      (Ideal.map (algebraMap R B) p).radical := by
  change Ideal.map (f : A →+* B) _ = _
  rw [Ideal.map_radical_of_surjective f.surjective
    (le_of_eq_of_le ((RingHom.injective_iff_ker_eq_bot _).mp f.injective) bot_le), Ideal.map_map]
  congr 2
  exact RingHom.ext f.commutes

theorem under_map (q : Ideal A) : (Ideal.map f q).under R = q.under R := by
  rw [Ideal.under_def, Ideal.under_def, ← (f : A →ₐ[R] B).comp_algebraMap, ← Ideal.comap_comap]
  congr 1
  exact Ideal.comap_map_of_bijective f f.bijective

theorem isPrime_map_iff (q : Ideal A) : (Ideal.map f q).IsPrime ↔ q.IsPrime :=
  ⟨fun h => by simpa [Ideal.comap_map_of_bijective f f.bijective] using h.comap f,
    fun _ => Ideal.map_isPrime_of_equiv (f : A ≃+* B)⟩

/-- The inertia degree is invariant under an algebra isomorphism. -/
theorem inertiaDeg_map (q : Ideal A) : (Ideal.map f q).inertiaDeg R = q.inertiaDeg R := by
  by_cases hq : q.IsPrime; swap
  · rw [Ideal.inertiaDeg_of_not_isPrime _ _ hq,
      Ideal.inertiaDeg_of_not_isPrime _ _ ((isPrime_map_iff f q).not.2 hq)]
  · have : (Ideal.map f q).IsPrime := (isPrime_map_iff f q).2 hq
    let p := q.under R
    have : (Ideal.map f q).LiesOver p := ⟨(under_map f q).symm⟩
    let := Localization.AtPrime.algebraOfLiesOver p q
    let := Localization.AtPrime.algebraOfLiesOver p (Ideal.map f q)
    rw [Ideal.inertiaDeg_eq p q, Ideal.inertiaDeg_eq p (Ideal.map f q)]
    exact (Ideal.residueFieldAlgEquiv' p (Ideal.map f q) q f.symm
      (Ideal.comap_symm f.toRingEquiv).symm).toLinearEquiv.finrank_eq

end Transport

/-! ### Transport of non-isomorphism along identifications of two models -/

/-- If `A ≅ A'` and `C ≅ C'`, then `A ≇ C` follows from `A' ≇ C'`. -/
theorem isEmpty_algEquiv_of_equiv {R A A' C C' : Type*} [CommSemiring R] [Semiring A]
    [Semiring A'] [Semiring C] [Semiring C'] [Algebra R A] [Algebra R A'] [Algebra R C]
    [Algebra R C'] (h : IsEmpty (A' ≃ₐ[R] C')) (eA : A ≃ₐ[R] A') (eC : C ≃ₐ[R] C') :
    IsEmpty (A ≃ₐ[R] C) :=
  ⟨fun φ => h.false ((eA.symm.trans φ).trans eC)⟩

/-! ### Invariance of `e` and `f` for subextensions of a valued field -/

variable {K : Type*} [Field K] [ValuativeRel K] {L M : IntermediateField K (SeparableClosure K)}

/-- A `K`-algebra isomorphism restricts to an `𝒪[K]`-algebra isomorphism of the rings of
integers. -/
def integersEquiv (e : L ≃ₐ[K] M) : MassFormula.integers L ≃ₐ[𝒪[K]] MassFormula.integers M :=
  AlgEquiv.mapIntegralClosure (e.restrictScalars 𝒪[K])

@[simp]
theorem coe_integersEquiv_apply (e : L ≃ₐ[K] M) (x : MassFormula.integers L) :
    (integersEquiv e x : M) = e x :=
  rfl

variable [UniformSpace K] [IsNonarchimedeanLocalField K]

/-- The isomorphism of rings of integers carries the maximal ideal above `𝓂[K]` to the maximal
ideal above `𝓂[K]`. -/
theorem map_maximalIdealAbove (e : L ≃ₐ[K] M) :
    Ideal.map (integersEquiv e) (MassFormula.maximalIdealAbove L) =
      MassFormula.maximalIdealAbove M := by
  unfold MassFormula.maximalIdealAbove
  exact map_radical_map_algebraMap (integersEquiv e) 𝓂[K]

/-- The ramification index is a `K`-isomorphism invariant. -/
theorem ramificationIdx_eq (e : L ≃ₐ[K] M) :
    MassFormula.ramificationIdx L = MassFormula.ramificationIdx M := by
  unfold MassFormula.ramificationIdx
  rw [← map_maximalIdealAbove e, Ideal.ramificationIdx'_map_eq]

/-- The residue degree is a `K`-isomorphism invariant. -/
theorem inertiaDeg_eq (e : L ≃ₐ[K] M) :
    Ideal.inertiaDeg (MassFormula.maximalIdealAbove L) 𝒪[K] =
      Ideal.inertiaDeg (MassFormula.maximalIdealAbove M) 𝒪[K] := by
  rw [← map_maximalIdealAbove e, inertiaDeg_map]

/-- Different ramification indices: no `K`-isomorphism. -/
theorem isEmpty_algEquiv_of_ramificationIdx_ne
    (h : MassFormula.ramificationIdx L ≠ MassFormula.ramificationIdx M) : IsEmpty (L ≃ₐ[K] M) :=
  ⟨fun e => h (ramificationIdx_eq e)⟩

/-- Different residue degrees: no `K`-isomorphism. -/
theorem isEmpty_algEquiv_of_inertiaDeg_ne
    (h : Ideal.inertiaDeg (MassFormula.maximalIdealAbove L) 𝒪[K] ≠
      Ideal.inertiaDeg (MassFormula.maximalIdealAbove M) 𝒪[K]) : IsEmpty (L ≃ₐ[K] M) :=
  ⟨fun e => h (inertiaDeg_eq e)⟩

end PadicFields.Invariants

end
