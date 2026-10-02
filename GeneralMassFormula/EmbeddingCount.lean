import MassFormula

/-!
# Counting the embedded copies of a finite separable extension

Step G1 of the general mass formula. Let `K` be any field and `L` a finite-dimensional
intermediate field of its separable closure. The *class* of `L` is the set `isoClass L` of
intermediate fields that are `K`-isomorphic to `L`. The `[L : K]` embeddings of `L` into the
separable closure
(`natCard_algHom`) are in bijection with pairs (member `M` of the class, `K`-automorphism of `L`):
an embedding is determined by its range `M` and, once an isomorphism `L ≃ M` has been chosen,
by the automorphism correcting that choice. Hence the class is finite (`isoClass_finite`) and

`#(isoClass L) · #Aut_K(L) = [L : K]` (`ncard_isoClass_mul_natCard_algEquiv`),

so the number of embedded copies of `L` is `[L : K] / w_K(L)` (`ncard_isoClass`). For a local
field `K` this is `MassFormula.ncard_isomorphic_mul_w` with the restriction to totally ramified
fields removed (`ncard_isoClass_mul_w`). It is the counting factor that converts the embedded-field
form of Serre's formula into a sum over isomorphism classes.
-/

noncomputable section

open ValuativeRel

namespace GeneralMassFormula

variable {K : Type*} [Field K] (L : IntermediateField K (SeparableClosure K))

/-- The `K`-isomorphism class of `L`: the intermediate fields of the separable closure that are
`K`-isomorphic to `L`. -/
def isoClass : Set (IntermediateField K (SeparableClosure K)) := {M | Nonempty (L ≃ₐ[K] M)}

theorem mem_isoClass {M : IntermediateField K (SeparableClosure K)} :
    M ∈ isoClass L ↔ Nonempty (L ≃ₐ[K] M) := Iff.rfl

theorem self_mem_isoClass : L ∈ isoClass L := ⟨AlgEquiv.refl⟩

/-- The range of a `K`-embedding of `L` into the separable closure lies in the class of `L`. -/
theorem fieldRange_mem_isoClass (σ : L →ₐ[K] SeparableClosure K) : σ.fieldRange ∈ isoClass L :=
  ⟨AlgEquiv.ofInjectiveField σ⟩

/-- The range of the inclusion of `M` composed with an isomorphism `L ≃ M` is `M`. -/
theorem fieldRange_val_comp {M : IntermediateField K (SeparableClosure K)} (e : L ≃ₐ[K] M) :
    (M.val.comp e.toAlgHom).fieldRange = M := by
  refine le_antisymm (fun z ⟨y, hy⟩ => hy ▸ (e y).2) fun z hz => ⟨e.symm ⟨z, hz⟩, ?_⟩
  change (M.val (e (e.symm ⟨z, hz⟩)) : SeparableClosure K) = z
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- The class of `L` is finite: it consists of the ranges of the finitely many embeddings. -/
theorem isoClass_finite [FiniteDimensional K L] : (isoClass L).Finite :=
  (Set.finite_range fun σ : L →ₐ[K] SeparableClosure K => σ.fieldRange).subset
    fun _ ⟨e⟩ => ⟨_, fieldRange_val_comp L e⟩

variable [FiniteDimensional K L]

/-- `L` has exactly `[L : K]` embeddings into the separable closure: the separable degree of the
separable extension `L / K` is its degree, and every minimal polynomial splits in the separably
closed target. -/
theorem natCard_algHom : Nat.card (L →ₐ[K] SeparableClosure K) = Module.finrank K L := by
  have hequiv : Field.Emb K L ≃ (L →ₐ[K] SeparableClosure K) :=
    Field.embEquivOfAdjoinSplits (F := K) (E := L) (K := SeparableClosure K) (S := Set.univ)
      (IntermediateField.adjoin_univ K L) fun s _ =>
        ⟨IsIntegral.of_finite K s,
          IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable K s)⟩
  rw [← Nat.card_congr hequiv, show Nat.card (Field.Emb K L) = Field.finSepDegree K L from rfl,
    Field.finSepDegree_eq_finrank_of_isSeparable]

/-- **The embedding count.** The number of embedded copies of `L` times the number of its
`K`-automorphisms is its degree: embeddings correspond to pairs (copy, automorphism). -/
theorem ncard_isoClass_mul_natCard_algEquiv :
    (isoClass L).ncard * Nat.card (L ≃ₐ[K] L) = Module.finrank K L := by
  classical
  -- a chosen isomorphism onto each member of the class
  have e : ∀ M : isoClass L, L ≃ₐ[K] M.1 := fun M => Classical.choice M.2
  -- the bijection: (member of the class, automorphism) ↦ embedding
  let F : isoClass L × (L ≃ₐ[K] L) → (L →ₐ[K] SeparableClosure K) :=
    fun p => p.1.1.val.comp (p.2.trans (e p.1)).toAlgHom
  have hFrange : ∀ p, (F p).fieldRange = p.1.1 := fun p => fieldRange_val_comp L _
  have hFbij : Function.Bijective F := by
    constructor
    · -- the range recovers the member, and the two injections cancel
      rintro ⟨M, g⟩ ⟨M', g'⟩ hF
      obtain rfl : M = M' := Subtype.ext (by rw [← hFrange (M, g), ← hFrange (M', g'), hF])
      refine Prod.ext rfl (AlgEquiv.ext fun y => (e M).injective (Subtype.coe_injective ?_))
      exact congrArg (fun σ : L →ₐ[K] SeparableClosure K => σ y) hF
    · -- every embedding arises: its range is in the class, and the choice mismatch is an
      -- automorphism
      intro σ
      let M₀ : isoClass L := ⟨σ.fieldRange, fieldRange_mem_isoClass L σ⟩
      refine ⟨(M₀, (AlgEquiv.ofInjectiveField σ).trans (e M₀).symm), AlgHom.ext fun y => ?_⟩
      exact congrArg Subtype.val
        (AlgEquiv.apply_symm_apply (e M₀) ((AlgEquiv.ofInjectiveField σ) y))
  have hcard := Nat.card_eq_of_bijective F hFbij
  rwa [Nat.card_prod, natCard_algHom, Nat.card_coe_set_eq] at hcard

theorem natCard_algEquiv_pos : 0 < Nat.card (L ≃ₐ[K] L) := Nat.card_pos

/-- The number of embedded copies of `L` is `[L : K] / w_K(L)`. -/
theorem ncard_isoClass : (isoClass L).ncard = Module.finrank K L / Nat.card (L ≃ₐ[K] L) :=
  (Nat.div_eq_of_eq_mul_left (natCard_algEquiv_pos L)
    (ncard_isoClass_mul_natCard_algEquiv L).symm).symm

/-- The embedding count for a local field `K`, in terms of `MassFormula.w`: the generalization of
`MassFormula.ncard_isomorphic_mul_w` to arbitrary finite subextensions. -/
theorem ncard_isoClass_mul_w {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L] :
    (isoClass L).ncard * MassFormula.w L = Module.finrank K L :=
  ncard_isoClass_mul_natCard_algEquiv L

end GeneralMassFormula

end
