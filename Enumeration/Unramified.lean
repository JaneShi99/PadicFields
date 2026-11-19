import Enumeration.UnramifiedBase
import GeneralMassFormula.Transport

/-!
# The unramified class

Let `ν` be a monic polynomial of degree `f` with natural coefficients `nuR`, irreducible modulo
`p`, and `ζ` a root of `ν` in the separable closure of `ℚ_[p]`.

* `exists_root_nuPoly`: `ν` has a root in the separable closure.
* `inertiaDeg_adjoin_zeta`: the residue degree of `ℚ_[p]⟮ζ⟯` is `f`.
* `adjoin_zeta_eq_unramifiedField`: `ℚ_[p]⟮ζ⟯` is `GeneralMassFormula.unramifiedField ℚ_[p] f`.
* `eq_adjoin_zeta_of_mem_partition`: an extension of `ℚ_[p]` of degree `f` and residue degree `f`
  inside the separable closure is `ℚ_[p]⟮ζ⟯`. So the class `(e, f) = (1, f)` consists of this one
  field.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula

namespace Enumeration

attribute [local instance] Ideal.Quotient.field

variable {p : ℕ} [Fact p.Prime] {nuR : List ℕ}

section Irreducible

variable (hirr : Irreducible (nuBar p nuR))

include hirr

theorem length_pos_of_irreducible : 0 < nuR.length := by
  have h := hirr.natDegree_pos
  rwa [natDegree_monicPoly, List.length_reverse] at h

/-- `ν` has a root in the separable closure. -/
theorem exists_root_nuPoly : ∃ ζ : SeparableClosure ℚ_[p], aeval ζ (nuPoly p nuR) = 0 := by
  have hirrK := irreducible_map_of_irreducible_map_residue (monicPoly_monic _ _)
    (irreducible_map_residue_nuPoly hirr)
  obtain ⟨ζ, hζ⟩ := IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[p])
    ((nuPoly p nuR).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p]))
    (fun h => hirrK.not_isUnit (isUnit_iff_degree_eq_zero.2 h)) hirrK.separable
  exact ⟨ζ, by rwa [aeval_map_algebraMap] at hζ⟩

variable {ζ : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0)

include hζ

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype and its quotients is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- The residue degree of `ℚ_[p]⟮ζ⟯` is `f`: `p` is a uniformizer of its ring of integers `B`,
and `B / p` has `p ^ f` elements. -/
theorem inertiaDeg_adjoin_zeta :
    (maximalIdealAbove ℚ_[p]⟮ζ⟯).inertiaDeg 𝒪[ℚ_[p]] = nuR.length := by
  have : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ).tower_top
  have hdvr := isDiscreteValuationRing_integers ℚ_[p]⟮ζ⟯
  have hcard : Nat.card (B ℚ_[p]⟮ζ⟯ ⧸ Ideal.span {((p : ℕ) : B ℚ_[p]⟮ζ⟯)}) = p ^ nuR.length := by
    rw [natCard_quotient_span_p, finrank_adjoin_zeta hirr hζ]
  have hp : Irreducible ((p : ℕ) : B ℚ_[p]⟮ζ⟯) :=
    irreducible_p_of_card hirr (zetaInt_root hζ) (not_isUnit_natCast_p _) hcard
  have hmax : maximalIdealAbove ℚ_[p]⟮ζ⟯ = Ideal.span {((p : ℕ) : B ℚ_[p]⟮ζ⟯)} := by
    rw [maximalIdealAbove_eq, hp.maximalIdeal_eq]
  have hquot : ∀ J : Ideal (B ℚ_[p]⟮ζ⟯), J = Ideal.span {((p : ℕ) : B ℚ_[p]⟮ζ⟯)} →
      Nat.card (B ℚ_[p]⟮ζ⟯ ⧸ J) = p ^ nuR.length := by
    rintro J rfl
    exact hcard
  have h := Module.natCard_eq_pow_finrank (K := 𝒪[ℚ_[p]] ⧸ 𝓂[ℚ_[p]])
    (V := B ℚ_[p]⟮ζ⟯ ⧸ maximalIdealAbove ℚ_[p]⟮ζ⟯)
  rw [finrank_quotient_maximalIdealAbove, PadicFields.Qp.natCard_residueField, hquot _ hmax] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm

/-- `ℚ_[p]⟮ζ⟯` is the unramified extension of degree `f`. -/
theorem adjoin_zeta_eq_unramifiedField [NeZero nuR.length] :
    ℚ_[p]⟮ζ⟯ = unramifiedField ℚ_[p] nuR.length := by
  have : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ).tower_top
  exact eq_unramifiedField ℚ_[p] nuR.length _ (finrank_adjoin_zeta hirr hζ)
    (inertiaDeg_adjoin_zeta hirr hζ)

/-- **The unramified class.** An extension of `ℚ_[p]` of degree `f` and residue degree `f` inside
the separable closure is `ℚ_[p]⟮ζ⟯`. -/
theorem eq_adjoin_zeta_of_mem_partition {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (hE : E ∈ partition ℚ_[p] 1 nuR.length) : E = ℚ_[p]⟮ζ⟯ := by
  have hpos := length_pos_of_irreducible hirr
  have : NeZero nuR.length := ⟨hpos.ne'⟩
  have hfr : Module.finrank ℚ_[p] ↥E = nuR.length := by rw [hE.1, one_mul]
  have : FiniteDimensional ℚ_[p] ↥E := Module.finite_of_finrank_pos (by rw [hfr]; exact hpos)
  rw [adjoin_zeta_eq_unramifiedField hirr hζ]
  exact eq_unramifiedField ℚ_[p] nuR.length E hfr hE.2

end Irreducible

end Enumeration

end
