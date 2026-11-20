import Enumeration.UnramifiedBase
import Enumeration.RelSetting

/-!
# The fields `ℚ_[p]⟮ζ, x⟯` of the listed polynomials with an unramified part

Let `ζ` be a root of `ν` and `A` the ring of integers of `ℚ_[p]⟮ζ⟯`. A list `phi` of codes
accepted by `polyOK (grBase p c nuR) c e` is an Eisenstein polynomial of degree `e` over `A`. For
a root `x` of it in the separable closure:

* `relField ζ x` is the field `ℚ_[p]⟮ζ⟯⟮x⟯`, as an extension of `ℚ_[p]`;
* `toIntegers`: the ring of integers of `ℚ_[p]⟮ζ⟯` maps to that of `relField ζ x`;
* `finrank_relField_le`: `[ℚ_[p]⟮ζ, x⟯ : ℚ_[p]] ≤ e f`.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField IsDiscreteValuationRing GeneralMassFormula

namespace Enumeration

variable {p : ℕ} [Fact p.Prime] {c e : ℕ} {nuR : List ℕ}

/-- The field `ℚ_[p]⟮ζ, x⟯`, built as `ℚ_[p]⟮ζ⟯⟮x⟯`. -/
abbrev relField (ζ x : SeparableClosure ℚ_[p]) : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]) :=
  (IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}).restrictScalars ℚ_[p]

theorem adjoin_le_relField (ζ x : SeparableClosure ℚ_[p]) : ℚ_[p]⟮ζ⟯ ≤ relField ζ x := fun y hy =>
  (IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}).algebraMap_mem ⟨y, hy⟩

theorem mem_relField (ζ x : SeparableClosure ℚ_[p]) : x ∈ relField ζ x :=
  IntermediateField.subset_adjoin ↥ℚ_[p]⟮ζ⟯ {x} (Set.mem_singleton x)

/-- The ring of integers of `ℚ_[p]⟮ζ⟯` maps to that of `ℚ_[p]⟮ζ, x⟯`. -/
def toIntegers (ζ x : SeparableClosure ℚ_[p]) :
    ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) →+* ↥(MassFormula.integers (relField ζ x)) :=
  (AlgHom.mapIntegralClosure
    ((IntermediateField.inclusion (adjoin_le_relField ζ x)).restrictScalars 𝒪[ℚ_[p]])).toRingHom

theorem coe_toIntegers (ζ x : SeparableClosure ℚ_[p]) (a : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)) :
    (((toIntegers ζ x a : ↥(MassFormula.integers (relField ζ x))) : ↥(relField ζ x)) :
      SeparableClosure ℚ_[p]) = ((a : ↥ℚ_[p]⟮ζ⟯) : SeparableClosure ℚ_[p]) := rfl

/-! ### A root of a listed polynomial -/

section Root

variable {ζ x : SeparableClosure ℚ_[p]} {phi : List (List ℕ)}
  {ι : List ℕ → ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
/-- A root of a monic polynomial over the ring of integers of `ℚ_[p]⟮ζ⟯` is integral over
`𝒪[ℚ_[p]]`. -/
theorem isIntegral_of_aeval_monicPoly (hx : aeval x (monicPoly ι phi) = 0) :
    IsIntegral 𝒪[ℚ_[p]] x := by
  have : Algebra.IsIntegral 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) :=
    inferInstanceAs (Algebra.IsIntegral 𝒪[ℚ_[p]] ↥(integralClosure 𝒪[ℚ_[p]] ↥ℚ_[p]⟮ζ⟯))
  exact isIntegral_trans (A := ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)) x
    ⟨monicPoly ι phi, monicPoly_monic _ _, by rwa [← aeval_def]⟩

/-- The root `x`, as an element of the ring of integers of `ℚ_[p]⟮ζ, x⟯`. -/
def rootInt (hx : aeval x (monicPoly ι phi) = 0) : ↥(MassFormula.integers (relField ζ x)) :=
  ⟨⟨x, mem_relField ζ x⟩,
    (isIntegral_algebraMap_iff (B := SeparableClosure ℚ_[p])
      (x := (⟨x, mem_relField ζ x⟩ : ↥(relField ζ x)))).1 (isIntegral_of_aeval_monicPoly hx)⟩

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
/-- `rootInt` is a root, for the algebra structure given by `toIntegers`. -/
theorem eval₂_rootInt (hx : aeval x (monicPoly ι phi) = 0) :
    eval₂ (toIntegers ζ x) (rootInt hx) (monicPoly ι phi) = 0 := by
  apply Subtype.val_injective
  apply Subtype.val_injective
  have h := hom_eval₂ (monicPoly ι phi) (toIntegers ζ x)
    ((algebraMap ↥(relField ζ x) (SeparableClosure ℚ_[p])).comp
      (algebraMap ↥(MassFormula.integers (relField ζ x)) ↥(relField ζ x))) (rootInt hx)
  have hcomp : ((algebraMap ↥(relField ζ x) (SeparableClosure ℚ_[p])).comp
      (algebraMap ↥(MassFormula.integers (relField ζ x)) ↥(relField ζ x))).comp (toIntegers ζ x) =
      algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) (SeparableClosure ℚ_[p]) :=
    RingHom.ext fun a => rfl
  rw [hcomp] at h
  exact h.trans (by rw [← aeval_def]; exact hx)

end Root

/-! ### The degree, and the setting -/

section Setting

variable {ζ x : SeparableClosure ℚ_[p]} {phi : List (List ℕ)}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 1000000 in
-- Same reason.
/-- `[ℚ_[p]⟮ζ, x⟯ : ℚ_[p]] ≤ e f`. -/
theorem finrank_relField_le (hirr : Irreducible (nuBar p nuR))
    (hζ : aeval ζ (nuPoly p nuR) = 0) {ι : List ℕ → ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)}
    (hlen : phi.length = e) (hx : aeval x (monicPoly ι phi) = 0) :
    FiniteDimensional ℚ_[p] ↥(relField ζ x) ∧
      Module.finrank ℚ_[p] ↥(relField ζ x) ≤ e * nuR.length := by
  have hfinU : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ).tower_top
  -- the polynomial over `ℚ_[p]⟮ζ⟯`
  set g : (↥ℚ_[p]⟮ζ⟯)[X] :=
    (monicPoly ι phi).map (algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ↥ℚ_[p]⟮ζ⟯) with hg
  have hgm : g.Monic := (monicPoly_monic ι phi).map _
  have hgd : g.natDegree = e := by
    rw [hg, (monicPoly_monic ι phi).natDegree_map, natDegree_monicPoly, hlen]
  have hgx : aeval x g = 0 := by
    rw [hg, aeval_map_algebraMap]
    exact hx
  have hint : IsIntegral ↥ℚ_[p]⟮ζ⟯ x := ⟨g, hgm, by rwa [← aeval_def]⟩
  have hfinL : FiniteDimensional ↥ℚ_[p]⟮ζ⟯ ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hdeg : Module.finrank ↥ℚ_[p]⟮ζ⟯ ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) ≤ e := by
    rw [IntermediateField.adjoin.finrank hint, ← hgd]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ hgx) hgm.ne_zero
  have hfin : FiniteDimensional ℚ_[p] ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) :=
    Module.Finite.trans ↥ℚ_[p]⟮ζ⟯ _
  have hmul := Module.finrank_mul_finrank ℚ_[p] ↥ℚ_[p]⟮ζ⟯
    ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x})
  refine ⟨hfin, ?_⟩
  change Module.finrank ℚ_[p] ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) ≤ _
  rw [← hmul, finrank_adjoin_zeta hirr hζ, mul_comm]
  exact Nat.mul_le_mul_right _ hdeg

set_option synthInstance.maxHeartbeats 400000 in
-- Same reason.
set_option maxHeartbeats 2000000 in
-- Same reason.
/-- **The setting of the checker for `ℚ_[p]⟮ζ⟯ ≤ ℚ_[p]⟮ζ, x⟯`.** The rings of integers are
discrete valuation rings, the lists are codes of the base, the extension is ramified of index
`e` with the same residue classes; `[ℚ_[p]⟮ζ, x⟯ : ℚ_[p]] = e f`, and the residue field of
`ℚ_[p]⟮ζ, x⟯` has `p ^ f` elements. -/
theorem exists_relSetting (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hok : polyOK (grBase p c nuR) c e phi = true)
    (hx : aeval x (monicPoly (evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)))
      (zetaInt hζ)) phi) = 0) :
    ∃ (_ : IsDiscreteValuationRing ↥(MassFormula.integers ℚ_[p]⟮ζ⟯))
      (_ : IsDiscreteValuationRing ↥(MassFormula.integers (relField ζ x))),
      letI := (toIntegers ζ x).toAlgebra
      Setting (grBase p c nuR) p c e ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)
        ↥(MassFormula.integers (relField ζ x))
        (evalR (fun n : ℕ => ((n : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯))) (zetaInt hζ)) ∧
      Module.finrank ℚ_[p] ↥(relField ζ x) = e * nuR.length ∧
      Nat.card (↥(MassFormula.integers (relField ζ x)) ⧸
        IsLocalRing.maximalIdeal ↥(MassFormula.integers (relField ζ x))) = p ^ nuR.length := by
  have hc : 0 < c := Nat.zero_lt_of_lt (polyOK_prec hok)
  obtain ⟨hA, hm⟩ := unramifiedBase_model (c := c) hζ hc hnu hirr
  obtain ⟨hfin, hle⟩ := finrank_relField_le hirr hζ (polyOK_length hok) hx
  have hfinU : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ).tower_top
  have hB := isDiscreteValuationRing_integers (relField ζ x)
  have hf : 0 < nuR.length := by
    have := hirr.natDegree_pos
    rwa [show nuBar p nuR = monicPoly (fun n : ℕ => (n : ZMod p)) nuR.reverse from rfl,
      natDegree_monicPoly, List.length_reverse] at this
  refine ⟨hA, hB, ?_⟩
  let _ := (toIntegers ζ x).toAlgebra
  have hcardA : Nat.card (↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ⧸
      Ideal.span {((p : ℕ) : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯))}) = p ^ nuR.length := by
    rw [natCard_quotient_span_p, finrank_adjoin_zeta hirr hζ]
  exact setting_of_card hm he hf hcardA (natCard_quotient_span_p (relField ζ x)) hle
    (not_isUnit_natCast_p _) (natCast_p_ne_zero _) hok
    (x := rootInt hx) (by rw [aeval_def]; exact eval₂_rootInt hx)

end Setting

end Enumeration
