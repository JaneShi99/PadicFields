import Enumeration.RelIso
import GeneralMassFormula.Discriminant
import GeneralMassFormula.DiscriminantTower
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# The discriminant exponent of a field `ℚ_[p]⟮ζ, x⟯`

Let `x` be a root of a listed polynomial `g` of degree `e` over the ring of integers `A` of
`U = ℚ_[p]⟮ζ⟯`, and `L = ℚ_[p]⟮ζ, x⟯`. The elements `ζ ^ i x ^ j` form a `ℚ_[p]`-basis of `L`
with integral entries, so its discriminant lies in `MassFormula.discIdeal L`. By the tower
formula for discriminants (`GeneralMassFormula.discr_smulTower`) this discriminant is, up to
sign, `N_{L/ℚ_p}(g'(x)) · N_{U/ℚ_p}(ν'(ζ)) ^ e`. The second factor is a unit, and the valuation
of the norm of an integer `y` of `L` is `f · v_L(y)` (`addVal_intNorm`). Hence

* `d_relField_le`: `d ℚ_[p]⟮ζ, x⟯ ≤ f * discExp (grBase p c nuR) c e phi`.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField IsDiscreteValuationRing MassFormula
  GeneralMassFormula

namespace Enumeration

variable {p : ℕ} [Fact p.Prime]

/-! ### Norms and discriminants of a finite extension of `ℚ_[p]` -/

section General

variable (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) [FiniteDimensional ℚ_[p] E]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason.
/-- The valuation of the norm of an integer `y` of `E` is `f · v_E(y)`, where `f` is the residue
degree: the norm of the maximal ideal is the `f`-th power of `(p)`. -/
theorem addVal_intNorm [IsDiscreteValuationRing (B E)] (y : B E) :
    addVal 𝒪[ℚ_[p]] (Algebra.intNorm 𝒪[ℚ_[p]] (B E) y) =
      ((maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[p]] : ℕ) * addVal (B E) y := by
  have hπ := PadicFields.Qp.irreducible_p (p := p)
  have hfpos : 0 < (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[p]] := inertiaDeg_pos E
  have h := Ideal.relNorm_eq_pow_of_isMaximal (maximalIdealAbove E) 𝓂[ℚ_[p]]
  generalize (maximalIdealAbove E).inertiaDeg 𝒪[ℚ_[p]] = f at h hfpos ⊢
  rcases eq_or_ne y 0 with rfl | hy
  · rw [Algebra.intNorm_zero, addVal_zero, addVal_zero,
      ENat.mul_top (by exact_mod_cast hfpos.ne')]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (B E)
  obtain ⟨k, u, rfl⟩ := eq_unit_mul_pow_irreducible hy hϖ
  rw [maximalIdealAbove_eq, hϖ.maximalIdeal_eq, Ideal.relNorm_singleton,
    PadicFields.Qp.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at h
  have h1 : addVal 𝒪[ℚ_[p]] (Algebra.intNorm 𝒪[ℚ_[p]] (B E) ϖ) = f := by
    rw [(addVal_eq_iff_associated _ _).2 h, addVal_pow, addVal_uniformizer hπ, nsmul_eq_mul,
      mul_one]
  rw [map_mul, map_pow, addVal_mul, addVal_pow, h1, addVal_eq_zero_iff.2 (u.isUnit.map _),
    addVal_def' u hϖ k, zero_add, nsmul_eq_mul, mul_comm]

/-- The discriminant exponent is at most the valuation of any element of the discriminant
ideal. -/
theorem d_le_addVal_of_mem_discIdeal {x₀ : 𝒪[ℚ_[p]]} (hx₀ : x₀ ∈ discIdeal E) :
    (MassFormula.d E : ℕ∞) ≤ addVal 𝒪[ℚ_[p]] x₀ := by
  classical
  have hπ := PadicFields.Qp.irreducible_p (p := p)
  rw [discIdeal_eq_span_discr_fin E (integralBasis E), Ideal.mem_span_singleton] at hx₀
  obtain ⟨k, u, hku⟩ := eq_unit_mul_pow_irreducible (discr_ne_zero E (integralBasis E)) hπ
  have hd : MassFormula.d E = k := by
    rw [d_eq_multiplicity E (integralBasis E), hku]
    exact multiplicity_maximalIdeal_span hπ u.isUnit k
  rw [hd, ← addVal_def' u hπ k, ← hku]
  exact addVal_le_iff_dvd.2 hx₀

end General

/-! ### The field `ℚ_[p]⟮ζ, x⟯` -/

section Rel

variable {c e : ℕ} {nuR : List ℕ} {ζ x : SeparableClosure ℚ_[p]} {phi : List (List ℕ)}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
/-- The value in the separable closure of a polynomial expression in the root `x`. -/
theorem intVal_eval₂_rootInt {ι : List ℕ → ↥(MassFormula.integers ℚ_[p]⟮ζ⟯)}
    (hx : aeval x (monicPoly ι phi) = 0) (Q : (↥(MassFormula.integers ℚ_[p]⟮ζ⟯))[X]) :
    intVal (relField ζ x) (eval₂ (toIntegers ζ x) (rootInt hx) Q) = aeval x Q := by
  rw [hom_eval₂, aeval_def]
  rfl

/-- The value of `ν'(ζ)`. -/
theorem intVal_eval_derivative_nuA (hζ : aeval ζ (nuPoly p nuR) = 0) :
    intVal ℚ_[p]⟮ζ⟯
      ((derivative (nuA ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) nuR)).eval (zetaInt hζ)) =
      aeval ζ (derivative (nuPoly p nuR)) := by
  rw [← eval₂_at_apply, ← eval_map, ← derivative_map, map_monicPoly, intVal_zetaInt, aeval_def,
    ← eval_map, ← derivative_map, map_monicPoly]
  simp only [map_natCast]

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason.
/-- The minimal polynomial of `x` over `ℚ_[p]⟮ζ⟯` is the listed polynomial. -/
theorem minpoly_rel (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hok : polyOK (grBase p c nuR) c e phi = true)
    (hx : aeval x (monicPoly (grι hζ) phi) = 0) :
    minpoly ↥ℚ_[p]⟮ζ⟯ x = (monicPoly (grι hζ) phi).map
      (algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ↥ℚ_[p]⟮ζ⟯) := by
  have hfinU : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_zeta hζ).tower_top
  set g : (↥ℚ_[p]⟮ζ⟯)[X] := (monicPoly (grι hζ) phi).map
    (algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ↥ℚ_[p]⟮ζ⟯) with hg
  have hgm : g.Monic := (monicPoly_monic _ phi).map _
  have hgd : g.natDegree = e := by
    rw [hg, (monicPoly_monic _ phi).natDegree_map, natDegree_monicPoly, polyOK_length hok]
  have hgx : aeval x g = 0 := by
    rw [hg, aeval_map_algebraMap]
    exact hx
  have hint : IsIntegral ↥ℚ_[p]⟮ζ⟯ x := ⟨g, hgm, by rwa [← aeval_def]⟩
  have hfinF : FiniteDimensional ↥ℚ_[p]⟮ζ⟯ ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨_, _, -, hfr, -⟩ := exists_relSetting he hnu hirr hζ hok hx
  have hmul := Module.finrank_mul_finrank ℚ_[p] ↥ℚ_[p]⟮ζ⟯
    ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x})
  have hfr' : Module.finrank ℚ_[p] ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) =
      e * nuR.length := hfr
  rw [finrank_adjoin_zeta hirr hζ, hfr', IntermediateField.adjoin.finrank hint] at hmul
  have hdeg : (minpoly ↥ℚ_[p]⟮ζ⟯ x).natDegree = e :=
    Nat.eq_of_mul_eq_mul_left (length_pos_of_irreducible hirr) (by rw [hmul, mul_comm])
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hgm (minpoly.dvd _ _ hgx)
    (by rw [hgd, hdeg])).symm

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 8000000 in
-- Same reason, in a long proof.
/-- **The discriminant exponent of the field of a listed polynomial** over `ℚ_[p]⟮ζ⟯` is at most
`f * discExp`. -/
theorem d_relField_le (he : 0 < e) (hnu : ∀ a ∈ nuR, a < p ^ c)
    (hirr : Irreducible (nuBar p nuR)) (hζ : aeval ζ (nuPoly p nuR) = 0)
    (hok : polyOK (grBase p c nuR) c e phi = true)
    (hx : aeval x (monicPoly (grι hζ) phi) = 0) :
    MassFormula.d (relField ζ x) ≤ nuR.length * discExp (grBase p c nuR) c e phi := by
  classical
  have hc : 0 < c := Nat.zero_lt_of_lt (polyOK_prec hok)
  have hintζ : IsIntegral ℚ_[p] ζ := (isIntegral_zeta hζ).tower_top
  have hfinU : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional hintζ
  have hmin := minpoly_rel he hnu hirr hζ hok hx
  have hintx : IsIntegral ↥ℚ_[p]⟮ζ⟯ x :=
    ⟨_, (monicPoly_monic (grι hζ) phi).map _, by
      rw [← aeval_def, aeval_map_algebraMap]
      exact hx⟩
  have hfinF : FiniteDimensional ↥ℚ_[p]⟮ζ⟯ ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) :=
    IntermediateField.adjoin.finiteDimensional hintx
  obtain ⟨hfinL, -⟩ := finrank_relField_le hirr hζ (polyOK_length hok) hx
  obtain ⟨hA, hB, hs, -, -⟩ := exists_relSetting he hnu hirr hζ hok hx
  obtain ⟨_, hm⟩ := unramifiedBase_model (c := c) hζ hc hnu hirr
  -- the two power bases and the basis `ζ ^ i x ^ j`
  set pbU := IntermediateField.adjoin.powerBasis hintζ with hpbU
  set pbF := IntermediateField.adjoin.powerBasis hintx with hpbF
  set bas := pbU.basis.smulTower pbF.basis with hbas
  -- `g'(x)` and `ν'(ζ)`, as integers
  set yB : ↥(MassFormula.integers (relField ζ x)) :=
    eval₂ (toIntegers ζ x) (rootInt hx) (derivative (monicPoly (grι hζ) phi)) with hyB
  set wA : ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) :=
    (derivative (nuA ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) nuR)).eval (zetaInt hζ) with hwA
  have hwAunit : IsUnit wA :=
    isUnit_derivative_nu hirr hm.irreducible (eval_nuA_of_intVal (z := zetaInt hζ) hζ)
  have hyBle : addVal ↥(MassFormula.integers (relField ζ x)) yB ≤
      (discExp (grBase p c nuR) c e phi : ℕ) := by
    let _ := (toIntegers ζ x).toAlgebra
    have h1 := addVal_derivative_le hs hok (β := rootInt hx)
      (by rw [aeval_def]; exact eval₂_rootInt hx)
    rwa [aeval_def] at h1
  -- the derivatives at the generators are the images of these integers
  have hE1 : aeval pbF.gen (derivative (minpoly ↥ℚ_[p]⟮ζ⟯ pbF.gen)) =
      (show ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) from
        algebraMap ↥(MassFormula.integers (relField ζ x)) ↥(relField ζ x) yB) := by
    apply Subtype.ext
    rw [← IntermediateField.aeval_coe, hpbF, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, hmin, derivative_map, aeval_map_algebraMap]
    exact (intVal_eval₂_rootInt hx _).symm
  have hE2 : aeval pbU.gen (derivative (minpoly ℚ_[p] pbU.gen)) =
      algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ↥ℚ_[p]⟮ζ⟯ wA := by
    apply Subtype.ext
    rw [← IntermediateField.aeval_coe, hpbU, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, minpoly_zeta hirr hζ, derivative_map, aeval_map_algebraMap]
    exact (intVal_eval_derivative_nuA hζ).symm
  -- the discriminant of the basis, by the tower formula
  set m₁ := Module.finrank ↥ℚ_[p]⟮ζ⟯ ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) *
    (Module.finrank ↥ℚ_[p]⟮ζ⟯ ↥(IntermediateField.adjoin ↥ℚ_[p]⟮ζ⟯ {x}) - 1) / 2 with hm₁
  set m₂ := Module.finrank ℚ_[p] ↥ℚ_[p]⟮ζ⟯ * (Module.finrank ℚ_[p] ↥ℚ_[p]⟮ζ⟯ - 1) / 2 with hm₂
  have hdisc : Algebra.discr ℚ_[p] ⇑bas =
      Algebra.norm ℚ_[p] ((-1 : ↥ℚ_[p]⟮ζ⟯) ^ m₁) *
        Algebra.norm ℚ_[p] (algebraMap ↥(MassFormula.integers (relField ζ x))
          ↥(relField ζ x) yB) *
        ((-1) ^ m₂ * Algebra.norm ℚ_[p]
          (algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ↥ℚ_[p]⟮ζ⟯ wA)) ^ pbF.dim := by
    rw [hbas, discr_smulTower pbU.basis pbF.basis, Algebra.discr_powerBasis_eq_norm,
      Algebra.discr_powerBasis_eq_norm, map_mul, Algebra.norm_norm, Fintype.card_fin, hE1, hE2]
    rfl
  -- an element of the discriminant ideal
  set x₀ : 𝒪[ℚ_[p]] :=
    Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) (-1) ^ m₁ *
      Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers (relField ζ x)) yB *
      ((-1) ^ m₂ * Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) wA) ^ pbF.dim
    with hx₀
  have hneg : algebraMap 𝒪[ℚ_[p]] ℚ_[p]
      (Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) (-1)) =
      Algebra.norm ℚ_[p] (-1 : ↥ℚ_[p]⟮ζ⟯) := by
    rw [Algebra.algebraMap_intNorm (K := ℚ_[p]) (L := ↥ℚ_[p]⟮ζ⟯), map_neg, map_one]
  have hnyB : algebraMap 𝒪[ℚ_[p]] ℚ_[p]
      (Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers (relField ζ x)) yB) =
      Algebra.norm ℚ_[p] (algebraMap ↥(MassFormula.integers (relField ζ x))
        ↥(relField ζ x) yB) :=
    Algebra.algebraMap_intNorm (K := ℚ_[p]) (L := ↥(relField ζ x)) yB
  have hnwA : algebraMap 𝒪[ℚ_[p]] ℚ_[p]
      (Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) wA) =
      Algebra.norm ℚ_[p] (algebraMap ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) ↥ℚ_[p]⟮ζ⟯ wA) :=
    Algebra.algebraMap_intNorm (K := ℚ_[p]) (L := ↥ℚ_[p]⟮ζ⟯) wA
  have hx₀disc : algebraMap 𝒪[ℚ_[p]] ℚ_[p] x₀ = Algebra.discr ℚ_[p] ⇑bas := by
    rw [hdisc, hx₀]
    simp only [map_mul, map_pow, map_neg, map_one, hneg, hnyB, hnwA]
  have hζint : IsIntegral 𝒪[ℚ_[p]] pbU.gen := by
    rw [hpbU, IntermediateField.adjoin.powerBasis_gen]
    exact (mem_integralClosure_iff _ _).1 (zetaInt hζ).2
  have hxint : IsIntegral 𝒪[ℚ_[p]] pbF.gen := by
    rw [hpbF, IntermediateField.adjoin.powerBasis_gen]
    exact (mem_integralClosure_iff _ _).1 (rootInt hx).2
  have hcard : Fintype.card (Fin pbU.dim × Fin pbF.dim) =
      Module.finrank ℚ_[p] ↥(relField ζ x) := (Module.finrank_eq_card_basis bas).symm
  set b' := bas.reindex (Fintype.equivFinOfCardEq hcard) with hb'
  have hb'int : ∀ i, IsIntegral 𝒪[ℚ_[p]] (b' i) := by
    intro i
    rw [hb', Module.Basis.reindex_apply, hbas, Module.Basis.smulTower_apply, pbU.basis_eq_pow,
      pbF.basis_eq_pow, Algebra.smul_def]
    exact ((hζint.pow _).algebraMap).mul (hxint.pow _)
  have hb'disc : algebraMap 𝒪[ℚ_[p]] ℚ_[p] x₀ = Algebra.discr ℚ_[p] ⇑b' := by
    rw [hx₀disc, hb', Module.Basis.coe_reindex, Algebra.discr_reindex]
  have hmem : x₀ ∈ discIdeal (relField ζ x) := Ideal.subset_span ⟨b', hb'int, hb'disc⟩
  -- its valuation
  have hf := (mem_partition_relField he hnu hirr hζ hok hx).2
  have hu1 : addVal 𝒪[ℚ_[p]]
      (Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) (-1)) = 0 :=
    addVal_eq_zero_iff.2 ((isUnit_neg_one (α := ↥(MassFormula.integers ℚ_[p]⟮ζ⟯))).map _)
  have hu2 : addVal 𝒪[ℚ_[p]] ((-1) ^ m₂) = 0 :=
    addVal_eq_zero_iff.2 ((isUnit_neg_one (α := 𝒪[ℚ_[p]])).pow m₂)
  have hu3 : addVal 𝒪[ℚ_[p]]
      (Algebra.intNorm 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮ζ⟯) wA) = 0 :=
    addVal_eq_zero_iff.2 (hwAunit.map _)
  have hval : addVal 𝒪[ℚ_[p]] x₀ =
      (nuR.length : ℕ) * addVal ↥(MassFormula.integers (relField ζ x)) yB := by
    rw [hx₀, addVal_mul, addVal_mul, addVal_pow, addVal_pow, addVal_mul, hu1, hu2, hu3,
      addVal_intNorm (relField ζ x) yB, hf]
    simp
  have hd := d_le_addVal_of_mem_discIdeal (relField ζ x) hmem
  rw [hval] at hd
  have hfin : (MassFormula.d (relField ζ x) : ℕ∞) ≤
      ((nuR.length * discExp (grBase p c nuR) c e phi : ℕ) : ℕ∞) := by
    refine hd.trans ?_
    push_cast
    gcongr
  exact_mod_cast hfin

end Rel

end Enumeration

end
