import Enumeration.Target
import Enumeration.NatBase
import PadicFields.Qp
import GeneralMassFormula.DegreeFormula

/-!
# The fields of the listed polynomials

A list `phi` of natural numbers accepted by `polyOK (natBase p c) c e` is an Eisenstein polynomial
of degree `e` over `𝒪[ℚ_[p]]` (`isEisensteinAt_monicPoly`). For a root `x` of it in the separable
closure,
`ℚ_[p]⟮x⟯` is totally ramified of degree `e` (`finrank_adjoin`, `isTotallyRamified_adjoin`), and its
ring of integers, with MassFormula's structure theorems, is an instance of the abstract setting of
`Enumeration.Soundness` (`exists_setting`).
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField IsDiscreteValuationRing

namespace Enumeration

variable {p : ℕ} [Fact p.Prime] {c e : ℕ}

/-- The interpretation of the codes of `natBase p c` in `𝒪[ℚ_[p]]`. -/
abbrev natι (p : ℕ) [Fact p.Prime] : ℕ → 𝒪[ℚ_[p]] := fun n => (n : 𝒪[ℚ_[p]])

/-- The coefficients of a listed polynomial are divisible by `p`. -/
theorem natPolyOK_dvd {phi : List ℕ} (h : polyOK (natBase p c) c e phi = true) {a : ℕ}
    (ha : a ∈ phi) : p ∣ a := by
  have h1 : 1 ≤ vp p c a := polyOK_vp h ha
  simpa using (le_vp_iff (Fact.out : p.Prime).one_lt c a 1 (polyOK_prec h).le).1 h1

/-- The constant coefficient of a listed polynomial is not divisible by `p ^ 2`. -/
theorem natPolyOK_head {phi : List ℕ} (h : polyOK (natBase p c) c e phi = true) :
    ¬ p * p ∣ phi.headD 0 := by
  have h1 : vp p c (phi.headD 0) = 1 := polyOK_head h
  intro hd
  have h2 := (le_vp_iff (Fact.out : p.Prime).one_lt c (phi.headD 0) 2 (polyOK_prec h)).2
    (by rwa [pow_two])
  omega

/-! ### Listed polynomials are Eisenstein -/

section Eisenstein

variable {phi : List ℕ} (hok : polyOK (natBase p c) c e phi = true)

include hok

theorem polyOK_pos : 0 < e := by
  rw [← polyOK_length hok]
  rcases phi with _ | ⟨a, l⟩
  · exact absurd (dvd_zero _) (natPolyOK_head hok)
  · exact Nat.succ_pos _

theorem isEisensteinAt_monicPoly :
    (monicPoly (natι p) phi).IsEisensteinAt (Submodule.span 𝒪[ℚ_[p]] {(p : 𝒪[ℚ_[p]])}) := by
  have hlen := polyOK_length hok
  have hp := (Fact.out : p.Prime)
  refine (monicPoly_monic (natι p) phi).isEisensteinAt_of_mem_of_notMem
    ((Ideal.span_singleton_eq_top.not).2 PadicFields.Qp.irreducible_p.not_isUnit) ?_ ?_
  · intro i hi
    rw [natDegree_monicPoly, hlen] at hi
    rw [Ideal.submodule_span_eq, Ideal.mem_span_singleton,
      coeff_monicPoly (natι p) Nat.cast_zero Nat.cast_one,
      List.getD_append _ _ _ _ (hlen ▸ hi), getD_of_lt _ _ (hlen ▸ hi)]
    exact Nat.cast_dvd_cast (natPolyOK_dvd hok (List.getElem_mem _))
  · rw [Ideal.submodule_span_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      coeff_monicPoly (natι p) Nat.cast_zero Nat.cast_one,
      List.getD_append _ _ _ _ (hlen ▸ polyOK_pos hok),
      pow_dvd_natCast_iff hp PadicFields.Qp.irreducible_p, pow_two]
    have h0 : phi.getD 0 0 = phi.headD 0 := by cases phi <;> rfl
    rw [h0]
    exact natPolyOK_head hok

theorem irreducible_monicPoly : Irreducible (monicPoly (natι p) phi) :=
  (isEisensteinAt_monicPoly hok).irreducible
    (Ideal.span_singleton_prime PadicFields.Qp.irreducible_p.ne_zero |>.2
      PadicFields.Qp.irreducible_p.prime)
    (monicPoly_monic (natι p) phi).isPrimitive
    (by rw [natDegree_monicPoly, polyOK_length hok]; exact polyOK_pos hok)

theorem irreducible_map_monicPoly :
    Irreducible ((monicPoly (natι p) phi).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p])) := by
  have : IsFractionRing 𝒪[ℚ_[p]] ℚ_[p] :=
    inferInstanceAs (IsFractionRing (valuation ℚ_[p]).valuationSubring ℚ_[p])
  exact ((monicPoly_monic (natι p) phi).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ_[p])).mp
    (irreducible_monicPoly hok)

/-- A listed polynomial has a root in the separable closure. -/
theorem exists_root : ∃ x : SeparableClosure ℚ_[p], aeval x (monicPoly (natι p) phi) = 0 := by
  have hirr := irreducible_map_monicPoly hok
  obtain ⟨x, hx⟩ := IsSepClosed.exists_aeval_eq_zero (SeparableClosure ℚ_[p])
    ((monicPoly (natι p) phi).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p]))
    (fun h => hirr.not_isUnit (isUnit_iff_degree_eq_zero.2 h)) hirr.separable
  exact ⟨x, by rwa [aeval_map_algebraMap] at hx⟩

end Eisenstein

/-! ### The field of a root -/

section Root

variable {phi : List ℕ} (hok : polyOK (natBase p c) c e phi = true) {x : SeparableClosure ℚ_[p]}
  (hx : aeval x (monicPoly (natι p) phi) = 0)

include hx in
theorem isIntegral_root : IsIntegral 𝒪[ℚ_[p]] x :=
  ⟨monicPoly (natι p) phi, monicPoly_monic (natι p) phi, by rwa [← aeval_def]⟩

include hok hx

theorem minpoly_field_eq :
    minpoly ℚ_[p] x = (monicPoly (natι p) phi).map (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_map_monicPoly hok)
    (by rwa [aeval_map_algebraMap]) ((monicPoly_monic (natι p) phi).map _)).symm

theorem minpoly_eq : minpoly 𝒪[ℚ_[p]] x = monicPoly (natι p) phi := by
  have : IsFractionRing 𝒪[ℚ_[p]] ℚ_[p] :=
    inferInstanceAs (IsFractionRing (valuation ℚ_[p]).valuationSubring ℚ_[p])
  apply Polynomial.map_injective (algebraMap 𝒪[ℚ_[p]] ℚ_[p]) (IsFractionRing.injective _ _)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] (isIntegral_root hx),
    minpoly_field_eq hok hx]

theorem isEisensteinAt_minpoly :
    (minpoly 𝒪[ℚ_[p]] x).IsEisensteinAt (Submodule.span 𝒪[ℚ_[p]] {(p : 𝒪[ℚ_[p]])}) := by
  rw [minpoly_eq hok hx]
  exact isEisensteinAt_monicPoly hok

theorem natDegree_minpoly : (minpoly 𝒪[ℚ_[p]] x).natDegree = e := by
  rw [minpoly_eq hok hx, natDegree_monicPoly, polyOK_length hok]

/-- `[ℚ_[p]⟮x⟯ : ℚ_[p]] = e`. -/
theorem finrank_adjoin : Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ = e := by
  rw [IntermediateField.adjoin.finrank (isIntegral_root hx).tower_top, minpoly_field_eq hok hx,
    (monicPoly_monic (natι p) phi).natDegree_map, natDegree_monicPoly, polyOK_length hok]

theorem isTotallyRamified_adjoin : MassFormula.IsTotallyRamified ℚ_[p]⟮x⟯ :=
  MassFormula.isTotallyRamified_adjoin PadicFields.Qp.irreducible_p (isIntegral_root hx)
    (isEisensteinAt_minpoly hok hx)

set_option synthInstance.maxHeartbeats 400000 in
-- The ring of integers is an `integralClosure` subtype, where instance search is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason: elaboration inside the `integralClosure` subtype.
/-- The ring of integers of `ℚ_[p]⟮x⟯` is a discrete valuation ring satisfying the hypotheses of the
checker's soundness theorem. -/
theorem exists_setting :
    ∃ _ : IsDiscreteValuationRing ↥(MassFormula.integers ℚ_[p]⟮x⟯),
      Setting (natBase p c) p c e 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮x⟯) (natι p) := by
  have hπ := PadicFields.Qp.irreducible_p (p := p)
  have hint := isIntegral_root hx
  have hei := isEisensteinAt_minpoly hok hx
  have hepos := polyOK_pos hok
  have := MassFormula.isDiscreteValuationRing_integers hπ hint hei
  set ξ := MassFormula.integralGen hint with hξ
  -- the root is a uniformizer
  have hξirr : Irreducible ξ :=
    (irreducible_iff_uniformizer ξ).2
      (IsLocalRing.eq_maximalIdeal (MassFormula.isMaximal_span_integralGen hπ hint hei)).symm
  have hξ1 : addVal ↥(MassFormula.integers ℚ_[p]⟮x⟯) ξ = 1 := addVal_uniformizer hξirr
  -- `p` has valuation `e`
  have hpe : addVal ↥(MassFormula.integers ℚ_[p]⟮x⟯)
      (algebraMap 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮x⟯) (p : 𝒪[ℚ_[p]])) = e := by
    have hspan := MassFormula.span_integralGen_pow_eq hπ hint hei
    rw [natDegree_minpoly hok hx, Ideal.span_singleton_pow,
      Ideal.span_singleton_eq_span_singleton] at hspan
    rw [← (addVal_eq_iff_associated _ _).2 hspan, addVal_pow, hξ1, nsmul_eq_mul, mul_one]
  -- the residue classes of `𝒪[ℚ_[p]]` are represented by `0, …, p - 1`
  have hresA : ∀ a : 𝒪[ℚ_[p]], ∃ n < p, (a - (n : 𝒪[ℚ_[p]])) ∈ 𝓂[ℚ_[p]] := fun a => by
    set z := PadicFields.Qp.residueFieldEquiv (IsLocalRing.residue 𝒪[ℚ_[p]] a) with hz
    refine ⟨z.val, ZMod.val_lt z, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff]
    apply PadicFields.Qp.residueFieldEquiv.injective
    rw [map_sub, map_sub, map_natCast, map_natCast, ← hz, ZMod.natCast_zmod_val, sub_self,
      map_zero]
  have hmodel : (natBase p c).Model p c 𝒪[ℚ_[p]] (natι p) :=
    natBase_model Fact.out hπ (Nat.zero_lt_of_lt (polyOK_prec hok)) fun a => by
      obtain ⟨n, hn, hmem⟩ := hresA a
      rw [PadicFields.Qp.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
      refine ⟨n, hn, ?_⟩
      rw [← addVal_uniformizer hπ]
      exact addVal_le_iff_dvd.2 hmem
  refine ⟨inferInstance, ⟨hmodel, fun a => ?_, hepos, fun b => ?_⟩⟩
  · -- ramification
    rcases eq_or_ne a 0 with rfl | ha
    · rw [map_zero, addVal_zero, addVal_zero, ENat.mul_top (by exact_mod_cast hepos.ne')]
    · obtain ⟨k, u, rfl⟩ := eq_unit_mul_pow_irreducible ha hπ
      rw [map_mul, map_pow, addVal_mul, addVal_pow, hpe, addVal_def' u hπ k,
        addVal_eq_zero_iff.2 (u.isUnit.map _), zero_add, nsmul_eq_mul, mul_comm]
  · -- residue classes
    obtain ⟨w, rfl⟩ := (MassFormula.adjoinRootEquiv hπ hint hei).surjective b
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective w
    have hQ : MassFormula.adjoinRootEquiv hπ hint hei (AdjoinRoot.mk _ Q) = aeval ξ Q := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, MassFormula.adjoinRootEquiv_root]
    rw [hQ]
    obtain ⟨n, hn, hmem⟩ := hresA (Q.coeff 0)
    refine ⟨n, by simp [natBase, hn], ?_⟩
    rw [PadicFields.Qp.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    have h1 : (1 : ℕ∞) ≤ addVal ↥(MassFormula.integers ℚ_[p]⟮x⟯)
        (aeval ξ Q - algebraMap 𝒪[ℚ_[p]] _ (Q.coeff 0)) := by
      have hd : ξ ∣ aeval ξ Q - algebraMap 𝒪[ℚ_[p]] _ (Q.coeff 0) := by
        simpa using map_dvd (aeval ξ) (X_dvd_sub_C (p := Q))
      rw [← hξ1]
      exact addVal_le_iff_dvd.2 hd
    have h2 : (1 : ℕ∞) ≤ addVal ↥(MassFormula.integers ℚ_[p]⟮x⟯)
        (algebraMap 𝒪[ℚ_[p]] _ (Q.coeff 0 - (n : 𝒪[ℚ_[p]]))) := by
      refine le_trans ?_ (addVal_le_iff_dvd.2 (map_dvd (algebraMap 𝒪[ℚ_[p]] _) hmem))
      rw [hpe]
      exact_mod_cast hepos
    have hsum : aeval ξ Q - algebraMap 𝒪[ℚ_[p]] ↥(MassFormula.integers ℚ_[p]⟮x⟯) (natι p n) =
        (aeval ξ Q - algebraMap 𝒪[ℚ_[p]] _ (Q.coeff 0)) +
          algebraMap 𝒪[ℚ_[p]] _ (Q.coeff 0 - (n : 𝒪[ℚ_[p]])) := by
      rw [map_sub]
      ring
    rw [hsum]
    exact (le_min h1 h2).trans ((addVal _).map_add _ _)

end Root

/-! ### Roots in the field, automorphisms and isomorphisms -/

section Field

/-- A root in `ℚ_[p]⟮x⟯` of a listed polynomial, as an element of the ring of integers. -/
def integralRoot {psi : List ℕ} {x : SeparableClosure ℚ_[p]} {y : ↥ℚ_[p]⟮x⟯}
    (hy : aeval y (monicPoly (natι p) psi) = 0) : ↥(MassFormula.integers ℚ_[p]⟮x⟯) :=
  ⟨y, ⟨monicPoly (natι p) psi, monicPoly_monic (natι p) psi, by rwa [← aeval_def]⟩⟩

theorem aeval_integralRoot {psi : List ℕ} {x : SeparableClosure ℚ_[p]} {y : ↥ℚ_[p]⟮x⟯}
    (hy : aeval y (monicPoly (natι p) psi) = 0) :
    aeval (integralRoot hy) (monicPoly (natι p) psi) = 0 := by
  apply Subtype.val_injective
  have h := aeval_algebraMap_apply (A := ↥(MassFormula.integers ℚ_[p]⟮x⟯)) (B := ↥ℚ_[p]⟮x⟯)
    (integralRoot hy) (monicPoly (natι p) psi)
  rw [show algebraMap ↥(MassFormula.integers ℚ_[p]⟮x⟯) ↥ℚ_[p]⟮x⟯ (integralRoot hy) = y from rfl,
    hy] at h
  exact h.symm

/-- If `psi` has no root in the ring of integers, it has no root in the field. -/
theorem not_exists_root_of_allRoots_eq_empty {psi : List ℕ} {x : SeparableClosure ℚ_[p]}
    (h : allRoots (natι p) ↥(MassFormula.integers ℚ_[p]⟮x⟯) psi = ∅) :
    ¬ ∃ y : ↥ℚ_[p]⟮x⟯, aeval y (monicPoly (natι p) psi) = 0 := by
  rintro ⟨y, hy⟩
  have hmem := mem_allRoots.2 (aeval_integralRoot hy)
  rw [h] at hmem
  exact absurd hmem (Finset.notMem_empty _)

/-- A `ℚ_[p]`-isomorphism `ℚ_[p]⟮y⟯ ≃ ℚ_[p]⟮x⟯` carries the generator to a root in `ℚ_[p]⟮x⟯` of
every polynomial over `𝒪[ℚ_[p]]` vanishing at `y`. -/
theorem aeval_algEquiv_gen {x y : SeparableClosure ℚ_[p]} {g : 𝒪[ℚ_[p]][X]}
    (hy : aeval y g = 0) (σ : ↥ℚ_[p]⟮y⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮x⟯) :
    aeval (σ (AdjoinSimple.gen ℚ_[p] y)) g = 0 := by
  have hgen : aeval (AdjoinSimple.gen ℚ_[p] y) g = 0 := by
    apply (algebraMap ↥ℚ_[p]⟮y⟯ (SeparableClosure ℚ_[p])).injective
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hy, map_zero]
  have h := aeval_algHom_apply (σ.toAlgHom.restrictScalars 𝒪[ℚ_[p]])
    (AdjoinSimple.gen ℚ_[p] y) g
  rw [hgen, map_zero] at h
  exact h

end Field

/-! ### What a successful check says about the fields -/

section Check

variable {fuel : ℕ} {listed : List (List ℕ)} {trie : Trie ℕ}
  (hlisted : ∀ j < listed.length, polyOK (natBase p c) c e (listed.getD j []) = true)
  (htrie : trieOK (natBase p c) c e listed trie = true) {w t : ℕ}
  (ht : t < listed.length) {x : SeparableClosure ℚ_[p]}
  (hx : aeval x (monicPoly (natι p) (listed.getD t [])) = 0)
  (h : checkTarget (natBase p c) c e fuel [id] trie listed w t = true)

include hlisted htrie ht hx h

/-- **Non-isomorphism from the check.** If the check of the listed polynomial `t` succeeds, the
field of a root of another listed polynomial `j` is not isomorphic to the field of a root of
`t`. -/
theorem isEmpty_algEquiv_of_checkTarget {j : ℕ} (hj : j < listed.length) (hjt : j ≠ t)
    {y : SeparableClosure ℚ_[p]}
    (hy : aeval y (monicPoly (natι p) (listed.getD j [])) = 0) :
    IsEmpty (↥ℚ_[p]⟮y⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮x⟯) := by
  obtain ⟨_, hs⟩ := exists_setting (hlisted t ht) hx
  exact ⟨fun σ => not_exists_root_of_allRoots_eq_empty
    ((checkTarget_sound_id hs hlisted htrie ht
      (aeval_integralRoot (aeval_algEquiv_gen hx AlgEquiv.refl)) h).2 j hj hjt)
    ⟨_, aeval_algEquiv_gen hy σ⟩⟩

set_option synthInstance.maxHeartbeats 400000 in
-- The ring of integers is an `integralClosure` subtype, where instance search is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason: elaboration inside the `integralClosure` subtype.
/-- **The automorphism bound from the check.** If `checkTarget … w t` succeeds, the field of a
root of the listed polynomial `t` has at most `w` automorphisms. -/
theorem w_le_of_checkTarget : MassFormula.w ℚ_[p]⟮x⟯ ≤ w := by
  classical
  obtain ⟨inst, hs⟩ := exists_setting (hlisted t ht) hx
  have hcard := (checkTarget_sound_id hs hlisted htrie ht
    (aeval_integralRoot (aeval_algEquiv_gen hx AlgEquiv.refl)) h).1
  refine le_trans ?_ hcard
  -- an automorphism is determined by the image of the generator, a root in the ring of integers
  let f : (↥ℚ_[p]⟮x⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮x⟯) →
      {b // b ∈ allRoots (natι p) ↥(MassFormula.integers ℚ_[p]⟮x⟯) (listed.getD t [])} :=
    fun σ => ⟨integralRoot (aeval_algEquiv_gen hx σ),
      mem_allRoots.2 (aeval_integralRoot (aeval_algEquiv_gen hx σ))⟩
  have hf : Function.Injective f := by
    intro σ τ hστ
    have hgen : σ (AdjoinSimple.gen ℚ_[p] x) = τ (AdjoinSimple.gen ℚ_[p] x) :=
      congrArg (fun b => (b.1 : ↥ℚ_[p]⟮x⟯)) hστ
    apply AlgEquiv.coe_toAlgHom_injective
    exact (IntermediateField.adjoin.powerBasis (isIntegral_root hx).tower_top).algHom_ext
      (by rw [IntermediateField.adjoin.powerBasis_gen]; exact hgen)
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card (α := {b // b ∈ allRoots _ _ _}), Fintype.card_coe] at this

end Check

/-! ### A whole class -/

omit [Fact p.Prime] in
theorem polyOK_of_classOK {listed : List (List ℕ)} {ws : List ℕ}
    (h : classOK (natBase p c) p 1 c e listed ws = true) {j : ℕ} (hj : j < listed.length) :
    polyOK (natBase p c) c e (listed.getD j []) = true := by
  simp only [classOK, Bool.and_eq_true, List.all_eq_true] at h
  rw [getD_of_lt _ _ hj]
  exact h.1.2 _ (List.getElem_mem _)

omit [Fact p.Prime] in
theorem length_of_classOK {listed : List (List ℕ)} {ws : List ℕ}
    (h : classOK (natBase p c) p 1 c e listed ws = true) : ws.length = listed.length := by
  simp only [classOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

/-- **The checker's verdict on a class of totally ramified fields.** Let the list `listed` of
Eisenstein polynomials of degree `e` with claimed automorphism counts `ws` pass `classOK` and
`checkTargets`, with a trie accepted by `trieOK`. Then for every listed polynomial `t` and every
root `x` of it in the separable
closure of `ℚ_[p]`: the field `ℚ_[p]⟮x⟯` is totally ramified of degree `e`, has at most `ws[t]`
automorphisms, and is not isomorphic to the field of a root of any other listed polynomial. -/
theorem class_sound {fuel : ℕ} {listed : List (List ℕ)} {ws : List ℕ} {trie : Trie ℕ}
    (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (htrie : trieOK (natBase p c) c e listed trie = true)
    (hcheck : checkTargets (natBase p c) c e fuel [id] trie listed 0 ws = true) {t : ℕ}
    (ht : t < listed.length)
    {x : SeparableClosure ℚ_[p]} (hx : aeval x (monicPoly (natι p) (listed.getD t [])) = 0) :
    Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ = e ∧ MassFormula.IsTotallyRamified ℚ_[p]⟮x⟯ ∧
      MassFormula.w ℚ_[p]⟮x⟯ ≤ ws.getD t 0 ∧
      ∀ j < listed.length, j ≠ t → ∀ y : SeparableClosure ℚ_[p],
        aeval y (monicPoly (natι p) (listed.getD j [])) = 0 →
          IsEmpty (↥ℚ_[p]⟮y⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮x⟯) := by
  have hlisted : ∀ j < listed.length, polyOK (natBase p c) c e (listed.getD j []) = true :=
    fun j hj => polyOK_of_classOK hclass hj
  have h := checkTarget_of_checkTargets hcheck t (by rw [length_of_classOK hclass]; exact ht)
  rw [Nat.zero_add] at h
  exact ⟨finrank_adjoin (hlisted t ht) hx, isTotallyRamified_adjoin (hlisted t ht) hx,
    w_le_of_checkTarget hlisted htrie ht hx h,
    fun j hj hjt y hy => isEmpty_algEquiv_of_checkTarget hlisted htrie ht hx h hj hjt hy⟩

end Enumeration

end
