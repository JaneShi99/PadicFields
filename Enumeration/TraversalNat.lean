import Enumeration.TraversalTree
import Enumeration.CompositeDegree

/-!
# Classes over `ℤ_p` (`f = 1`) checked by any sound leaf function

A class of totally ramified fields over `ℚ_[p]` is proved complete from two facts: the list passes
`classOK`, and `NatClassBound` holds (the conclusion of `checkTarget_sound_id` for every listed
field). This file proves `NatClassBound` from any leaf function satisfying `LeafSound`
(`Enumeration/TraversalTree.lean`), and the class theorems from `NatClassBound`.

* `natClassBound_of_checkTargetsBy`: a sound leaf function that passes `checkTargetsBy` gives
  `NatClassBound`; `natClassBound_of_checkTargets`: the same for the old checker.
* `class_sound_nb`, `complete_nb`, `complete_sigma_nb`, `complete_tot_nb`,
  `isCompleteClass_tot_nb`, `isCompleteList_prime_nb`: the versions of `class_sound`, `complete`,
  `complete_sigma`, `complete_tot`, `isCompleteClass_tot`, `isCompleteList_prime` taking
  `NatClassBound` in place of a trie and a run of `checkTargets`.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula
open scoped ENNReal

namespace Enumeration

variable {p : ℕ} [Fact p.Prime] {c e : ℕ}

/-- What a method proves about a class over `ℤ_p` (`f = 1`): the conclusion of
`checkTarget_sound_id` for every field of the list, in every setting over `𝒪[ℚ_[p]]`. -/
def NatClassBound (p : ℕ) [Fact p.Prime] (c e : ℕ) (listed : List (List ℕ)) (ws : List ℕ) :
    Prop :=
  ∀ t < listed.length, ∀ (B : Type) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra 𝒪[ℚ_[p]] B], Setting (natBase p c) p c e 𝒪[ℚ_[p]] B (natι p) →
    ∀ π₀ : B, aeval π₀ (monicPoly (natι p) (listed.getD t [])) = 0 →
      (allRoots (natι p) B (listed.getD t [])).card ≤ ws.getD t 0 ∧
      ∀ j < listed.length, j ≠ t → allRoots (natι p) B (listed.getD j []) = ∅

/-- **`NatClassBound` from a sound leaf function.** If the list passes `classOK` and the run of
`checkTargetsBy` with a sound leaf function and the trivial list of twists succeeds, then
`NatClassBound` holds. -/
theorem natClassBound_of_checkTargetsBy {listed : List (List ℕ)} {ws : List ℕ}
    {leaves : ℕ → List ℕ → Option (List ℕ)}
    (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (hF : LeafSound (natBase p c) p c e listed leaves)
    (hcheck : checkTargetsBy leaves [id] listed 0 ws = true) :
    NatClassBound p c e listed ws := by
  intro t ht B _ _ _ _ hs π₀ hroot
  have h := checkTargetBy_of_checkTargetsBy hcheck t (by rw [classOK_length hclass]; exact ht)
  rw [Nat.zero_add] at h
  obtain ⟨Ls, h1, h2, h3⟩ := checkTargetBy_elim h
  obtain ⟨L, rfl, hL⟩ : ∃ L, Ls = [L] ∧ leaves t (listed.getD t []) = some L := by
    cases h1 with
    | cons hL htl =>
      cases htl
      exact ⟨_, rfl, by simpa using hL⟩
  have hok := classOK_polyOK hclass ht
  have hinv : (p : B) ^ c ∣ π₀ ^ e +
      evalL (fun a => algebraMap 𝒪[ℚ_[p]] B (natι p a)) π₀ (listed.getD t []) := by
    rw [aeval_monicPoly, polyOK_length hok] at hroot
    rw [hroot]
    exact dvd_zero _
  have key := fun j (hj : j < listed.length) =>
    hF 𝒪[ℚ_[p]] B (natι p) hs t _ π₀ (polyOK_ok hok) (addVal_root_eq_one hs hok hroot) hinv L hL
      j hj
  have hw : L.length = ws.getD t 0 := by simpa using h3
  refine ⟨(key t ht).trans (hw ▸ List.count_le_length), fun j hj hjt => ?_⟩
  have hcount : L.count j = 0 :=
    List.count_eq_zero.2 fun hmem => hjt (h2 L (by simp) j hmem)
  exact Finset.card_eq_zero.1 (Nat.le_zero.1 (hcount ▸ key j hj))

/-- **`NatClassBound` from the old checker.** -/
theorem natClassBound_of_checkTargets {fuel : ℕ} {listed : List (List ℕ)} {ws : List ℕ}
    {trie : Trie ℕ} (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (htrie : trieOK (natBase p c) c e listed trie = true)
    (hcheck : checkTargets (natBase p c) c e fuel [id] trie listed 0 ws = true) :
    NatClassBound p c e listed ws :=
  natClassBound_of_checkTargetsBy hclass
    (leafSound_rootLeaves (fun _ hj => classOK_polyOK hclass hj) htrie)
    (by rwa [← checkTargets_eq_by])

/-! ### What `NatClassBound` says about the fields -/

section Bound

variable {listed : List (List ℕ)} {ws : List ℕ}
  (hclass : classOK (natBase p c) p 1 c e listed ws = true)
  (hb : NatClassBound p c e listed ws) {t : ℕ} (ht : t < listed.length)
  {x : SeparableClosure ℚ_[p]} (hx : aeval x (monicPoly (natι p) (listed.getD t [])) = 0)

include hclass hb ht hx

/-- **Non-isomorphism from the bound.** The field of a root of another listed polynomial `j` is
not isomorphic to the field of a root of `t`. -/
theorem isEmpty_algEquiv_of_natClassBound {j : ℕ} (hj : j < listed.length) (hjt : j ≠ t)
    {y : SeparableClosure ℚ_[p]}
    (hy : aeval y (monicPoly (natι p) (listed.getD j [])) = 0) :
    IsEmpty (↥ℚ_[p]⟮y⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮x⟯) := by
  obtain ⟨_, hs⟩ := exists_setting (polyOK_of_classOK hclass ht) hx
  exact ⟨fun σ => not_exists_root_of_allRoots_eq_empty
    ((hb t ht _ hs _ (aeval_integralRoot (aeval_algEquiv_gen hx AlgEquiv.refl))).2 j hj hjt)
    ⟨_, aeval_algEquiv_gen hy σ⟩⟩

set_option synthInstance.maxHeartbeats 400000 in
-- The ring of integers is an `integralClosure` subtype, where instance search is expensive.
set_option maxHeartbeats 2000000 in
-- Same reason: elaboration inside the `integralClosure` subtype.
/-- **The automorphism bound from the bound.** The field of a root of the listed polynomial `t`
has at most `ws[t]` automorphisms. -/
theorem w_le_of_natClassBound : MassFormula.w ℚ_[p]⟮x⟯ ≤ ws.getD t 0 := by
  classical
  obtain ⟨inst, hs⟩ := exists_setting (polyOK_of_classOK hclass ht) hx
  have hcard := (hb t ht _ hs _ (aeval_integralRoot (aeval_algEquiv_gen hx AlgEquiv.refl))).1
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

end Bound

/-- **A class of totally ramified fields with `NatClassBound`.** Let the list `listed` of
Eisenstein polynomials of degree `e` with claimed automorphism counts `ws` pass `classOK` and
satisfy `NatClassBound`. Then for every listed polynomial `t` and every root `x` of it in the
separable closure of `ℚ_[p]`: the field `ℚ_[p]⟮x⟯` is totally ramified of degree `e`, has at
most `ws[t]` automorphisms, and is not isomorphic to the field of a root of any other listed
polynomial. -/
theorem class_sound_nb {listed : List (List ℕ)} {ws : List ℕ}
    (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (hb : NatClassBound p c e listed ws) {t : ℕ} (ht : t < listed.length)
    {x : SeparableClosure ℚ_[p]} (hx : aeval x (monicPoly (natι p) (listed.getD t [])) = 0) :
    Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ = e ∧ MassFormula.IsTotallyRamified ℚ_[p]⟮x⟯ ∧
      MassFormula.w ℚ_[p]⟮x⟯ ≤ ws.getD t 0 ∧
      ∀ j < listed.length, j ≠ t → ∀ y : SeparableClosure ℚ_[p],
        aeval y (monicPoly (natι p) (listed.getD j [])) = 0 →
          IsEmpty (↥ℚ_[p]⟮y⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮x⟯) :=
  ⟨finrank_adjoin (polyOK_of_classOK hclass ht) hx,
    isTotallyRamified_adjoin (polyOK_of_classOK hclass ht) hx,
    w_le_of_natClassBound hclass hb ht hx,
    fun _ hj hjt _ hy => isEmpty_algEquiv_of_natClassBound hclass hb ht hx hj hjt hy⟩

/-! ### Completeness of a class -/

section Complete

variable {listed : List (List ℕ)} {ws : List ℕ}

/-- **Completeness of a totally ramified class with `NatClassBound`.** If the list `listed` of
Eisenstein polynomials of degree `e` over `ℚ_[p]`, with claimed automorphism counts `ws`, passes
`classOK` and satisfies `NatClassBound`, then every totally ramified extension of `ℚ_[p]` of
degree `e` inside the separable closure is isomorphic to the field `ℚ_[p]⟮root t⟯` of exactly one
listed polynomial `t`. -/
theorem complete_nb (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (hb : NatClassBound p c e listed ws)
    (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) (hE : E ∈ partition ℚ_[p] e 1) :
    ∃! t, t < listed.length ∧ Nonempty (E ≃ₐ[ℚ_[p]] ℚ_[p]⟮root p c e listed t⟯) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hlisted : ∀ j < listed.length, polyOK (natBase p c) c e (listed.getD j []) = true :=
    fun j hj => polyOK_of_classOK hclass hj
  have hlen := length_of_classOK hclass
  have hroot : ∀ t < listed.length,
      aeval (root p c e listed t) (monicPoly (natι p) (listed.getD t [])) = 0 :=
    fun t ht => aeval_root (hlisted t ht)
  have hsound := fun t (ht : t < listed.length) => class_sound_nb hclass hb ht (hroot t ht)
  have hepos : 0 < e := by
    simp only [classOK, Bool.and_eq_true, decide_eq_true_eq] at hclass
    exact lt_of_lt_of_le two_pos hclass.1.1.1
  -- isomorphic fields of listed polynomials come from the same polynomial
  have hinj : ∀ t < listed.length, ∀ s < listed.length,
      Nonempty (↥ℚ_[p]⟮root p c e listed t⟯ ≃ₐ[ℚ_[p]] ↥ℚ_[p]⟮root p c e listed s⟯) → t = s := by
    intro t ht s hs ⟨σ⟩
    by_contra hts
    exact ((hsound s hs).2.2.2 t ht hts _ (hroot t ht)).false σ
  set F : ℕ → IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]) :=
    fun t => ℚ_[p]⟮root p c e listed t⟯ with hF
  set C := (Finset.range listed.length).image F with hCdef
  have hCm : ∀ M ∈ C, M ∈ partition ℚ_[p] e 1 := by
    intro M hM
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
    rw [Finset.mem_range] at ht
    have hfr := (hsound t ht).1
    have : FiniteDimensional ℚ_[p] ↥(F t) :=
      Module.finite_of_finrank_pos (by rw [hfr]; exact hepos)
    exact ⟨by rw [mul_one]; exact hfr,
      (isTotallyRamified_iff_inertiaDeg_eq_one (F t)).1 (hsound t ht).2.1⟩
  have hC : ∀ M ∈ C, ∀ M' ∈ C, Nonempty (M ≃ₐ[ℚ_[p]] M') → M = M' := by
    intro M hM M' hM' hiso
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hM'
    rw [Finset.mem_range] at ht hs
    rw [hinj t ht s hs hiso]
  have hFinj : ∀ t ∈ Finset.range listed.length, ∀ s ∈ Finset.range listed.length,
      F t = F s → t = s := by
    intro t ht s hs hts
    rw [Finset.mem_range] at ht hs
    exact hinj t ht s hs ⟨IntermediateField.equivOfEq hts⟩
  -- the weights of the listed fields are at least the checker's weights
  have hmassOK : massOK p 1 e ws (listed.map (discExp (natBase p c) c e)) = true := by
    simp only [classOK, Bool.and_eq_true] at hclass
    exact hclass.2
  have hsum : 1 / (((1 : ℕ) : ℝ≥0∞) * (q ℚ_[p] : ℝ≥0∞) ^ (1 * (e - 1))) ≤
      ∑ M ∈ C, 1 / ((w M : ℝ≥0∞) * (q ℚ_[p] : ℝ≥0∞) ^ d M) := by
    rw [Finset.sum_image hFinj, PadicFields.Qp.q_eq, one_mul,
      ← weightSum_eq_of_massOK hp.ne_zero one_ne_zero hmassOK,
      weightSum_eq_sum p ws _ (by rw [hlen, List.length_map]), hlen]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hw := (hsound t ht).2.2.1
    have hd := d_le_discExp (hlisted t ht) (hroot t ht)
    have hDt : (listed.map (discExp (natBase p c) c e)).getD t 0 =
        discExp (natBase p c) c e (listed.getD t []) := by
      rw [getD_of_lt _ _ (by simpa using ht), List.getElem_map, ← getD_of_lt _ [] ht]
    rw [hDt]
    refine ENNReal.div_le_div_left (mul_le_mul' (Nat.cast_le.2 hw) ?_) _
    exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hd
  have key := existsUnique_of_le_sum_partition e 1 hepos C hCm hC hsum E hE
  obtain ⟨M, ⟨hM, hiso⟩, -⟩ := key
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
  rw [Finset.mem_range] at ht
  refine ⟨t, ⟨ht, hiso⟩, fun s ⟨hs, ⟨τ⟩⟩ => ?_⟩
  obtain ⟨σ⟩ := hiso
  exact hinj s hs t ht ⟨τ.symm.trans σ⟩

/-- **Completeness of a totally ramified class with `NatClassBound`**, for `MassFormula.sigma`:
every totally ramified extension of `ℚ_[p]` of degree `e` is isomorphic to the field of exactly
one listed polynomial. -/
theorem complete_sigma_nb {listed : List (List ℕ)} {ws : List ℕ}
    (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (hb : NatClassBound p c e listed ws)
    (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) (hE : E ∈ sigma ℚ_[p] e) :
    ∃! t, t < listed.length ∧ Nonempty (E ≃ₐ[ℚ_[p]] ℚ_[p]⟮root p c e listed t⟯) := by
  have hepos : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have : FiniteDimensional ℚ_[p] ↥E :=
    Module.finite_of_finrank_pos (by rw [hE.1]; exact hepos)
  exact complete_nb hclass hb E
    ⟨by rw [mul_one]; exact hE.1, (isTotallyRamified_iff_inertiaDeg_eq_one E).1 hE.2⟩

/-- **Completeness of a totally ramified class with `NatClassBound`**, in terms of generators:
every extension of `ℚ_[p]` of degree `e` and residue degree `1` inside the separable closure is
generated by a root of exactly one listed polynomial. -/
theorem complete_tot_nb (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (hb : NatClassBound p c e listed ws)
    (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])) (hE : E ∈ partition ℚ_[p] e 1) :
    ∃! t, t < listed.length ∧ ∃ x : SeparableClosure ℚ_[p],
      aeval x (monicPoly (natι p) (listed.getD t [])) = 0 ∧ E = ℚ_[p]⟮x⟯ := by
  have he : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have hfr : Module.finrank ℚ_[p] ↥E = e := by rw [hE.1, mul_one]
  have : FiniteDimensional ℚ_[p] ↥E := Module.finite_of_finrank_pos (by rw [hfr]; exact he)
  obtain ⟨t, ⟨ht, ⟨σ⟩⟩, -⟩ := complete_nb hclass hb E hE
  have hok := polyOK_of_classOK hclass ht
  have hx := aeval_algEquiv_gen_val (aeval_root hok) σ.symm
  have hEx : E = ℚ_[p]⟮((σ.symm (AdjoinSimple.gen ℚ_[p] (root p c e listed t)) : ↥E) :
      SeparableClosure ℚ_[p])⟯ :=
    (IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 (σ.symm _).2)
      (by rw [finrank_adjoin hok hx, hfr])).symm
  refine ⟨t, ⟨ht, _, hx, hEx⟩, ?_⟩
  rintro s ⟨hs, y, hy, hEy⟩
  by_contra hst
  exact ((class_sound_nb hclass hb ht hx).2.2.2 s hs hst y hy).false
    (IntermediateField.equivOfEq (hEy.symm.trans hEx))

/-- **A class with residue degree `1`** with `NatClassBound`; the unramified polynomial is
`t + a`. -/
theorem isCompleteClass_tot_nb (a : ℕ) {listed : List (List ℕ)} {ws : List ℕ}
    (hclass : classOK (natBase p c) p 1 c e listed ws = true)
    (hb : NatClassBound p c e listed ws) :
    IsCompleteClass p e 1 (listed.map fun phi => Entry.ofNat [a] (phi.map fun b => [b])) := by
  have hget : ∀ t, t < listed.length →
      (listed.map fun phi => Entry.ofNat [a] (phi.map fun b => [b])).getD t ([], []) =
        Entry.ofNat [a] ((listed.getD t []).map fun b => [b]) := fun t ht => by
    rw [getD_of_lt _ _ (by simpa using ht), List.getElem_map, getD_of_lt _ _ ht]
  have he : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  constructor
  · intro t ht E hE
    rw [List.length_map] at ht
    rw [hget t ht, isGenerated_tot_iff] at hE
    obtain ⟨x, hx, rfl⟩ := hE
    have h := class_sound_nb hclass hb ht hx
    have : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮x⟯ :=
      Module.finite_of_finrank_pos (by rw [h.1]; exact he)
    exact ⟨by rw [mul_one]; exact h.1, (isTotallyRamified_iff_inertiaDeg_eq_one _).1 h.2.1⟩
  · intro E hE
    obtain ⟨t, ⟨ht, h⟩, huniq⟩ := complete_tot_nb hclass hb E hE
    refine ⟨t, ⟨by simpa using ht, by rw [hget t ht, isGenerated_tot_iff]; exact h⟩, ?_⟩
    rintro s ⟨hs, hgen⟩
    rw [List.length_map] at hs
    rw [hget s hs, isGenerated_tot_iff] at hgen
    exact huniq s ⟨hs, hgen⟩

end Complete

/-! ### The extensions of prime degree -/

section Prime

variable {n : ℕ} {nuR : List ℕ} {listed : List (List ℕ)} {ws : List ℕ}

/-- A root of any polynomial of the list generates an extension of degree `n` (from `classOK`
alone). -/
theorem finrank_adjoin_prime_nb (hirr : Irreducible (nuBar p nuR)) (hnu : nuR.length = n)
    (hclass : classOK (natBase p c) p 1 c n listed ws = true) {i : ℕ}
    (hi : i < (nuR.reverse :: listed).length) {x : SeparableClosure ℚ_[p]}
    (hx : aeval x (monicPoly (natι p) ((nuR.reverse :: listed).getD i [])) = 0) :
    Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ = n := by
  rcases i with _ | t
  · rw [List.getD_cons_zero] at hx
    rw [← hnu]
    exact finrank_adjoin_zeta hirr hx
  · rw [List.getD_cons_succ] at hx
    exact finrank_adjoin (polyOK_of_classOK hclass (by simpa using hi)) hx

/-- The field of a root of a listed Eisenstein polynomial has residue degree `1` (from `classOK`
alone). -/
theorem inertiaDeg_adjoin_listed_nb (hclass : classOK (natBase p c) p 1 c n listed ws = true)
    {t : ℕ} (ht : t < listed.length) {x : SeparableClosure ℚ_[p]}
    (hx : aeval x (monicPoly (natι p) (listed.getD t [])) = 0) :
    (maximalIdealAbove ℚ_[p]⟮x⟯).inertiaDeg 𝒪[ℚ_[p]] = 1 := by
  have hok := polyOK_of_classOK hclass ht
  have hpos : 0 < n := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have : FiniteDimensional ℚ_[p] ↥ℚ_[p]⟮x⟯ :=
    Module.finite_of_finrank_pos (by rw [finrank_adjoin hok hx]; exact hpos)
  exact (isTotallyRamified_iff_inertiaDeg_eq_one ℚ_[p]⟮x⟯).1 (isTotallyRamified_adjoin hok hx)

variable (hn : n.Prime) (hirr : Irreducible (nuBar p nuR)) (hnu : nuR.length = n)
  (hclass : classOK (natBase p c) p 1 c n listed ws = true)
  (hb : NatClassBound p c n listed ws)

include hn hirr hnu hclass hb

/-- Roots of two different polynomials of the list generate different fields. -/
theorem index_eq_of_adjoin_eq_nb {i j : ℕ} (hi : i < (nuR.reverse :: listed).length)
    (hj : j < (nuR.reverse :: listed).length) {x y : SeparableClosure ℚ_[p]}
    (hx : aeval x (monicPoly (natι p) ((nuR.reverse :: listed).getD i [])) = 0)
    (hy : aeval y (monicPoly (natι p) ((nuR.reverse :: listed).getD j [])) = 0)
    (h : ℚ_[p]⟮x⟯ = ℚ_[p]⟮y⟯) : i = j := by
  rcases i with _ | t <;> rcases j with _ | s
  · rfl
  · -- residue degrees `n` and `1`
    rw [List.getD_cons_zero] at hx
    rw [List.getD_cons_succ] at hy
    have hfx := inertiaDeg_adjoin_zeta hirr hx
    rw [h, inertiaDeg_adjoin_listed_nb hclass (by simpa using hj) hy, hnu] at hfx
    exact absurd hfx.symm hn.one_lt.ne'
  · rw [List.getD_cons_succ] at hx
    rw [List.getD_cons_zero] at hy
    have hfy := inertiaDeg_adjoin_zeta hirr hy
    rw [← h, inertiaDeg_adjoin_listed_nb hclass (by simpa using hi) hx, hnu] at hfy
    exact absurd hfy.symm hn.one_lt.ne'
  · rw [List.getD_cons_succ] at hx hy
    by_contra hts
    have hts' : s ≠ t := fun hst => hts (by rw [hst])
    exact ((class_sound_nb hclass hb (by simpa using hi) hx).2.2.2 s (by simpa using hj)
      hts' y hy).false (IntermediateField.equivOfEq h.symm)

/-- **The extensions of prime degree with `NatClassBound`.** Let `n` be prime, `ν` a monic
polynomial of degree `n` irreducible modulo `p`, and `listed` a list of Eisenstein polynomials of
degree `n` passing `classOK` and satisfying `NatClassBound`. Then every extension of `ℚ_[p]` of
degree `n` inside the separable closure is generated by a root of exactly one polynomial of the
list `nuR.reverse :: listed`. -/
theorem complete_prime_nb (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]))
    (hE : Module.finrank ℚ_[p] E = n) :
    ∃! i, i < (nuR.reverse :: listed).length ∧ ∃ x : SeparableClosure ℚ_[p],
      aeval x (monicPoly (natι p) ((nuR.reverse :: listed).getD i [])) = 0 ∧ E = ℚ_[p]⟮x⟯ := by
  have : FiniteDimensional ℚ_[p] ↥E := Module.finite_of_finrank_pos (by rw [hE]; exact hn.pos)
  have hef := ramificationIdx_mul_inertiaDeg E
  rw [hE] at hef
  have hex : ∃ i, i < (nuR.reverse :: listed).length ∧ ∃ x : SeparableClosure ℚ_[p],
      aeval x (monicPoly (natι p) ((nuR.reverse :: listed).getD i [])) = 0 ∧ E = ℚ_[p]⟮x⟯ := by
    rcases (Nat.dvd_prime hn).1 (Dvd.intro_left _ hef) with hf | hf
    · -- residue degree `1`: a totally ramified extension
      obtain ⟨t, ⟨ht, ⟨σ⟩⟩, -⟩ := complete_nb hclass hb E ⟨by rw [mul_one]; exact hE, hf⟩
      have hok := polyOK_of_classOK hclass ht
      have hx := aeval_algEquiv_gen_val (aeval_root hok) σ.symm
      refine ⟨t + 1, by simpa using ht, _, by rw [List.getD_cons_succ]; exact hx, ?_⟩
      refine (IntermediateField.eq_of_le_of_finrank_eq
        (adjoin_simple_le_iff.2 (σ.symm _).2) ?_).symm
      rw [finrank_adjoin hok hx, hE]
    · -- residue degree `n`: the unramified extension
      obtain ⟨ζ, hζ⟩ := exists_root_nuPoly hirr
      exact ⟨0, by simp, ζ, by rw [List.getD_cons_zero]; exact hζ,
        eq_adjoin_zeta_of_mem_partition hirr hζ ⟨by rw [one_mul, hnu]; exact hE, by rw [hnu, hf]⟩⟩
  obtain ⟨i, hi, x, hx, rfl⟩ := hex
  refine ⟨i, ⟨hi, x, hx, rfl⟩, ?_⟩
  rintro j ⟨hj, y, hy, hEy⟩
  exact index_eq_of_adjoin_eq_nb hn hirr hnu hclass hb hj hi hy hx hEy.symm

end Prime

/-- **The extensions of prime degree with `NatClassBound`**, as a complete list: the unramified
polynomial followed by the Eisenstein polynomials of the class. -/
theorem isCompleteList_prime_nb {n : ℕ} {nuR : List ℕ} {listed : List (List ℕ)} {ws : List ℕ}
    (hn : n.Prime) (hirr : Irreducible (nuBar p nuR)) (hnu : nuR.length = n)
    (hclass : classOK (natBase p c) p 1 c n listed ws = true)
    (hb : NatClassBound p c n listed ws) : IsCompleteList p n (nuR.reverse :: listed) :=
  ⟨fun _ hi _ hx => finrank_adjoin_prime_nb hirr hnu hclass hi hx,
    complete_prime_nb hn hirr hnu hclass hb⟩

end Enumeration

end
