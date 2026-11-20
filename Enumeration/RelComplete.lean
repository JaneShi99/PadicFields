import Enumeration.RelDiscriminant
import Enumeration.Complete

/-!
# Completeness of a class with residue degree `f > 1`

Let `ν` of degree `f` be accepted by `irredOK`, with conjugates accepted by `conjOK`, and let a
list of Eisenstein polynomials of degree `e` over `ℤ_p[ζ]` pass `classOK` and `checkTargets` for
the twists by the conjugates, with a trie accepted by `trieOK`.

* `relComplete`: every extension of `ℚ_[p]` of degree `e f` and residue degree `f` inside the
  separable closure (every member of `partition ℚ_[p] e f`) is `ℚ_[p]⟮ζ, x⟯` for a root `ζ` of
  `ν` and a root `x` of exactly one listed polynomial.

The fields of the listed polynomials are members of the partition, pairwise non-isomorphic, with
automorphism counts and discriminant exponents bounded by the checker's (`relClass_sound`,
`d_relField_le`); `massOK` says that the bounds sum to the mass `1 / (f q ^ (f (e - 1)))`, so
`existsUnique_of_le_sum_partition` applies.
-/

noncomputable section

open Polynomial ValuativeRel IntermediateField MassFormula GeneralMassFormula
open scoped ENNReal

namespace Enumeration

variable {p : ℕ} [Fact p.Prime] {c e : ℕ} {nuR : List ℕ}

/-! ### Roots in the separable closure -/

/-- A monic polynomial of positive degree over the ring of integers of a subfield has a root in
the separable closure, which is algebraically closed. -/
theorem exists_relRoot {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (ι : List ℕ → ↥(MassFormula.integers E)) (phi : List (List ℕ)) (hpos : 0 < phi.length) :
    ∃ x : SeparableClosure ℚ_[p], aeval x (monicPoly ι phi) = 0 := by
  have : IsAlgClosed (SeparableClosure ℚ_[p]) := IsSepClosed.isAlgClosed_of_perfectField _
  have hmon : ((monicPoly ι phi).map
      (algebraMap ↥(MassFormula.integers E) (SeparableClosure ℚ_[p]))).Monic :=
    (monicPoly_monic ι phi).map _
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root ((monicPoly ι phi).map
    (algebraMap ↥(MassFormula.integers E) (SeparableClosure ℚ_[p]))) (by
      rw [degree_eq_natDegree hmon.ne_zero, (monicPoly_monic ι phi).natDegree_map,
        natDegree_monicPoly]
      exact_mod_cast hpos.ne')
  exact ⟨x, by rwa [IsRoot.def, eval_map, ← aeval_def] at hx⟩

/-- The value of a listed polynomial over `ℤ_p[ζ]`, in the separable closure. -/
theorem aeval_monicPoly_grι {ζ : SeparableClosure ℚ_[p]} (hζ : aeval ζ (nuPoly p nuR) = 0)
    (x : SeparableClosure ℚ_[p]) (phi : List (List ℕ)) :
    aeval x (monicPoly (grι hζ) phi) = x ^ phi.length +
      evalL (fun a => evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) ζ a) x phi := by
  rw [aeval_monicPoly]
  congr 2
  funext a
  exact intVal_grι hζ a

/-- A homomorphism from a subfield carries a root of a listed polynomial over `ℤ_p[z]` to a root
of the listed polynomial over `ℤ_p[τ z]`. -/
theorem relRoot_map {L : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p])}
    (τ : ↥L →+* SeparableClosure ℚ_[p]) {z y : ↥L} (phi : List (List ℕ))
    (h : (y : SeparableClosure ℚ_[p]) ^ phi.length + evalL (fun a =>
      evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) (z : SeparableClosure ℚ_[p]) a)
      (y : SeparableClosure ℚ_[p]) phi = 0) :
    τ y ^ phi.length +
      evalL (fun a => evalR (fun n : ℕ => (n : SeparableClosure ℚ_[p])) (τ z) a) (τ y) phi =
        0 := by
  have h1 : y ^ phi.length + evalL (fun a => evalR (fun n : ℕ => (n : ↥L)) z a) y phi = 0 := by
    apply (algebraMap ↥L (SeparableClosure ℚ_[p])).injective
    rw [map_add, map_pow, map_evalL, map_zero]
    simp only [map_evalR, map_natCast]
    exact h
  have h2 := congrArg τ h1
  rw [map_add, map_pow, map_evalL, map_zero] at h2
  simpa only [map_evalR, map_natCast] using h2

/-! ### Completeness -/

section Complete

variable {fuel : ℕ} {listed : List (List (List ℕ))} {ws : List ℕ} {trie : Trie (List ℕ)}
  {conjs : List (List ℕ)}

set_option synthInstance.maxHeartbeats 400000 in
-- Instance search in the `integralClosure` subtype is expensive.
set_option maxHeartbeats 4000000 in
-- Same reason, in a long proof.
/-- **Completeness of a class with residue degree `f`.** If `ν`, its conjugates and the list
`listed` of Eisenstein polynomials of degree `e` over `ℤ_p[ζ]`, with claimed automorphism counts
`ws`, pass the checker, then every extension of `ℚ_[p]` of degree `e f` and residue degree `f`
inside the separable closure is `ℚ_[p]⟮ζ, x⟯` for a root `ζ` of `ν` and a root `x` of exactly one
listed polynomial. -/
theorem relComplete (hirr : irredOK p nuR = true) (hconj : conjOK p c nuR conjs = true)
    (hclass : classOK (grBase p c nuR) (p ^ nuR.length) nuR.length c e listed ws = true)
    (htrie : trieOK (grBase p c nuR) c e listed trie = true)
    (hcheck : checkTargets (grBase p c nuR) c e fuel (conjs.map (twist (grBase p c nuR).ops))
      trie listed 0 ws = true)
    (E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]))
    (hE : E ∈ partition ℚ_[p] e nuR.length) :
    ∃! t, t < listed.length ∧ ∃ (ζ x : SeparableClosure ℚ_[p])
      (hζ : aeval ζ (nuPoly p nuR) = 0),
      aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0 ∧ E = relField ζ x := by
  classical
  have hp := (Fact.out : p.Prime)
  have hirr' := irreducible_of_irredOK hirr
  have hf := length_pos_of_irreducible hirr'
  have : NeZero nuR.length := ⟨hf.ne'⟩
  have he : 0 < e := lt_of_lt_of_le two_pos (classOK_two_le hclass)
  have hnu := nu_lt_of_conjOK hconj
  have hlisted : ∀ j < listed.length,
      polyOK (grBase p c nuR) c e (listed.getD j []) = true := fun j hj => classOK_polyOK hclass hj
  have hlen := classOK_length hclass
  -- chosen roots
  obtain ⟨ζ₀, hζ₀⟩ := exists_root_nuPoly hirr'
  have hex : ∀ t, ∃ x : SeparableClosure ℚ_[p], t < listed.length →
      aeval x (monicPoly (grι hζ₀) (listed.getD t [])) = 0 := by
    intro t
    by_cases ht : t < listed.length
    · obtain ⟨x, hx⟩ := exists_relRoot (grι hζ₀) (listed.getD t [])
        (by rw [polyOK_length (hlisted t ht)]; exact he)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose xs hxs using hex
  have hsound := fun t (ht : t < listed.length) =>
    relClass_sound hirr' hconj hclass htrie hcheck ht hζ₀ (hxs t ht)
  -- isomorphic fields of listed polynomials come from the same polynomial
  have hinj : ∀ t < listed.length, ∀ s < listed.length,
      Nonempty (↥(relField ζ₀ (xs t)) ≃ₐ[ℚ_[p]] ↥(relField ζ₀ (xs s))) → t = s := by
    intro t ht s hs ⟨σ⟩
    by_contra hts
    exact ((hsound s hs).2.2 t ht hts ζ₀ (xs t) hζ₀ (hxs t ht)).false σ
  set F : ℕ → IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]) :=
    fun t => relField ζ₀ (xs t) with hF
  set C := (Finset.range listed.length).image F with hCdef
  have hCm : ∀ M ∈ C, M ∈ partition ℚ_[p] e nuR.length := by
    intro M hM
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
    exact (hsound t (Finset.mem_range.1 ht)).1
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
  have hmassOK := classOK_massOK hclass
  have hsum : 1 / (((nuR.length : ℕ) : ℝ≥0∞) * (q ℚ_[p] : ℝ≥0∞) ^ (nuR.length * (e - 1))) ≤
      ∑ M ∈ C, 1 / ((w M : ℝ≥0∞) * (q ℚ_[p] : ℝ≥0∞) ^ d M) := by
    have hmass := weightSum_eq_of_massOK (p := p ^ nuR.length) (pow_ne_zero _ hp.ne_zero)
      hf.ne' hmassOK
    have hpow : ∀ k : ℕ, (((p ^ nuR.length : ℕ) : ℝ≥0∞)) ^ k =
        (p : ℝ≥0∞) ^ (nuR.length * k) := fun k => by
      push_cast
      rw [← pow_mul]
    rw [Finset.sum_image hFinj, PadicFields.Qp.q_eq, ← hpow, ← hmass,
      weightSum_eq_sum _ ws _ (by rw [hlen, List.length_map]), hlen]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hw := (hsound t ht).2.1
    have hd := d_relField_le he hnu hirr' hζ₀ (hlisted t ht) (hxs t ht)
    have hDt : (listed.map (discExp (grBase p c nuR) c e)).getD t 0 =
        discExp (grBase p c nuR) c e (listed.getD t []) := by
      rw [getD_of_lt _ _ (by simpa using ht), List.getElem_map, ← getD_of_lt _ [] ht]
    rw [hDt, hpow]
    refine ENNReal.div_le_div_left (mul_le_mul' (Nat.cast_le.2 hw) ?_) _
    exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hd
  obtain ⟨M, ⟨hM, ⟨σ⟩⟩, -⟩ := existsUnique_of_le_sum_partition e nuR.length he C hCm hC hsum E hE
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hM
  rw [Finset.mem_range] at ht
  have hfinE : FiniteDimensional ℚ_[p] ↥E :=
    Module.finite_of_finrank_pos (by rw [hE.1]; exact Nat.mul_pos he hf)
  -- the images of `ζ₀` and of the root under the isomorphism generate `E`
  set ζ : SeparableClosure ℚ_[p] := ((σ.symm (zetaRel ζ₀ (xs t)) : ↥E) : SeparableClosure ℚ_[p])
    with hζdef
  set x : SeparableClosure ℚ_[p] := ((σ.symm (xRel ζ₀ (xs t)) : ↥E) : SeparableClosure ℚ_[p])
    with hxdef
  have hζ : aeval ζ (nuPoly p nuR) = 0 :=
    aeval_algHom_val σ.symm.toAlgHom (v := zetaRel ζ₀ (xs t)) hζ₀
  have hx : aeval x (monicPoly (grι hζ) (listed.getD t [])) = 0 := by
    rw [aeval_monicPoly_grι]
    have h0 := hxs t ht
    rw [aeval_monicPoly_grι] at h0
    exact relRoot_map (E.val.toRingHom.comp σ.symm.toAlgHom.toRingHom)
      (z := zetaRel ζ₀ (xs t)) (y := xRel ζ₀ (xs t)) (listed.getD t []) h0
  have hEeq : E = relField ζ x := by
    refine (IntermediateField.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [show relField ζ x = IntermediateField.adjoin ℚ_[p] ({ζ} ∪ {x}) from
        IntermediateField.adjoin_adjoin_left ℚ_[p] {ζ} {x}, IntermediateField.adjoin_le_iff]
      rintro v (hv | hv)
      · rw [Set.mem_singleton_iff.1 hv]
        exact (σ.symm (zetaRel ζ₀ (xs t))).2
      · rw [Set.mem_singleton_iff.1 hv]
        exact (σ.symm (xRel ζ₀ (xs t))).2
    · rw [(mem_partition_relField he hnu hirr' hζ (hlisted t ht) hx).1, hE.1]
  refine ⟨t, ⟨ht, ζ, x, hζ, hx, hEeq⟩, ?_⟩
  rintro s ⟨hs, ζ', x', hζ', hx', hE'⟩
  by_contra hst
  exact ((hsound t ht).2.2 s hs hst ζ' x' hζ' hx').false
    ((IntermediateField.equivOfEq hE'.symm).trans σ)

end Complete

end Enumeration

end
