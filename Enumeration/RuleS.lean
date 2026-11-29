import Enumeration.TraversalSpec
import Enumeration.Tree

/-!
# Rule S: at most one root where the linear term of the Taylor expansion dominates

At a node `(π', χ, m)` of the tree, the level bound is the least of the weights
`e · v_A(C(i, j) χ_i) + (i - j) + (m + 1) j` of the terms of the Taylor expansion of `χ` around
`π'`. `levelBound2` computes the least weight `W₁` of the terms with `j = 1` and the least weight
`W₂` of the terms with `j ≥ 2`. Rule S makes the node a leaf when `W₁ < W₂` and `W₁` is below the
precision:

* `eq_of_roots_of_linear_dominant`: if `ψ` agrees with `χ` at the level `W₁`, then two roots
  `β`, `β'` of `ψ` in the region of the node coincide. In the Taylor expansion of `ψ` at `β`,
  the term `χ'(β) (β' - β)` has a smaller valuation than every other term.
* `card_rootsNear_le_one_of_S`: the same for the codes of the checker. Every listed polynomial
  with a root in the region agrees with `χ` at the level `W₁`, the level bound of the node.

So the search may stop at the largest slope of the ramification polygon instead of the different
exponent.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type} {e : ℕ}

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B]
  [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]

/-- A Hasse-derivative term of a Taylor expansion at a uniformizer `β`: if every coefficient
term `e · v_A(C(k + j, j) P_{k+j}) + k + j · v_B(δ)` is at least `N`, then
`v_B(P^{[j]}(β) δ ^ j) ≥ N`. -/
theorem le_addVal_aeval_hasseDeriv_mul (hram : IsRamified A B e) {β : B} (hβ : addVal B β = 1)
    (δ : B) (P : A[X]) (j : ℕ) {N : ℕ∞}
    (h : ∀ k, N ≤ e * addVal A (((k + j).choose j : A) * P.coeff (k + j)) + k +
      j • addVal B δ) :
    N ≤ addVal B (aeval β (hasseDeriv j P) * δ ^ j) := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine (addVal B).map_le_sum fun k _ => ?_
  rw [addVal_mul, addVal_smul_pow hram hβ, addVal_pow, hasseDeriv_coeff]
  exact h k

omit [IsDomain A] [IsDiscreteValuationRing A] in
/-- The difference of two monic polynomials of degree `e` has no coefficient in degree `≥ e`. -/
theorem coeff_sub_eq_zero_of_le {χ ψ : A[X]} (hχ : χ.Monic) (hψ : ψ.Monic)
    (hχd : χ.natDegree = e) (hψd : ψ.natDegree = e) {i : ℕ} (hi : e ≤ i) :
    (ψ - χ).coeff i = 0 := by
  rw [coeff_sub]
  rcases hi.eq_or_lt with rfl | hi
  · rw [← hψd, hψ.coeff_natDegree, hψd, ← hχd, hχ.coeff_natDegree, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (hψd ▸ hi), coeff_eq_zero_of_natDegree_lt (hχd ▸ hi),
      sub_self]

/-- **Rule S.** Around `π'` at depth `m ≥ 1`, let a `j = 1` term of `χ` have the weight `W₁`,
let the `j ≥ 2` terms of `χ` have weights at least `W₂ > W₁`, and let `ψ` agree with `χ` at the
level `W₁`. Then `ψ` has at most one root in the region. -/
theorem eq_of_roots_of_linear_dominant (hram : IsRamified A B e) (he : e ≠ 0) {π' : B}
    (hπ : addVal B π' = 1) {m : ℕ} (hm : 1 ≤ m) {χ ψ : A[X]} (hχ : χ.Monic) (hψ : ψ.Monic)
    (hχd : χ.natDegree = e) (hψd : ψ.natDegree = e) {W₁ W₂ : ℕ} (hW : W₁ < W₂)
    (h1 : ∃ i, 1 ≤ i ∧ i ≤ e ∧
      (W₁ : ℕ∞) = e * addVal A ((i : A) * χ.coeff i) + ((i - 1 + (m + 1) : ℕ) : ℕ∞))
    (h2 : ∀ i j, 2 ≤ j → j ≤ i → i ≤ e →
      (W₂ : ℕ∞) ≤ e * addVal A ((i.choose j : A) * χ.coeff i) + ((i - j + (m + 1) * j : ℕ) : ℕ∞))
    (hagree : ∀ k < e, (W₁ : ℕ∞) ≤ e * addVal A (χ.coeff k - ψ.coeff k) + k)
    {β β' : B} (hβ : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π'))
    (hβ' : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β' - π'))
    (hr : aeval β ψ = 0) (hr' : aeval β' ψ = 0) : β = β' := by
  by_contra hne
  have he' : (e : ℕ∞) ≠ 0 := by exact_mod_cast he
  obtain ⟨δ, rfl⟩ : ∃ δ, β' = β + δ := ⟨β' - β, by ring⟩
  have hδ0 : δ ≠ 0 := fun h => hne (by rw [h, add_zero])
  -- the valuation `s = m + 1 + u` of `δ`
  have hs : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B δ := by
    rw [show δ = (β + δ - π') - (β - π') by ring]
    exact (le_min hβ' hβ).trans ((addVal B).map_sub _ _)
  obtain ⟨u, hu⟩ : ∃ u : ℕ, addVal B δ = ((m + 1 + u : ℕ) : ℕ∞) := by
    obtain ⟨s, hs'⟩ := ENat.ne_top_iff_exists.1 fun h => hδ0 (addVal_eq_top_iff.1 h)
    rw [← hs'] at hs ⊢
    exact ⟨s - (m + 1), by have := Nat.cast_le.1 hs; congr 1; omega⟩
  have hβ1 : addVal B β = 1 := by
    rw [show β = π' + (β - π') by ring, (addVal B).map_add_eq_of_lt_left, hπ]
    rw [hπ]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hm) hβ
  -- the main term
  obtain ⟨i₀, hi₁, hie, hW₁⟩ := h1
  have hM : addVal B (aeval β (derivative χ)) + ((m + 1 : ℕ) : ℕ∞) ≤ W₁ := by
    rw [addVal_aeval_derivative hram he hβ1 hχd, hW₁]
    have hle := Finset.inf_le (Finset.mem_range.2 (by omega : i₀ - 1 < e))
      (f := fun i => (e : ℕ∞) * addVal A (χ.coeff (i + 1) * ((i : A) + 1)) + i)
    refine (add_le_add hle le_rfl).trans (le_of_eq ?_)
    have hc : ((i₀ - 1 : ℕ) : A) + 1 = (i₀ : A) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hi₁]
    simp only [Nat.sub_add_cancel hi₁, hc, mul_comm (χ.coeff i₀)]
    push_cast
    ring
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (show addVal B (aeval β (derivative χ)) ≠ ⊤ from
    fun h => by
      rw [h, top_add] at hM
      exact ENat.natCast_ne_top _ (top_le_iff.1 hM))
  have ha' : a + (m + 1) ≤ W₁ := by rw [← ha] at hM; exact_mod_cast hM
  have hvM : addVal B (aeval β (hasseDeriv 1 χ) * δ ^ 1) = ((a + (m + 1 + u) : ℕ) : ℕ∞) := by
    rw [addVal_mul, addVal_pow, hasseDeriv_one', ← ha, hu, one_nsmul]
    push_cast
    rfl
  -- the other terms
  have hD : ∀ i, (W₁ : ℕ∞) ≤ e * addVal A ((ψ - χ).coeff i) + i := fun i => by
    by_cases hi : i < e
    · rw [coeff_sub, (addVal A).map_sub_swap]
      exact hagree i hi
    · rw [coeff_sub_eq_zero_of_le hχ hψ hχd hψd (not_lt.1 hi), addVal_zero, ENat.mul_top he',
        top_add]
      exact le_top
  have hχj : ∀ j, 2 ≤ j →
      ((W₁ + u + 1 : ℕ) : ℕ∞) ≤ addVal B (aeval β (hasseDeriv j χ) * δ ^ j) := fun j hj => by
    refine le_addVal_aeval_hasseDeriv_mul hram hβ1 δ χ j fun k => ?_
    rw [hu, nsmul_eq_mul]
    by_cases h0 : χ.coeff (k + j) = 0
    · rw [h0, mul_zero, addVal_zero, ENat.mul_top he', top_add, top_add]
      exact le_top
    have h := h2 (k + j) j hj (Nat.le_add_left j k) (hχd ▸ le_natDegree_of_ne_zero h0)
    rw [Nat.add_sub_cancel] at h
    generalize addVal A (((k + j).choose j : A) * χ.coeff (k + j)) = v at h ⊢
    rcases eq_or_ne v ⊤ with rfl | hv
    · rw [ENat.mul_top he', top_add, top_add]
      exact le_top
    lift v to ℕ using hv
    have h' : W₂ ≤ e * v + (k + (m + 1) * j) := by exact_mod_cast h
    have : W₁ + u + 1 ≤ e * v + k + j * (m + 1 + u) := by nlinarith
    exact_mod_cast this
  have hDj : ∀ j, 1 ≤ j →
      ((W₁ + u + 1 : ℕ) : ℕ∞) ≤ addVal B (aeval β (hasseDeriv j (ψ - χ)) * δ ^ j) :=
    fun j hj => by
    refine le_addVal_aeval_hasseDeriv_mul hram hβ1 δ _ j fun k => ?_
    rw [hu, nsmul_eq_mul]
    refine le_trans ?_ (by gcongr; rw [addVal_mul]; exact le_add_self :
      (e : ℕ∞) * addVal A ((ψ - χ).coeff (k + j)) + k + j * ((m + 1 + u : ℕ) : ℕ∞) ≤
        e * addVal A (((k + j).choose j : A) * (ψ - χ).coeff (k + j)) + k +
          j * ((m + 1 + u : ℕ) : ℕ∞))
    have h := hD (k + j)
    generalize addVal A ((ψ - χ).coeff (k + j)) = v at h ⊢
    rcases eq_or_ne v ⊤ with rfl | hv
    · rw [ENat.mul_top he', top_add, top_add]
      exact le_top
    lift v to ℕ using hv
    have h' : W₁ ≤ e * v + (k + j) := by exact_mod_cast h
    have : W₁ + u + 1 ≤ e * v + k + j * (m + 1 + u) := by nlinarith
    exact_mod_cast this
  -- the Taylor expansion at `β`
  have hsplit : ∀ j, aeval β (hasseDeriv j ψ) * δ ^ j =
      aeval β (hasseDeriv j χ) * δ ^ j + aeval β (hasseDeriv j (ψ - χ)) * δ ^ j := fun j => by
    conv_lhs => rw [show ψ = χ + (ψ - χ) by ring]
    rw [map_add, map_add, add_mul]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero he
  have hT := aeval_add_eq_sum ψ β δ
  rw [hr', hψd, hn, Finset.sum_range_succ', Finset.sum_range_succ', zero_add, hasseDeriv_zero',
    hr, zero_mul, add_zero, hsplit 1] at hT
  set R := (∑ j ∈ Finset.range n, aeval β (hasseDeriv (j + 1 + 1) ψ) * δ ^ (j + 1 + 1)) +
    aeval β (hasseDeriv 1 (ψ - χ)) * δ ^ 1 with hR
  have hR' : ((W₁ + u + 1 : ℕ) : ℕ∞) ≤ addVal B R := by
    refine le_trans (le_min ((addVal B).map_le_sum fun j _ => ?_) (hDj 1 le_rfl))
      ((addVal B).map_add _ _)
    rw [hsplit]
    exact le_trans (le_min (hχj _ (by omega)) (hDj _ (by omega))) ((addVal B).map_add _ _)
  have h0 : (0 : B) = aeval β (hasseDeriv 1 χ) * δ ^ 1 + R := by rw [hT, hR]; ring
  have hlt : addVal B (aeval β (hasseDeriv 1 χ) * δ ^ 1) < addVal B R := by
    refine lt_of_lt_of_le ?_ hR'
    rw [hvM]
    exact_mod_cast (by omega : a + (m + 1 + u) < W₁ + u + 1)
  have := (addVal B).map_add_eq_of_lt_left hlt
  rw [← h0, addVal_zero, hvM] at this
  exact ENat.top_ne_natCast _ this

variable {Bs : Base σ} {p c : ℕ} {ι : σ → A}

/-- **Rule S, at a node.** Every listed polynomial has at most one root in the region. -/
theorem card_rootsNear_le_one_of_S (hs : Setting Bs p c e A B ι) {psi chi : List σ}
    (hok : polyOK Bs c e psi = true) (hchi : okL (fun a => Bs.ok a = true) e chi) {π' : B}
    (hπ : addVal B π' = 1) {m : ℕ} (hm : 1 ≤ m)
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi)
    (h12 : (levelBound2 Bs c e m (pascalRows e [1]) chi).1 <
      (levelBound2 Bs c e m (pascalRows e [1]) chi).2)
    (h1c : (levelBound2 Bs c e m (pascalRows e [1]) chi).1 < e * c) :
    (rootsNear ι psi π' m).card ≤ 1 := by
  have hχd : (monicPoly ι chi).natDegree = e := (natDegree_monicPoly ι chi).trans hchi.1
  have hψd : (monicPoly ι psi).natDegree = e :=
    (natDegree_monicPoly ι psi).trans (polyOK_length hok)
  have hcoeff := coeff_monicPoly ι hs.model.map_zero hs.model.map_one chi
  rw [Finset.card_le_one]
  intro β hβ β' hβ'
  rw [mem_rootsNear] at hβ hβ'
  have hβ1 := addVal_root_eq_one hs hok hβ.1
  have hV : ((levelBound2 Bs c e m (pascalRows e [1]) chi).1 : ℕ∞) ≤
      addVal B (aeval β (monicPoly ι chi)) := by
    have h := levelBound_sound hs hπ hβ.2 hchi hinv
    rwa [← min_levelBound2, min_eq_left h12.le] at h
  refine eq_of_roots_of_linear_dominant hs.ram hs.pos.ne' hπ hm (monicPoly_monic ι chi)
    (monicPoly_monic ι psi) hχd hψd h12 ?_ (fun i j hj hji hie => ?_)
    (fun k hk => le_coeff_sub_of_root hs.ram hs.pos.ne' hβ1 (monicPoly_monic ι chi)
      (monicPoly_monic ι psi) hχd hψd hβ.1 hV hk) hβ.2 hβ'.2 hβ.1 hβ'.1
  · obtain ⟨i, hi1, hie, hW⟩ := exists_levelBound2_fst_eq (isPascal_pascalRows e) hchi.1 h1c
    have haok := hs.model.ok_getD hchi i
    have hlt : Bs.vp (Bs.ops.nsmul i ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) < c := by
      refine Nat.lt_of_mul_lt_mul_left (a := e) ?_
      omega
    refine ⟨i, hi1, hie, ?_⟩
    rw [hcoeff, hs.model.vp_eq_of_dvd (hs.model.sem.ok_nsmul _ haok) (hs.model.nsmul_dvd i haok)
      hlt, hW]
    push_cast
    ring
  · have haok := hs.model.ok_getD hchi i
    have h := levelBound2_snd_le_term (Bs := Bs) (c := c) (m := m) (isPascal_pascalRows e)
      hchi.1 hj hji hie
    have h' := hs.model.vp_le_of_dvd (hs.model.sem.ok_nsmul _ haok)
      (hs.model.nsmul_dvd (i.choose j) haok)
    rw [hcoeff]
    calc _ ≤ ((e * Bs.vp (Bs.ops.nsmul (i.choose j) ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) +
          (i - j) + (m + 1) * j : ℕ) : ℕ∞) := Nat.cast_le.2 h
      _ = (e : ℕ∞) *
          (Bs.vp (Bs.ops.nsmul (i.choose j) ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) : ℕ) +
          ((i - j + (m + 1) * j : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ _ := by gcongr

end Enumeration
