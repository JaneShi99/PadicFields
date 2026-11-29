import Enumeration.DigitRing
import Enumeration.RuleCSpec
import Enumeration.RuleCTrie
import Enumeration.TraversalTree

/-!
# Rule C is sound

* `digit_of_root_in_child`: in a setting, at a node `(π', χ, m)` and for a level `V < e c` that
  is at most the weight of every Taylor term, a polynomial `ψ` with a root in the region of the
  child `γ` has the digit of level `V` that `predCodeT` computes from `γ`. This is
  `coeff_congr_rows` (`Enumeration/DigitRing.lean`) for the polynomials of the codes, read
  modulo `p ^ c` through `predCodeT_selTerms` (`Enumeration/RuleCSpec.lean`).
* `kidsC_sound`: a residue that `kidsC` leaves out holds no root of a listed polynomial
  (`KidsSound`): such a polynomial is in the lookup of the node, so its digit is allowed
  (`mem_allowedDigits`).
* `Rules.sc_sound`: the rules S and C are sound, so `exploreR_sound`, `rootLeavesR_sound` and
  `leafSound_rootLeavesR` (`Enumeration/TraversalTree.lean`) apply to `Rules.sc`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type}

section Digit

variable {Bs : Base σ} {p c e : ℕ} {A B : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

/-- Two congruences give one of codes: `w ≡ z` modulo `p ^ k` when `ι w = y`,
`v(x - y - s) ≥ k ≤ c` and `ι z ≡ x - s` modulo `p ^ c`. -/
theorem Base.Model.eqMod_of_sub (hmod : Bs.Model p c A ι) {w z : σ} (hw : Bs.ok w = true)
    (hz : Bs.ok z = true) {k : ℕ} (hk : k ≤ c) {x y s : A} (hy : ι w = y)
    (h1 : (k : ℕ∞) ≤ addVal A (x - y - s)) (h2 : (p : A) ^ c ∣ ι z - (x - s)) :
    Bs.eqMod k w z = true := by
  refine hmod.eqMod_of_le hw hz hk ?_
  rw [show ι w - ι z = -(x - y - s) - (ι z - (x - s)) by rw [hy]; ring]
  refine (le_min (by rwa [(addVal A).map_neg]) ?_).trans ((addVal A).map_sub _ _)
  exact (Nat.cast_le.2 hk).trans (hmod.le_addVal_of_dvd h2)

/-- The valuation `vp` of the code of `C(r, j) χ_r` bounds the true valuation. -/
theorem Base.Model.vp_termCode_le (hmod : Bs.Model p c A ι) {chi : List σ} {n : ℕ}
    (hchi : okL (fun a => Bs.ok a = true) n chi) (r j : ℕ) :
    (Bs.vp (termCode Bs chi r j) : ℕ∞) ≤
      addVal A ((r.choose j : A) * (monicPoly ι chi).coeff r) := by
  have haok := hmod.ok_getD hchi r
  rw [coeff_monicPoly ι hmod.map_zero hmod.map_one]
  exact hmod.vp_le_of_dvd (hmod.sem.ok_nsmul _ haok) (hmod.nsmul_dvd _ haok)

/-- A lower bound for `termWeight` is a lower bound for the true weight of the Taylor term. -/
theorem Base.Model.le_weight (hmod : Bs.Model p c A ι) {e m : ℕ} {chi : List σ} {n : ℕ}
    (hchi : okL (fun a => Bs.ok a = true) n chi) {r j N : ℕ}
    (h : N ≤ termWeight Bs e m chi r j) :
    (N : ℕ∞) ≤ (e : ℕ∞) * addVal A ((r.choose j : A) * (monicPoly ι chi).coeff r) +
      ((r - j : ℕ) : ℕ∞) + (((m + 1) * j : ℕ) : ℕ∞) := by
  calc (N : ℕ∞) ≤ (termWeight Bs e m chi r j : ℕ∞) := Nat.cast_le.2 h
    _ = (e : ℕ∞) * (Bs.vp (termCode Bs chi r j) : ℕ∞) + ((r - j : ℕ) : ℕ∞) +
        (((m + 1) * j : ℕ) : ℕ∞) := by
      rw [termWeight, Nat.cast_add, Nat.cast_add, Nat.cast_mul e]
    _ ≤ _ := by gcongr; exact hmod.vp_termCode_le hchi r j

/-- **The digit lemma.** A polynomial `ψ` with a root in the region of the child `γ` of the node
`(π', χ, m)` has, at a level `V < e c` below the weights of all Taylor terms, the digit that
`predCodeT` computes from `γ` and the terms of weight `V`. -/
theorem digit_of_root_in_child (hs : Setting Bs p c e A B ι) {m V : ℕ} {chi psi : List σ}
    {π' β : B} {γ : σ} (hm : 1 ≤ m) (hc : 2 ≤ c)
    (hchi : okL (fun a => Bs.ok a = true) e chi) (hpsi : okL (fun a => Bs.ok a = true) e psi)
    (hπ : addVal B π' = 1)
    (hinv : (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi)
    (hV : V < e * c)
    (hw : ∀ r j : ℕ, 1 ≤ j → j ≤ r → r ≤ e → V ≤ termWeight Bs e m chi r j)
    (hγ : Bs.ok γ = true)
    (hβ : ((m + 2 : ℕ) : ℕ∞) ≤
      addVal B (β - (π' + algebraMap A B (ι γ) * π' ^ (m + 1))))
    (hroot : aeval β (monicPoly ι psi) = 0) :
    digit Bs e psi V =
      Bs.digit (predCodeT Bs (selTerms Bs e m V (pascalRows e [1]) chi)
        (chi.getD (V % e) Bs.ops.zero) γ) (V / e) := by
  have hcoef := coeff_monicPoly ι hs.model.map_zero hs.model.map_one chi
  have hχd : (monicPoly ι chi).natDegree = e := (natDegree_monicPoly ι chi).trans hchi.1
  have hψd : (monicPoly ι psi).natDegree = e := (natDegree_monicPoly ι psi).trans hpsi.1
  set a := V / e with ha
  set i := V % e
  have hVe : e * a + i = V := Nat.div_add_mod V e
  have hi : i < e := Nat.mod_lt _ hs.pos
  have hac : a < c := (Nat.div_lt_iff_lt_mul hs.pos).2 (by rwa [mul_comm])
  have hle : ∀ N ≤ e * c, (N : ℕ∞) ≤ addVal B (aeval π' (monicPoly ι chi)) := by
    intro N hN
    rw [aeval_monicPoly, hchi.1]
    exact (Nat.cast_le.2 hN).trans ((hs.le_addVal_iff_dvd c _).2 hinv)
  have hec : e + 1 ≤ e * c := by
    have := Nat.mul_le_mul_left e hc
    have := hs.pos
    omega
  -- step A: the digit lemma for the polynomials of the codes
  have hA := coeff_congr_rows hs.ram hs.pos.ne' hπ hm (ι γ) hβ (monicPoly_monic ι chi)
    (monicPoly_monic ι psi) hχd hψd hroot hi (hle _ (by omega))
    (addVal_pow_add_coeff_zero hs.ram hs.pos.ne' hπ (monicPoly_monic ι chi) hχd (hle _ hec))
    (fun r j => termWeight Bs e m chi r j = V) (fun r j => Bs.vp (termCode Bs chi r j))
    (fun r j hj hjr hr => hs.model.le_weight hchi (hVe ▸ hw r j hj hjr hr))
    (fun r j hj hjr hr hsel => by
      refine ⟨?_, hs.model.vp_termCode_le hchi r j⟩
      have h1 : (m + 1) * j = m * j + j := by ring
      simp only [termWeight] at hsel
      omega)
    (fun r j hj hjr hr hnsel => hs.model.le_weight hchi (by have := hw r j hj hjr hr; omega))
  -- step B: the code `predCodeT` computes the right-hand side modulo `p ^ c`
  have hB := predCodeT_selTerms (m := m) (V := V) hs.model.sem (isPascal_pascalRows e) hchi
    (okL_getD hchi hi Bs.ops.zero) hγ
  have hψi : ι (psi.getD i Bs.ops.zero) = (monicPoly ι psi).coeff i := by
    rw [coeff_monicPoly ι hs.model.map_zero hs.model.map_one,
      List.getD_append _ _ _ _ (hpsi.1 ▸ hi)]
  -- step C: the digits agree
  unfold digit
  refine hs.model.digit_eq (hs.model.eqMod_of_sub (okL_getD hpsi hi _) hB.1 hac hψi hA ?_)
    (Nat.lt_succ_self a)
  refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)
  have h0 : (chi ++ [Bs.ops.one]).getD 0 Bs.ops.zero = chi.headD Bs.ops.zero := by
    cases chi with
    | nil => exact absurd hchi.1.symm (by simpa using hs.pos.ne')
    | cons x l => rfl
  rw [hB.2, map_sub, map_sum, hcoef, List.getD_append _ _ _ _ (hchi.1 ▸ hi)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · simp only [map_mul, map_pow, map_neg, map_natCast, hcoef, h0, ← ha]
  · exact (map_zero _).symm

end Digit

/-- **Rule C is sound**: a residue that `kidsC` leaves out at a node holds no root of a listed
polynomial. -/
theorem kidsC_sound [BEq σ] [LawfulBEq σ] {Bs : Base σ} {p c e : ℕ}
    {listed : List (List σ)} {trie : Trie σ}
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) :
    KidsSound Bs p c e trie listed (kidsC Bs c e) := by
  refine ⟨fun m chi V T γ h => ?_, ?_⟩
  · unfold kidsC at h
    split_ifs at h
    exacts [(List.mem_filter.1 h).1, h]
  intro A B _ _ _ _ _ _ _ ι hs m chi π' hm hchi hπ hinv γ hγ hk j hj
  refine Finset.eq_empty_of_forall_notMem fun β hβ => hk ?_
  obtain ⟨hroot, hβ⟩ := mem_rootsNear.1 hβ
  have hok := hlisted j hj
  unfold kidsC
  split_ifs with hcond
  swap
  · exact hγ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  rw [List.mem_filter, List.contains_iff_mem]
  refine ⟨hγ, ?_⟩
  -- `β` is in the region of the node, so `ψ` is in its lookup
  have hdiff : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π') := by
    rw [show β - π' = (β - (π' + algebraMap A B (ι γ) * π' ^ (m + 1))) +
      algebraMap A B (ι γ) * π' ^ (m + 1) by ring]
    refine le_trans (le_min (le_trans (by exact_mod_cast Nat.le_succ (m + 1)) hβ) ?_)
      ((addVal B).map_add _ _)
    rw [addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
    exact le_add_self
  obtain ⟨hmem, -⟩ := Trie.lookup_spec (fun h1 h2 => hs.model.digit_eq h1 h2) hs.pos htrie hj
    hchi.1 (agrees_of_root hs (addVal_root_eq_one hs hok hroot) hchi (polyOK_ok hok) hroot
      (levelBound_sound hs hπ hdiff hchi hinv))
  have hD := mem_allowedDigits htrie hmem hcond.2
  rwa [digit_of_root_in_child hs hm hcond.1 hchi (polyOK_ok hok) hπ hinv hcond.2
    (fun r j hj hjr hr => levelBound_le_termWeight Bs hchi.1 hj hjr hr)
    (hs.model.reps_ok γ hγ) hβ hroot] at hD

/-- The rules S and C are sound. -/
theorem Rules.sc_sound [BEq σ] [LawfulBEq σ] {Bs : Base σ} {p c e : ℕ}
    {listed : List (List σ)} {trie : Trie σ}
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) :
    (Rules.sc Bs c e).Sound Bs p c e trie listed :=
  ⟨kidsC_sound hlisted htrie, (Rules.sOnly_sound Bs p c e trie listed).2⟩

end Enumeration
