import Enumeration.Sound
import Enumeration.Lookup
import MassFormula.RootLifting

/-!
# Soundness of the tree search

In a setting `Setting Bs p c e A B ι`, for a listed polynomial `ψ`, a uniformizer `π'` of `B`
and a depth `m`, `rootsNear ι ψ π' m` is the set of roots `β ∈ B` of `ψ` with
`β ≡ π' mod π' ^ (m + 1)`.

* `explore_sound`: if `explore` returns the list `L` at a node `(π', χ, m)` whose polynomial
  satisfies `χ(π') ≡ 0 mod p ^ c`, then every listed polynomial `j` has at most `L.count j` roots
  near `π'`. The listed polynomials are looked up in a trie accepted by `trieOK`.
* `rootLeaves_sound`: if `π₀` is a uniformizer of `B` with `φ(π₀) ≡ 0 mod p ^ c`, and
  `rootLeaves` on `φ` returns `L`, then every listed polynomial `j` has at most `L.count j` roots
  in `B`. The polynomial `φ` need not be listed: for a residue degree `f > 1` it is a listed
  polynomial with an automorphism of the base applied to its coefficients.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type} {Bs : Base σ} {p c e : ℕ} {A B : Type*} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

/-! ### Roots near a uniformizer -/

open Classical in
/-- The roots in `B` of the polynomial of `psi` that are congruent to `π'` modulo
`π' ^ (m + 1)`. -/
noncomputable def rootsNear (ι : σ → A) (psi : List σ) (π' : B) (m : ℕ) : Finset B :=
  ((monicPoly ι psi).aroots B).toFinset.filter fun β => ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π')

open Classical in
/-- All the roots in `B` of the polynomial of `psi`. -/
noncomputable def allRoots (ι : σ → A) (B : Type*) [CommRing B] [IsDomain B] [Algebra A B]
    (psi : List σ) : Finset B :=
  ((monicPoly ι psi).aroots B).toFinset

omit [IsDomain A] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B] in
theorem mem_allRoots {psi : List σ} {β : B} :
    β ∈ allRoots ι B psi ↔ aeval β (monicPoly ι psi) = 0 := by
  classical
  rw [allRoots, Multiset.mem_toFinset, mem_aroots',
    and_iff_right ((monicPoly_monic ι psi).map (algebraMap A B)).ne_zero]

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem mem_rootsNear {psi : List σ} {π' β : B} {m : ℕ} :
    β ∈ rootsNear ι psi π' m ↔
      aeval β (monicPoly ι psi) = 0 ∧ ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π') := by
  classical
  rw [rootsNear, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots',
    and_iff_right ((monicPoly_monic ι psi).map (algebraMap A B)).ne_zero]

/-- A finite set covered by the sets `T a`, `a` in a list, has at most `∑ |T a|` elements. -/
theorem card_le_sum_of_subset {α β : Type*} (T : α → Finset β) :
    ∀ (l : List α) (s : Finset β), (∀ x ∈ s, ∃ a ∈ l, x ∈ T a) →
      s.card ≤ (l.map fun a => (T a).card).sum
  | [], s, h => by
    have : s = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨a, ha, -⟩ := h x hx
      simp at ha
    simp [this]
  | a :: l, s, h => by
    classical
    have h1 := card_le_sum_of_subset T l (s \ T a) fun x hx => by
      rw [Finset.mem_sdiff] at hx
      obtain ⟨b, hb, hxb⟩ := h x hx.1
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hxb hx.2
      · exact ⟨b, hb, hxb⟩
    rw [List.map_cons, List.sum_cons]
    calc s.card ≤ (s \ T a).card + (T a).card := Finset.card_le_card_sdiff_add_card
      _ ≤ _ := by omega

section Tree

variable (hs : Setting Bs p c e A B ι)

include hs

/-- Two roots of a listed polynomial in a region deeper than its different exponent coincide. -/
theorem card_rootsNear_le_one {psi : List σ} (hok : polyOK Bs c e psi = true) (π' : B) {m : ℕ}
    (hm : discExp Bs c e psi < m + 1) : (rootsNear ι psi π' m).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro β hβ β' hβ'
  rw [mem_rootsNear] at hβ hβ'
  by_contra hne
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - β') := by
    rw [show β - β' = (β - π') - (β' - π') by ring]
    exact (le_min hβ.2 hβ'.2).trans ((addVal B).map_sub _ _)
  have hr : ∀ {x : B}, aeval x (monicPoly ι psi) = 0 →
      ((monicPoly ι psi).map (algebraMap A B)).IsRoot x := fun hx => by
    rwa [IsRoot.def, eval_map, ← aeval_def]
  have h2 := MassFormula.addVal_sub_le_of_isRoot (hr hβ.1) (hr hβ'.1) hne
  rw [derivative_map, eval_map, ← aeval_def] at h2
  have h3 := (h1.trans h2).trans (addVal_derivative_le hs hok hβ.1)
  exact absurd (Nat.cast_le.1 h3) (not_le.2 hm)

/-- The region of a node is covered by the regions of its children. -/
theorem card_rootsNear_le_sum (psi : List σ) {π' : B} (hπ : addVal B π' = 1) (m : ℕ) :
    (rootsNear ι psi π' m).card ≤ (Bs.reps.map fun γ =>
      (rootsNear ι psi (π' + algebraMap A B (ι γ) * π' ^ (m + 1)) (m + 1)).card).sum := by
  classical
  refine card_le_sum_of_subset _ Bs.reps _ fun β hβ => ?_
  rw [mem_rootsNear] at hβ
  have hdvd : π' ^ (m + 1) ∣ β - π' := by
    rw [← addVal_le_iff_dvd, addVal_pow, hπ, nsmul_eq_mul, mul_one]
    exact hβ.2
  obtain ⟨b, hb⟩ := hdvd
  obtain ⟨γ, hγ, hg⟩ := hs.residue b
  refine ⟨γ, hγ, mem_rootsNear.2 ⟨hβ.1, ?_⟩⟩
  rw [show β - (π' + algebraMap A B (ι γ) * π' ^ (m + 1)) =
      π' ^ (m + 1) * (b - algebraMap A B (ι γ)) by rw [mul_sub, ← hb]; ring,
    addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
  push_cast
  gcongr

omit [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A B] hs in
/-- The children of a uniformizer are uniformizers. -/
theorem addVal_child {π' : B} (hπ : addVal B π' = 1) {m : ℕ} (hm : 1 ≤ m) (x : B) :
    addVal B (π' + x * π' ^ (m + 1)) = 1 := by
  rw [(addVal B).map_add_eq_of_lt_left, hπ]
  rw [hπ, addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
  refine lt_of_lt_of_le ?_ le_add_self
  exact_mod_cast Nat.lt_succ_of_le hm

/-- **Soundness of the tree search.** -/
theorem explore_sound [BEq σ] [LawfulBEq σ] {listed : List (List σ)} {trie : Trie σ}
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) (self : ℕ) :
    ∀ (fuel m : ℕ) (chi : List σ) (L : List ℕ) (π' : B),
      explore Bs c e (pascalRows e [1]) trie self fuel m chi = some L →
      1 ≤ m → okL (fun a => Bs.ok a = true) e chi → addVal B π' = 1 →
      (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi →
      ∀ j < listed.length, (rootsNear ι (listed.getD j []) π' m).card ≤ L.count j
  | 0, _, _, _, _, h, _, _, _, _, _, _ => by simp [explore] at h
  | fuel + 1, m, chi, L, π', h, hm, hchi, hπ, hinv, j, hj => by
    classical
    rw [explore] at h
    set V := levelBound Bs c e m (pascalRows e [1]) chi with hV
    set T := trie.lookup Bs c e V chi with hT
    have hok := hlisted j hj
    -- a listed polynomial with a root in the region is found by the lookup
    by_cases hne : rootsNear ι (listed.getD j []) π' m = ∅
    · rw [hne, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨β, hβ⟩ := Finset.nonempty_iff_ne_empty.2 hne
    rw [mem_rootsNear] at hβ
    obtain ⟨hmem, hD⟩ := Trie.lookup_spec (fun h1 h2 => hs.model.digit_eq h1 h2) hs.pos htrie hj
      hchi.1 (agrees_of_root hs (addVal_root_eq_one hs hok hβ.1) hchi (polyOK_ok hok) hβ.1
        (levelBound_sound hs hπ hβ.2 hchi hinv))
    rw [← hT] at hmem hD
    split_ifs at h with h1 h2
    · rw [Trie.indices_of_isEmpty h1] at hmem
      exact absurd hmem List.not_mem_nil
    · -- a leaf
      obtain rfl : T.indices (e * c + 1) = L := by simpa using h
      refine le_trans ?_ (List.count_pos_iff.2 hmem)
      rw [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact card_rootsNear_le_one hs hok π' (lt_of_le_of_lt hD h2.1)
    · -- the children
      refine (card_rootsNear_le_sum hs _ hπ m).trans ?_
      refine collect_count j _ h fun gamma hgamma l hl => ?_
      split at hl
      · exact absurd hl (by simp)
      · rename_i chi' hchild
        obtain ⟨hok', hinv'⟩ := child_inv hs hchi hinv (hs.model.reps_ok gamma hgamma) hchild
        exact explore_sound hlisted htrie self fuel (m + 1) chi' l _ hl (Nat.le_add_left 1 m)
          hok' (addVal_child hπ hm _) hinv' j hj

/-- Every root in `B` of a listed polynomial lies in the region of depth `1` around `δ π₀` for
some nonzero representative `δ`, where `π₀` is a uniformizer. -/
theorem card_allRoots_le_sum {psi : List σ} (hok : polyOK Bs c e psi = true) {π₀ : B}
    (hπ₀ : addVal B π₀ = 1) :
    (allRoots ι B psi).card ≤ (Bs.reps.tail.map fun δ =>
      (rootsNear ι psi (algebraMap A B (ι δ) * π₀) 1).card).sum := by
  classical
  refine card_le_sum_of_subset _ Bs.reps.tail _ fun β hβ => ?_
  rw [mem_allRoots] at hβ
  have hβ1 := addVal_root_eq_one hs hok hβ
  obtain ⟨b, hb⟩ : π₀ ∣ β := by rw [← addVal_le_iff_dvd, hπ₀, hβ1]
  have hb0 : ¬ (1 : ℕ∞) ≤ addVal B b := fun h1 => by
    have h2 : (1 : ℕ∞) + 1 ≤ addVal B β := by
      rw [hb, addVal_mul, hπ₀]
      gcongr
    rw [hβ1] at h2
    exact absurd h2 (by norm_num)
  obtain ⟨γ, hγ, hres⟩ := hs.residue b
  obtain ⟨tl, htl⟩ := hs.model.reps_cons
  have hγ' : γ ∈ Bs.reps.tail := by
    rw [htl] at hγ ⊢
    rcases List.mem_cons.1 hγ with rfl | hγ
    · rw [hs.model.map_zero, map_zero, sub_zero] at hres
      exact absurd hres hb0
    · exact hγ
  refine ⟨γ, hγ', mem_rootsNear.2 ⟨hβ, ?_⟩⟩
  rw [show β - algebraMap A B (ι γ) * π₀ = π₀ * (b - algebraMap A B (ι γ)) by rw [hb]; ring,
    addVal_mul, hπ₀]
  calc ((1 + 1 : ℕ) : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ 1 + addVal B (b - algebraMap A B (ι γ)) := by gcongr

/-- **Soundness of the whole tree.** If `π₀` is a uniformizer of `B` with `φ(π₀) ≡ 0 mod p ^ c`
and `rootLeaves` on `φ` returns `L`, then every listed polynomial `j` has at most `L.count j`
roots in `B`. -/
theorem rootLeaves_sound [BEq σ] [LawfulBEq σ] (fuel : ℕ) {listed : List (List σ)}
    {trie : Trie σ} (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) (self : ℕ) {phi : List σ}
    (hphi : okL (fun a => Bs.ok a = true) e phi) {π₀ : B} (hπ₀ : addVal B π₀ = 1)
    (hroot : (p : B) ^ c ∣ π₀ ^ e + evalL (fun a => algebraMap A B (ι a)) π₀ phi) {L : List ℕ}
    (h : rootLeaves Bs c e fuel trie self phi = some L) {j : ℕ} (hj : j < listed.length) :
    (allRoots ι B (listed.getD j [])).card ≤ L.count j := by
  classical
  refine (card_allRoots_le_sum hs (hlisted j hj) hπ₀).trans ?_
  refine collect_count j _ h fun delta hdelta l hl => ?_
  have hdok := hs.model.reps_ok delta (List.mem_of_mem_tail hdelta)
  obtain ⟨h1, h2⟩ := scale_inv hs hphi hroot hdok
  refine explore_sound hs hlisted htrie self fuel 1 _ l _ hl le_rfl h1 ?_ h2 j hj
  rw [addVal_mul, hπ₀, hs.addVal_rep hdelta, zero_add]

end Tree

end Enumeration
