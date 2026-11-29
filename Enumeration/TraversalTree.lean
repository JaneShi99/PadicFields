import Enumeration.RuleS

/-!
# Soundness of the traversal with rules

`exploreR` and `rootLeavesR` (`Enumeration/Traversal.lean`) search the tree of `explore` and
`rootLeaves` with three rules. Rule S is built in: a node is also a leaf where the linear term
dominates (`Enumeration/RuleS.lean`). The rules C and U are arguments: they choose the residues
to expand at a node and the unit multiples to start from. `Rules.Sound` says that a residue or
unit multiple they leave out holds no root of a listed polynomial.

* `Rules.sOnly_sound`: the rules that leave nothing out are sound.
* `exploreR_sound`: the conclusion of `explore_sound` for `exploreR`, for sound rules.
* `rootLeavesR_sound`: the conclusion of `rootLeaves_sound` for `rootLeavesR`, for sound rules.
* `LeafSound`: what the class theorems need of a function that returns the leaves of a tree;
  `leafSound_rootLeaves`, `leafSound_rootLeavesR`: the old and the new traversal have it.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type}

/-- Rule C is sound: a residue left out at a node holds no root of a listed polynomial. -/
def KidsSound (Bs : Base σ) (p c e : ℕ) (trie : Trie σ) (listed : List (List σ))
    (kids : ℕ → List σ → ℕ → Trie σ → List σ) : Prop :=
  (∀ m chi V T γ, γ ∈ kids m chi V T → γ ∈ Bs.reps) ∧
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra A B] (ι : σ → A), Setting Bs p c e A B ι →
    ∀ (m : ℕ) (chi : List σ) (π' : B), 1 ≤ m → okL (fun a => Bs.ok a = true) e chi →
      addVal B π' = 1 → (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi →
      ∀ γ ∈ Bs.reps,
        γ ∉ kids m chi (levelBound Bs c e m (pascalRows e [1]) chi)
          (trie.lookup Bs c e (levelBound Bs c e m (pascalRows e [1]) chi) chi) →
        ∀ j < listed.length,
          rootsNear ι (listed.getD j []) (π' + algebraMap A B (ι γ) * π' ^ (m + 1)) (m + 1) = ∅

/-- Rule U is sound: a unit multiple left out holds no root of a listed polynomial. -/
def FirstsSound (Bs : Base σ) (p c e : ℕ) (listed : List (List σ))
    (firsts : List σ → List σ) : Prop :=
  (∀ phi δ, δ ∈ firsts phi → δ ∈ Bs.reps.tail) ∧
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra A B] (ι : σ → A), Setting Bs p c e A B ι →
    ∀ (phi : List σ) (π₀ : B), okL (fun a => Bs.ok a = true) e phi → addVal B π₀ = 1 →
      (p : B) ^ c ∣ π₀ ^ e + evalL (fun a => algebraMap A B (ι a)) π₀ phi →
      ∀ δ ∈ Bs.reps.tail, δ ∉ firsts phi →
        ∀ j < listed.length, rootsNear ι (listed.getD j []) (algebraMap A B (ι δ) * π₀) 1 = ∅

/-- The rules are sound: what they leave out holds no root of a listed polynomial. Rule S needs
no hypothesis: its leaf is sound at every node (`card_rootsNear_le_one_of_S`). -/
def Rules.Sound (Bs : Base σ) (p c e : ℕ) (trie : Trie σ) (listed : List (List σ))
    (R : Rules σ) : Prop :=
  KidsSound Bs p c e trie listed R.kids ∧ FirstsSound Bs p c e listed R.firsts

/-- Rule S alone leaves out no residue and no unit multiple. -/
theorem Rules.sOnly_sound (Bs : Base σ) (p c e : ℕ) (trie : Trie σ) (listed : List (List σ)) :
    (Rules.sOnly Bs).Sound Bs p c e trie listed := by
  refine ⟨⟨fun _ _ _ _ _ h => h, ?_⟩, fun _ _ h => h, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ γ hγ hk
    exact absurd hγ hk
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ δ hδ hk
    exact absurd hδ hk

section Tree

variable {Bs : Base σ} {p c e : ℕ} {A B : Type} [CommRing A] [IsDomain A]
  [IsDiscreteValuationRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {ι : σ → A}

/-- A root in the region of a node lies in the region of one of its children. -/
theorem exists_child_of_mem_rootsNear (hs : Setting Bs p c e A B ι) {psi : List σ} {π' β : B}
    (hπ : addVal B π' = 1) {m : ℕ} (hβ : β ∈ rootsNear ι psi π' m) :
    ∃ γ ∈ Bs.reps, β ∈ rootsNear ι psi (π' + algebraMap A B (ι γ) * π' ^ (m + 1)) (m + 1) := by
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

/-- A root in `B` of a listed polynomial lies in the region of depth `1` around `δ π₀` for some
nonzero representative `δ`. -/
theorem exists_first_of_mem_allRoots (hs : Setting Bs p c e A B ι) {psi : List σ}
    (hok : polyOK Bs c e psi = true) {π₀ β : B} (hπ₀ : addVal B π₀ = 1)
    (hβ : β ∈ allRoots ι B psi) :
    ∃ δ ∈ Bs.reps.tail, β ∈ rootsNear ι psi (algebraMap A B (ι δ) * π₀) 1 := by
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

/-- **Soundness of the new traversal**: the conclusion of `explore_sound`. -/
theorem exploreR_sound (hs : Setting Bs p c e A B ι) [BEq σ] [LawfulBEq σ]
    {listed : List (List σ)} {trie : Trie σ}
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) {R : Rules σ}
    (hR : R.Sound Bs p c e trie listed) (self : ℕ) :
    ∀ (fuel m : ℕ) (chi : List σ) (L : List ℕ) (π' : B),
      exploreR Bs c e (pascalRows e [1]) trie R self fuel m chi = some L →
      1 ≤ m → okL (fun a => Bs.ok a = true) e chi → addVal B π' = 1 →
      (p : B) ^ c ∣ π' ^ e + evalL (fun a => algebraMap A B (ι a)) π' chi →
      ∀ j < listed.length, (rootsNear ι (listed.getD j []) π' m).card ≤ L.count j
  | 0, _, _, _, _, h, _, _, _, _, _, _ => by simp [exploreR] at h
  | fuel + 1, m, chi, L, π', h, hm, hchi, hπ, hinv, j, hj => by
    classical
    rw [exploreR] at h
    simp only [min_levelBound2] at h
    set V := levelBound Bs c e m (pascalRows e [1]) chi with hV
    set T := trie.lookup Bs c e V chi with hT
    have hok := hlisted j hj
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
    · obtain rfl : T.indices (e * c + 1) = L := by simpa using h
      refine le_trans ?_ (List.count_pos_iff.2 hmem)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2.1 with ⟨⟨-, h12⟩, h1c⟩ | h2
      · exact card_rootsNear_le_one_of_S hs hok hchi hπ hm hinv h12 h1c
      · exact card_rootsNear_le_one hs hok π' (lt_of_le_of_lt hD h2)
    · refine (card_le_sum_of_subset (fun γ => rootsNear ι (listed.getD j [])
        (π' + algebraMap A B (ι γ) * π' ^ (m + 1)) (m + 1)) (R.kids m chi V T) _
        fun β hβ => ?_).trans ?_
      · obtain ⟨γ, hγ, hβγ⟩ := exists_child_of_mem_rootsNear hs hπ hβ
        by_cases hk : γ ∈ R.kids m chi V T
        · exact ⟨γ, hk, hβγ⟩
        · rw [hR.1.2 A B ι hs m chi π' hm hchi hπ hinv γ hγ hk j hj] at hβγ
          exact absurd hβγ (Finset.notMem_empty β)
      refine collect_count j _ h fun gamma hgamma l hl => ?_
      split at hl
      · exact absurd hl (by simp)
      · rename_i chi' hchild
        obtain ⟨hok', hinv'⟩ := child_inv hs hchi hinv
          (hs.model.reps_ok gamma (hR.1.1 _ _ _ _ _ hgamma)) hchild
        exact exploreR_sound hs hlisted htrie hR self fuel (m + 1) chi' l _ hl
          (Nat.le_add_left 1 m) hok' (addVal_child hπ hm _) hinv' j hj

/-- **Soundness of the whole new traversal**: the conclusion of `rootLeaves_sound`. -/
theorem rootLeavesR_sound (hs : Setting Bs p c e A B ι) [BEq σ] [LawfulBEq σ] (fuel : ℕ)
    {listed : List (List σ)} {trie : Trie σ}
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) {R : Rules σ}
    (hR : R.Sound Bs p c e trie listed) (self : ℕ) {phi : List σ}
    (hphi : okL (fun a => Bs.ok a = true) e phi) {π₀ : B} (hπ₀ : addVal B π₀ = 1)
    (hroot : (p : B) ^ c ∣ π₀ ^ e + evalL (fun a => algebraMap A B (ι a)) π₀ phi) {L : List ℕ}
    (h : rootLeavesR Bs c e fuel trie R self phi = some L) {j : ℕ} (hj : j < listed.length) :
    (allRoots ι B (listed.getD j [])).card ≤ L.count j := by
  classical
  refine (card_le_sum_of_subset (fun δ => rootsNear ι (listed.getD j [])
      (algebraMap A B (ι δ) * π₀) 1) (R.firsts phi) _ fun β hβ => ?_).trans ?_
  · obtain ⟨δ, hδ, hβδ⟩ := exists_first_of_mem_allRoots hs (hlisted j hj) hπ₀ hβ
    by_cases hk : δ ∈ R.firsts phi
    · exact ⟨δ, hk, hβδ⟩
    · rw [hR.2.2 A B ι hs phi π₀ hphi hπ₀ hroot δ hδ hk j hj] at hβδ
      exact absurd hβδ (Finset.notMem_empty β)
  refine collect_count j _ h fun delta hdelta l hl => ?_
  have hdtail := hR.2.1 phi delta hdelta
  have hdok := hs.model.reps_ok delta (List.mem_of_mem_tail hdtail)
  obtain ⟨h1, h2⟩ := scale_inv hs hphi hroot hdok
  refine exploreR_sound hs hlisted htrie hR self fuel 1 _ l _ hl le_rfl h1 ?_ h2 j hj
  rw [addVal_mul, hπ₀, hs.addVal_rep hdtail, zero_add]

end Tree

/-! ### Leaf functions -/

/-- A leaf function is sound: the conclusion of `rootLeaves_sound`, in every setting. -/
def LeafSound (Bs : Base σ) (p c e : ℕ) (listed : List (List σ))
    (leaves : ℕ → List σ → Option (List ℕ)) : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra A B] (ι : σ → A), Setting Bs p c e A B ι →
    ∀ (self : ℕ) (phi : List σ) (π₀ : B), okL (fun a => Bs.ok a = true) e phi →
      addVal B π₀ = 1 → (p : B) ^ c ∣ π₀ ^ e + evalL (fun a => algebraMap A B (ι a)) π₀ phi →
      ∀ L, leaves self phi = some L →
        ∀ j < listed.length, (allRoots ι B (listed.getD j [])).card ≤ L.count j

/-- The old traversal is a sound leaf function. -/
theorem leafSound_rootLeaves [BEq σ] [LawfulBEq σ] {Bs : Base σ} {p c e fuel : ℕ}
    {listed : List (List σ)} {trie : Trie σ}
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) :
    LeafSound Bs p c e listed (rootLeaves Bs c e fuel trie) := by
  intro A B _ _ _ _ _ _ _ ι hs self phi π₀ hphi hπ₀ hroot L hL j hj
  exact rootLeaves_sound hs fuel hlisted htrie self hphi hπ₀ hroot hL hj

/-- The new traversal, with sound rules, is a sound leaf function. -/
theorem leafSound_rootLeavesR [BEq σ] [LawfulBEq σ] {Bs : Base σ} {p c e fuel : ℕ}
    {listed : List (List σ)} {trie : Trie σ} {R : Rules σ}
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) (hR : R.Sound Bs p c e trie listed) :
    LeafSound Bs p c e listed (rootLeavesR Bs c e fuel trie R) := by
  intro A B _ _ _ _ _ _ _ ι hs self phi π₀ hphi hπ₀ hroot L hL j hj
  exact rootLeavesR_sound hs fuel hlisted htrie hR self hphi hπ₀ hroot hL hj

end Enumeration
