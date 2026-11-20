import Enumeration.Tree

/-!
# The check of one field, and of a class

* `checkTarget_elim`: a successful `checkTarget … w t` gives, for each twist, the list of leaves
  of the tree started at the twisted polynomial; only `t` occurs in these lists, and their
  lengths add up to `w`.
* `checkTarget_sound_id`: for the trivial list of twists (residue degree `1`), in a setting in
  which the listed polynomial `t` has a root: it has at most `w` roots in `B`, and no other
  listed polynomial has any.
* `checkTarget_of_checkTargets`, `checkTargets_append`: a class is checked in pieces.
* `classOK_two_le`, `classOK_length`, `classOK_polyOK`, `classOK_massOK`: the parts of `classOK`.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

variable {σ : Type}

/-- `collect` returns the concatenation of the results. -/
theorem collect_eq_some {α : Type} {f : α → Option (List ℕ)} : ∀ {l : List α} {L : List ℕ},
    collect f l = some L → ∃ rs : List (List ℕ), List.Forall₂ (fun a r => f a = some r) l rs ∧
      L = rs.flatten
  | [], L, h => ⟨[], List.Forall₂.nil, by simpa [collect] using h.symm⟩
  | a :: as, L, h => by
    rw [collect] at h
    split at h
    · rename_i r rs' hr hrs
      obtain rfl : r ++ rs' = L := by simpa using h
      obtain ⟨rs, h1, rfl⟩ := collect_eq_some hrs
      exact ⟨r :: rs, List.Forall₂.cons hr h1, by simp⟩
    · exact absurd h (by simp)

variable {Bs : Base σ} {c e fuel : ℕ} {twists : List (σ → σ)} {trie : Trie σ}
  {listed : List (List σ)}

/-- What a successful `checkTarget` says, twist by twist. -/
theorem checkTarget_elim {w t : ℕ} (h : checkTarget Bs c e fuel twists trie listed w t = true) :
    ∃ Ls : List (List ℕ),
      List.Forall₂ (fun tw L => rootLeaves Bs c e fuel trie t ((listed.getD t []).map tw) = some L)
        twists Ls ∧ (∀ L ∈ Ls, ∀ x ∈ L, x = t) ∧ (Ls.map List.length).sum = w := by
  unfold checkTarget at h
  split at h
  · exact absurd h (by simp)
  · rename_i l hl
    rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨Ls, h1, rfl⟩ := collect_eq_some hl
    refine ⟨Ls, h1, fun L hL x hx => by simpa using h.1 x (List.mem_flatten.2 ⟨L, hL, hx⟩), ?_⟩
    rw [← h.2, List.length_flatten]

/-- `checkTargets` checks every target. -/
theorem checkTarget_of_checkTargets :
    ∀ {ws : List ℕ} {t₀ : ℕ}, checkTargets Bs c e fuel twists trie listed t₀ ws = true →
      ∀ k < ws.length, checkTarget Bs c e fuel twists trie listed (ws.getD k 0) (t₀ + k) = true
  | [], _, _, k, hk => by simp at hk
  | w :: ws, t₀, h, 0, _ => by
    rw [checkTargets, Bool.and_eq_true] at h
    simpa using h.1
  | w :: ws, t₀, h, k + 1, hk => by
    rw [checkTargets, Bool.and_eq_true] at h
    have := checkTarget_of_checkTargets h.2 k (by simpa using hk)
    have hk' : t₀ + 1 + k = t₀ + (k + 1) := by omega
    rw [hk'] at this
    simpa using this

/-- `checkTargets` on a concatenated list of claims splits into two runs, so that a class can be
checked in several pieces. -/
theorem checkTargets_append :
    ∀ (ws₁ ws₂ : List ℕ) (t₀ : ℕ), checkTargets Bs c e fuel twists trie listed t₀ ws₁ = true →
      checkTargets Bs c e fuel twists trie listed (t₀ + ws₁.length) ws₂ = true →
      checkTargets Bs c e fuel twists trie listed t₀ (ws₁ ++ ws₂) = true
  | [], ws₂, t₀, _, h₂ => by simpa using h₂
  | w :: ws₁, ws₂, t₀, h₁, h₂ => by
    rw [checkTargets, Bool.and_eq_true] at h₁
    rw [List.cons_append, checkTargets, Bool.and_eq_true]
    refine ⟨h₁.1, checkTargets_append ws₁ ws₂ (t₀ + 1) h₁.2 ?_⟩
    have : t₀ + 1 + ws₁.length = t₀ + (w :: ws₁).length := by simp; omega
    rw [this]
    exact h₂

/-! ### What `classOK` gives -/

theorem classOK_two_le {q f : ℕ} {ws : List ℕ}
    (h : classOK Bs q f c e listed ws = true) : 2 ≤ e := by
  simp only [classOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem classOK_length {q f : ℕ} {ws : List ℕ}
    (h : classOK Bs q f c e listed ws = true) : ws.length = listed.length := by
  simp only [classOK, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem classOK_polyOK {q f : ℕ} {ws : List ℕ}
    (h : classOK Bs q f c e listed ws = true) {j : ℕ} (hj : j < listed.length) :
    polyOK Bs c e (listed.getD j []) = true := by
  simp only [classOK, Bool.and_eq_true, List.all_eq_true] at h
  rw [getD_of_lt _ _ hj]
  exact h.1.2 _ (List.getElem_mem _)

theorem classOK_massOK {q f : ℕ} {ws : List ℕ}
    (h : classOK Bs q f c e listed ws = true) :
    massOK q f e ws (listed.map (discExp Bs c e)) = true := by
  simp only [classOK, Bool.and_eq_true] at h
  exact h.2

/-- **Soundness of the check of one field, without twists.** If `π₀ ∈ B` is a root of the listed
polynomial `t` and `checkTarget … [id] … w t` succeeds, then `t` has at most `w` roots in `B` and
no other listed polynomial has a root in `B`. -/
theorem checkTarget_sound_id [BEq σ] [LawfulBEq σ] {p : ℕ} {A B : Type*} [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra A B] {ι : σ → A} (hs : Setting Bs p c e A B ι)
    (hlisted : ∀ j < listed.length, polyOK Bs c e (listed.getD j []) = true)
    (htrie : trieOK Bs c e listed trie = true) {w t : ℕ} (ht : t < listed.length) {π₀ : B}
    (hroot : aeval π₀ (monicPoly ι (listed.getD t [])) = 0)
    (h : checkTarget Bs c e fuel [id] trie listed w t = true) :
    (allRoots ι B (listed.getD t [])).card ≤ w ∧
      ∀ j < listed.length, j ≠ t → allRoots ι B (listed.getD j []) = ∅ := by
  obtain ⟨Ls, h1, h2, h3⟩ := checkTarget_elim h
  obtain ⟨L, rfl, hL⟩ : ∃ L, Ls = [L] ∧
      rootLeaves Bs c e fuel trie t (listed.getD t []) = some L := by
    cases h1 with
    | cons hL htl =>
      cases htl
      exact ⟨_, rfl, by simpa using hL⟩
  have hok := hlisted t ht
  have hinv : (p : B) ^ c ∣ π₀ ^ e +
      evalL (fun a => algebraMap A B (ι a)) π₀ (listed.getD t []) := by
    rw [aeval_monicPoly, polyOK_length hok] at hroot
    rw [hroot]
    exact dvd_zero _
  have key := fun j (hj : j < listed.length) =>
    rootLeaves_sound hs fuel hlisted htrie t (polyOK_ok hok) (addVal_root_eq_one hs hok hroot)
      hinv hL hj
  have hw : L.length = w := by simpa using h3
  refine ⟨(key t ht).trans (hw ▸ List.count_le_length), fun j hj hjt => ?_⟩
  have hcount : L.count j = 0 :=
    List.count_eq_zero.2 fun hmem => hjt (h2 L (by simp) j hmem)
  exact Finset.card_eq_zero.1 (Nat.le_zero.1 (hcount ▸ key j hj))

end Enumeration
