import Enumeration.RuleC
import Enumeration.Lookup

/-!
# The digits that rule C allows

Statements about codes, lists and tries only.

* `Trie.leaves_of_wf`: a well-formed trie has no leaf beyond its depth bound.
* `Trie.descend_spec`: in a well-formed trie, following digits only loses leaves, and a node that
  is reached after `n` digits from level `H` is well formed with a path of length `H + n`.
* `mem_allowedDigits`: for a level `V < e c`, a listed polynomial that is among the indices of
  `trie.lookup Bs c e V χ` has its digit of level `V` in `allowedDigits` of that lookup.

The lookup follows `V` digits of `χ` from the root of the trie. If it ends at a node, the path to
that node has length `V`, so the polynomials below it are sorted into its children by their
digit of level `V`. If it ends at a leaf, that leaf is the polynomial.
-/

namespace Enumeration

variable {σ : Type}

namespace Trie

variable {Bs : Base σ}

/-- A well-formed trie has no leaf beyond its depth bound, whatever depth is used. -/
theorem leaves_of_wf {e : ℕ} : ∀ (f : ℕ) (path : List ℕ) (t : Trie σ),
    wf Bs e f path t = true → ∀ (F : ℕ) {ℓ : ℕ × ℕ × List σ}, ℓ ∈ leaves F t → ℓ ∈ leaves f t
  | _, _, empty, _, _, _, h => by simp at h
  | _, _, leaf _ _ _, _, _, _, h => by simpa using h
  | 0, _, node _ _, hwf, _, _, _ => by simp [wf] at hwf
  | _ + 1, _, node _ _, _, 0, _, h => by simp at h
  | f + 1, path, node D cs, hwf, F + 1, ℓ, h => by
    rw [leaves_node_succ, List.mem_flatMap] at h ⊢
    obtain ⟨t, ht, hℓ⟩ := h
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.1 ht
    have h := allChildren_spec cs 0 hwf d hd
    rw [Nat.zero_add, Bool.and_eq_true] at h
    exact ⟨_, ht, leaves_of_wf f (d :: path) cs[d] h.2 F hℓ⟩

/-- A leaf of `expectedLeaves` is a listed polynomial with its index and different exponent. -/
theorem of_mem_expectedLeaves (c e : ℕ) : ∀ (listed : List (List σ)) (i : ℕ)
    {ℓ : ℕ × ℕ × List σ}, ℓ ∈ expectedLeaves Bs c e i listed →
    ∃ (k : ℕ) (h : k < listed.length), ℓ = (i + k, discExp Bs c e listed[k], listed[k])
  | [], _, _, h => by simp [expectedLeaves] at h
  | q :: qs, i, ℓ, h => by
    rw [expectedLeaves, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := of_mem_expectedLeaves c e qs (i + 1) h
      refine ⟨k + 1, by simpa using hk, ?_⟩
      simp only [List.getElem_cons_succ]
      congr 1
      omega

/-- Following digits from an empty trie gives the empty trie. -/
theorem descend_empty {e : ℕ} (chi : List σ) (n H : ℕ) :
    descend Bs e chi n H (empty : Trie σ) = empty := by
  cases n <;> rfl

/-- **Following digits only loses leaves, and leads to well-formed nodes.** -/
theorem descend_spec {e : ℕ} (chi : List σ) : ∀ (n f H : ℕ) (path : List ℕ) (t : Trie σ),
    wf Bs e f path t = true → path.length = H →
    (∀ (F : ℕ) (ℓ : ℕ × ℕ × List σ), ℓ ∈ leaves F (descend Bs e chi n H t) → ℓ ∈ leaves f t) ∧
    ∀ D cs, descend Bs e chi n H t = node D cs →
      ∃ (f' : ℕ) (path' : List ℕ), wf Bs e (f' + 1) path' (node D cs) = true ∧
        path'.length = H + n
  | 0, f, H, path, t, hwf, hH => by
    refine ⟨fun F ℓ h => leaves_of_wf f path t hwf F h, fun D cs h => ?_⟩
    change t = node D cs at h
    subst h
    cases f with
    | zero => simp [wf] at hwf
    | succ f => exact ⟨f, path, hwf, hH⟩
  | _ + 1, _, _, _, empty, _, _ =>
    ⟨fun F ℓ h => by simp [descend] at h, fun D cs h => by cases h⟩
  | _ + 1, f, _, path, leaf idx D poly, hwf, _ =>
    ⟨fun F ℓ h => leaves_of_wf f path _ hwf F h, fun D cs h => by cases h⟩
  | _ + 1, 0, _, _, node _ _, hwf, _ => by simp [wf] at hwf
  | n + 1, f + 1, H, path, node D cs, hwf, hH => by
    have hstep : descend Bs e chi (n + 1) H (node D cs) =
        descend Bs e chi n (H + 1) (cs.getD (digit Bs e chi H) empty) := by
      rw [descend]
    rw [hstep]
    by_cases hd : digit Bs e chi H < cs.length
    · rw [getD_of_lt _ _ hd]
      have h := allChildren_spec cs 0 hwf _ hd
      rw [Nat.zero_add, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := descend_spec chi n f (H + 1) (_ :: path) _ h.2 (by simp [hH])
      refine ⟨fun F ℓ hℓ => ?_, fun D' cs' h' => ?_⟩
      · rw [leaves_node_succ, List.mem_flatMap]
        exact ⟨_, List.getElem_mem hd, h1 F ℓ hℓ⟩
      · obtain ⟨f', path', h3, h4⟩ := h2 D' cs' h'
        exact ⟨f', path', h3, by omega⟩
    · rw [getD_of_le _ _ (by omega), descend_empty]
      exact ⟨fun F ℓ hℓ => by simp at hℓ, fun D' cs' h' => by cases h'⟩

end Trie

/-- **The digit of level `V` of a polynomial in the lookup is allowed.** -/
theorem mem_allowedDigits [BEq σ] [LawfulBEq σ] {Bs : Base σ} {c e V : ℕ}
    {listed : List (List σ)} {trie : Trie σ} (htrie : trieOK Bs c e listed trie = true)
    {chi : List σ} {j : ℕ} (hmem : j ∈ (trie.lookup Bs c e V chi).indices (e * c + 1))
    (hV : V < e * c) :
    digit Bs e (listed.getD j []) V ∈ allowedDigits Bs e V (trie.lookup Bs c e V chi) := by
  rw [trieOK, Bool.and_eq_true, beq_iff_eq] at htrie
  obtain ⟨hwf, hleaves⟩ := htrie
  have hspec := Trie.descend_spec chi V (e * c + 1) 0 [] trie hwf rfl
  rw [Trie.lookup, min_eq_left hV.le] at hmem ⊢
  generalize Trie.descend Bs e chi V 0 trie = T at hspec hmem ⊢
  obtain ⟨h1, h2⟩ := hspec
  have hlisted : ∀ F ℓ, ℓ ∈ T.leaves F → ∃ h : ℓ.1 < listed.length, ℓ.2.2 = listed[ℓ.1] := by
    intro F ℓ hℓ
    have := h1 F ℓ hℓ
    rw [hleaves] at this
    obtain ⟨k, hk, rfl⟩ := Trie.of_mem_expectedLeaves c e listed 0 this
    simpa using hk
  cases T with
  | empty => simp [Trie.confirm, Trie.indices] at hmem
  | leaf idx D poly =>
    simp only [Trie.confirm] at hmem ⊢
    split_ifs at hmem ⊢
    · obtain rfl : j = idx := by simpa [Trie.indices] using hmem
      obtain ⟨hj, hpoly⟩ := hlisted 0 (j, D, poly) (by simp)
      rw [allowedDigits, getD_of_lt _ _ hj, ← hpoly]
      exact List.mem_singleton_self _
    · simp [Trie.indices] at hmem
  | node D cs =>
    simp only [Trie.confirm, Trie.indices, List.mem_map] at hmem ⊢
    obtain ⟨ℓ, hℓ, rfl⟩ := hmem
    obtain ⟨hj, hpoly⟩ := hlisted _ ℓ hℓ
    obtain ⟨f', path', hwf', hlen⟩ := h2 D cs rfl
    rw [Nat.zero_add] at hlen
    obtain ⟨d, hd, hℓ', -, hwfd⟩ :=
      Trie.exists_child hwf' (Trie.leaves_of_wf _ _ _ hwf' _ hℓ)
    have hdig := Trie.digit_of_mem_child hwfd hℓ'
    rw [hlen, hpoly] at hdig
    rw [getD_of_lt _ _ hj, hdig, allowedDigits, List.mem_filterMap]
    refine ⟨(d, cs[d]), List.mem_iff_getElem.2 ⟨d, by simpa using hd, by simp⟩, ?_⟩
    cases h : cs[d] with
    | empty => rw [h] at hℓ'; simp at hℓ'
    | _ => simp [Trie.isEmpty]

end Enumeration
