import Enumeration.Target

/-!
# A class checked in ranges of fields

`checkTargets_drop_of_take`: the check of the fields `t, …, t + k - 1` and the check of the
fields from `t + k` on give the check of the fields from `t` on. Nothing about the length of the
list of claims is used, so the lemma applies to a list that the kernel does not evaluate. The
files of `EnumerationNative` check a class in such ranges, one computation for each.
-/

namespace Enumeration

variable {σ : Type} {Bs : Base σ} {c e fuel : ℕ} {twists : List (σ → σ)} {trie : Trie σ}
  {listed : List (List σ)}

/-- A class is checked in ranges of fields: the fields `t, …, t + k - 1`, and those from `t + k`
on. -/
theorem checkTargets_drop_of_take {ws : List ℕ} {t k : ℕ}
    (h₁ : checkTargets Bs c e fuel twists trie listed t ((ws.drop t).take k) = true)
    (h₂ : checkTargets Bs c e fuel twists trie listed (t + k) (ws.drop (t + k)) = true) :
    checkTargets Bs c e fuel twists trie listed t (ws.drop t) = true := by
  have hsplit : ws.drop t = (ws.drop t).take k ++ ws.drop (t + k) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hsplit]
  refine checkTargets_append _ _ t h₁ ?_
  by_cases hk : k ≤ (ws.drop t).length
  · rw [List.length_take, Nat.min_eq_left hk]
    exact h₂
  · have : ws.drop (t + k) = [] := by
      rw [List.drop_eq_nil_iff]
      have := List.length_drop (i := t) (l := ws)
      omega
    rw [this]
    rfl

/-- The check of all the fields, from the check from the field `0` on. -/
theorem checkTargets_of_drop_zero {ws : List ℕ}
    (h : checkTargets Bs c e fuel twists trie listed 0 (ws.drop 0) = true) :
    checkTargets Bs c e fuel twists trie listed 0 ws = true := by
  simpa using h

end Enumeration
