import Enumeration.TrieParts
import Enumeration.Lookup

/-!
# A trie checked in parts

Statements about codes, lists and tries only.

* `Trie.Parts`: the children of a node, put together from parts that `Trie.partOK` has checked.
  The tries `ts` are the children number `d, d + 1, …` of a node, and their leaves are the listed
  polynomials number `i, …, j - 1`. A child is empty, or a part, or a node whose children are put
  together in the same way.
* `Trie.Parts.spec`: such children pass the test of `Trie.wf` for the children of a node, and
  their leaves are those that `trieOK` expects for that range of the list.
* `trieOK_of_parts`: if the children of the root are put together from parts and hold the whole
  list, then `trieOK` holds for the trie.

So `trieOK`, which the general theorems ask for, is proved for a long list by several
computations of the kernel instead of one. Where a trie is cut into parts is not trusted: a term
of `Trie.Parts` is checked like any proof.
-/

namespace Enumeration

variable {σ : Type}

namespace Trie

/-- `Parts Bs c e listed f path D d i j ts`: the tries `ts` are the children number
`d, d + 1, …` of a node with the bound `D` at the end of `path`, with the depth bound `f`, and
their leaves are the listed polynomials number `i, …, j - 1`. -/
inductive Parts [BEq σ] (Bs : Base σ) (c e : ℕ) (listed : List (List σ)) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → List (Trie σ) → Prop
  /-- No child is left. -/
  | nil {f path D d i} : Parts Bs c e listed f path D d i i []
  /-- An empty child. -/
  | empty {f path D d i j ts} : Parts Bs c e listed f path D (d + 1) i j ts →
      Parts Bs c e listed f path D d i j (empty :: ts)
  /-- A child that is checked by one computation, with `n` leaves. -/
  | part {f path D d i n j t ts} : partOK Bs c e listed D f (d :: path) i n t = true →
      Parts Bs c e listed f path D (d + 1) (i + n) j ts →
      Parts Bs c e listed f path D d i j (t :: ts)
  /-- A child that is a node, with its own children put together from parts. -/
  | node {f path D D' d i k j cs ts} : D' ≤ D →
      Parts Bs c e listed f (d :: path) D' 0 i k cs →
      Parts Bs c e listed (f + 1) path D (d + 1) k j ts →
      Parts Bs c e listed (f + 1) path D d i j (node D' cs :: ts)

end Trie

/-- The expected leaves of two lists, one after the other. -/
theorem expectedLeaves_append (Bs : Base σ) (c e : ℕ) : ∀ (i : ℕ) (a b : List (List σ)),
    expectedLeaves Bs c e i (a ++ b) =
      expectedLeaves Bs c e i a ++ expectedLeaves Bs c e (i + a.length) b
  | i, [], b => by simp [expectedLeaves]
  | i, q :: a, b => by
    rw [List.cons_append, expectedLeaves, expectedLeaves, expectedLeaves_append Bs c e (i + 1) a b,
      List.length_cons, List.cons_append]
    congr 3
    omega

/-- The expected leaves of the polynomials number `i, …, j - 1` are those of `i, …, k - 1`
followed by those of `k, …, j - 1`. -/
theorem expectedLeaves_range (Bs : Base σ) (c e : ℕ) (listed : List (List σ)) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k ≤ j) :
    expectedLeaves Bs c e i ((listed.drop i).take (j - i)) =
      expectedLeaves Bs c e i ((listed.drop i).take (k - i)) ++
        expectedLeaves Bs c e k ((listed.drop k).take (j - k)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hik
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hkj
  have h1 : i + n + n' - i = n + n' := by omega
  rw [h1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, List.take_add, expectedLeaves_append,
    List.drop_drop]
  by_cases h : n ≤ (listed.drop i).length
  · rw [List.length_take, min_eq_left h]
  · have : listed.drop (i + n) = [] := List.drop_eq_nil_of_le (by simp at h; omega)
    simp [this, expectedLeaves]

namespace Trie

theorem wf_empty (Bs : Base σ) (e f : ℕ) (path : List ℕ) :
    wf Bs e f path (empty : Trie σ) = true := by
  cases f <;> rfl

/-- **Children put together from parts are well formed, and their leaves are the expected
ones.** -/
theorem Parts.spec [BEq σ] [LawfulBEq σ] {Bs : Base σ} {c e : ℕ} {listed : List (List σ)}
    {f : ℕ} {path : List ℕ} {D d i j : ℕ} {ts : List (Trie σ)}
    (h : Parts Bs c e listed f path D d i j ts) :
    i ≤ j ∧ allChildren (fun d t => decide (t.maxD ≤ D) && wf Bs e f (d :: path) t) d ts = true ∧
      ts.flatMap (leaves f) = expectedLeaves Bs c e i ((listed.drop i).take (j - i)) := by
  induction h with
  | nil => simp [allChildren, expectedLeaves]
  | empty _ ih =>
    refine ⟨ih.1, ?_, by simpa using ih.2.2⟩
    rw [allChildren, ih.2.1, wf_empty]
    simp [maxD]
  | @part f path D d i n j t ts hp _ ih =>
    rw [partOK, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨by omega, ?_, ?_⟩
    · rw [allChildren, ih.2.1, Bool.and_true, Bool.and_eq_true]
      exact hp.1
    · rw [List.flatMap_cons, hp.2, ih.2.2,
        expectedLeaves_range Bs c e listed (Nat.le_add_right i n) ih.1, Nat.add_sub_cancel_left]
  | node hD _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, ?_, ?_⟩
    · rw [allChildren, ih2.2.1, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hD, ih1.2.1⟩
    · rw [List.flatMap_cons, leaves_node_succ, ih1.2.2, ih2.2.2,
        expectedLeaves_range Bs c e listed ih1.1 ih2.1]

end Trie

/-- **A trie checked in parts is a trie of the list.** -/
theorem trieOK_of_parts [BEq σ] [LawfulBEq σ] {Bs : Base σ} {c e : ℕ} {listed : List (List σ)}
    {D n : ℕ} {cs : List (Trie σ)} (hn : listed.length ≤ n)
    (h : Trie.Parts Bs c e listed (e * c) [] D 0 0 n cs) :
    trieOK Bs c e listed (.node D cs) = true := by
  obtain ⟨-, h1, h2⟩ := h.spec
  rw [trieOK, Bool.and_eq_true, beq_iff_eq]
  refine ⟨h1, ?_⟩
  rw [Trie.leaves_node_succ, h2, List.drop_zero, Nat.sub_zero, List.take_of_length_le hn]

end Enumeration
