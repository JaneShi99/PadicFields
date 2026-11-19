import Enumeration.Spec

/-!
# The trie lookup finds every listed polynomial that agrees

Statements about natural numbers, lists and tries only.

* `digit_eq_of_agrees`: two polynomials that pass `agrees p c e V` have the same digits at all
  levels below `min V (e * c)`.
* `Trie.mem_descend`: in a well-formed trie, following the digits of `χ` loses no leaf whose
  polynomial has those digits.
* `Trie.lookup_spec`: if `trieOK p c e listed trie` and the listed polynomial `j` passes `agrees`
  against `χ`, then `j` is among the indices of `trie.lookup p c e V χ` and its different
  exponent is bounded by `maxD` of that part of the trie.
-/

namespace Enumeration

/-! ### Digits -/

/-- A congruence modulo `p ^ N` gives equal digits at the levels of `p`-adic digit `< N`. -/
theorem digit_eq_of_mod_eq {p e : ℕ} {a b : List ℕ} {H N : ℕ} (hN : H / e + 1 ≤ N)
    (h : a.getD (H % e) 0 % p ^ N = b.getD (H % e) 0 % p ^ N) : digit p e a H = digit p e b H := by
  have key : ∀ x : ℕ, x / p ^ (H / e) % p = x % p ^ N % (p ^ (H / e) * p) / p ^ (H / e) := by
    intro x
    rw [Nat.mod_mod_of_dvd _ (by rw [← pow_succ]; exact pow_dvd_pow p hN),
      Nat.mod_mul_right_div_self]
  unfold digit
  rw [key, key, h]

/-- What `agrees` compares. -/
theorem forall_of_agrees (p c e V : ℕ) : ∀ (i₀ : ℕ) (as bs : List ℕ),
    agrees p c e V i₀ as bs = true →
    ∀ k < as.length, as.getD k 0 % p ^ min c ((V - (i₀ + k) + (e - 1)) / e) =
      bs.getD k 0 % p ^ min c ((V - (i₀ + k) + (e - 1)) / e)
  | _, [], _, _, k, hk => by simp at hk
  | _, _ :: _, [], h, _, _ => by simp [agrees] at h
  | i₀, a :: as, b :: bs, h, k, hk => by
    rw [agrees, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := forall_of_agrees p c e V (i₀ + 1) as bs h.2 k (by simpa using hk)
      have hik : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [hik] at this
      simpa using this

/-- Polynomials that pass `agrees p c e V` have the same digits at the levels below
`min V (e * c)`. -/
theorem digit_eq_of_agrees {p c e V : ℕ} (he : 0 < e) {chi psi : List ℕ} (hchi : chi.length = e)
    (h : agrees p c e V 0 chi psi = true) {H : ℕ} (hV : H < V) (hc : H < e * c) :
    digit p e chi H = digit p e psi H := by
  have h1 := forall_of_agrees p c e V 0 chi psi h (H % e) (by rw [hchi]; exact Nat.mod_lt _ he)
  rw [Nat.zero_add] at h1
  refine digit_eq_of_mod_eq (le_min ?_ ?_) h1
  · exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul he).2 (by rwa [Nat.mul_comm] at hc))
  · rw [Nat.le_div_iff_mul_le he]
    have h2 := Nat.div_add_mod H e
    have h3 : (H / e + 1) * e = e * (H / e) + e := by ring
    omega

namespace Trie

/-! ### Leaves -/

@[simp] theorem leaves_empty (f : ℕ) : leaves f empty = [] := by cases f <;> rfl

@[simp] theorem leaves_leaf (f idx D : ℕ) (poly : List ℕ) :
    leaves f (leaf idx D poly) = [(idx, D, poly)] := by cases f <;> rfl

@[simp] theorem leaves_node_zero (D : ℕ) (cs : List Trie) : leaves 0 (node D cs) = [] := rfl

@[simp] theorem leaves_node_succ (f D : ℕ) (cs : List Trie) :
    leaves (f + 1) (node D cs) = cs.flatMap (leaves f) := rfl

/-- More depth shows more leaves. -/
theorem leaves_mono : ∀ (f : ℕ) (t : Trie) {ℓ : ℕ × ℕ × List ℕ}, ℓ ∈ leaves f t →
    ℓ ∈ leaves (f + 1) t
  | _, empty, _, h => by simp at h
  | _, leaf _ _ _, _, h => by simpa using h
  | 0, node _ _, _, h => by simp at h
  | f + 1, node _ cs, ℓ, h => by
    rw [leaves_node_succ, List.mem_flatMap] at h ⊢
    obtain ⟨t, ht, hℓ⟩ := h
    exact ⟨t, ht, leaves_mono f t hℓ⟩

theorem allChildren_spec {g : ℕ → Trie → Bool} : ∀ (cs : List Trie) (i : ℕ),
    allChildren g i cs = true → ∀ (d : ℕ) (h : d < cs.length), g (i + d) cs[d] = true
  | [], _, _, d, h => by simp at h
  | t :: ts, i, hg, 0, _ => by
    rw [allChildren, Bool.and_eq_true] at hg
    simpa using hg.1
  | t :: ts, i, hg, d + 1, h => by
    rw [allChildren, Bool.and_eq_true] at hg
    have := allChildren_spec ts (i + 1) hg.2 d (by simpa using h)
    have hid : i + 1 + d = i + (d + 1) := by omega
    rw [hid] at this
    simpa using this

/-- A leaf below a well-formed node lies below one of its children, which is well formed. -/
theorem exists_child {p e f D : ℕ} {path : List ℕ} {cs : List Trie}
    (hwf : wf p e (f + 1) path (node D cs) = true) {ℓ : ℕ × ℕ × List ℕ}
    (hℓ : ℓ ∈ leaves (f + 1) (node D cs)) :
    ∃ (d : ℕ) (h : d < cs.length),
      ℓ ∈ leaves f cs[d] ∧ cs[d].maxD ≤ D ∧ wf p e f (d :: path) cs[d] = true := by
  rw [leaves_node_succ, List.mem_flatMap] at hℓ
  obtain ⟨t, ht, hℓ⟩ := hℓ
  obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.1 ht
  have h := allChildren_spec cs 0 hwf d hd
  rw [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨d, hd, hℓ, h.1, h.2⟩

/-- A leaf of a well-formed trie has the digits of the path that leads to it. -/
theorem digitsRev_of_mem {p e : ℕ} : ∀ (f : ℕ) (path : List ℕ) (t : Trie),
    wf p e f path t = true → ∀ ℓ ∈ leaves f t, digitsRev p e ℓ.2.2 path.length = path
  | _, _, empty, _, _, h => by simp at h
  | f, path, leaf idx D poly, hwf, ℓ, h => by
    obtain rfl : ℓ = (idx, D, poly) := by simpa using h
    have : wf p e f path (leaf idx D poly) = (digitsRev p e poly path.length == path) := by
      cases f <;> rfl
    rw [this, beq_iff_eq] at hwf
    exact hwf
  | 0, _, node _ _, _, _, h => by simp at h
  | f + 1, path, node D cs, hwf, ℓ, h => by
    obtain ⟨d, hd, hℓ, -, hwf'⟩ := exists_child hwf h
    have := digitsRev_of_mem f (d :: path) cs[d] hwf' ℓ hℓ
    rw [List.length_cons, digitsRev, List.cons.injEq] at this
    exact this.2

/-- The digit of a leaf at the level of a node is the number of the child it lies below. -/
theorem digit_of_mem_child {p e f : ℕ} {path : List ℕ} {t : Trie} {d : ℕ}
    (hwf : wf p e f (d :: path) t = true) {ℓ : ℕ × ℕ × List ℕ} (hℓ : ℓ ∈ leaves f t) :
    digit p e ℓ.2.2 path.length = d := by
  have := digitsRev_of_mem f (d :: path) t hwf ℓ hℓ
  rw [List.length_cons, digitsRev, List.cons.injEq] at this
  exact this.1

/-- `maxD` bounds the different exponents of the leaves below. -/
theorem le_maxD_of_mem {p e : ℕ} : ∀ (f : ℕ) (path : List ℕ) (t : Trie),
    wf p e f path t = true → ∀ ℓ ∈ leaves f t, ℓ.2.1 ≤ t.maxD
  | _, _, empty, _, _, h => by simp at h
  | _, _, leaf idx D poly, _, ℓ, h => by
    obtain rfl : ℓ = (idx, D, poly) := by simpa using h
    exact le_rfl
  | 0, _, node _ _, _, _, h => by simp at h
  | f + 1, path, node D cs, hwf, ℓ, h => by
    obtain ⟨d, hd, hℓ, hmax, hwf'⟩ := exists_child hwf h
    exact (le_maxD_of_mem f (d :: path) cs[d] hwf' ℓ hℓ).trans hmax

/-! ### The lookup -/

/-- **Following digits loses no leaf with those digits.** -/
theorem mem_descend {p e : ℕ} (chi : List ℕ) : ∀ (n f H : ℕ) (path : List ℕ) (t : Trie),
    wf p e f path t = true → path.length = H → ∀ ℓ ∈ leaves f t,
    (∀ H', H ≤ H' → H' < H + n → digit p e chi H' = digit p e ℓ.2.2 H') →
    ℓ ∈ leaves f (descend p e chi n H t) ∧ ℓ.2.1 ≤ (descend p e chi n H t).maxD
  | 0, f, _, path, t, hwf, _, ℓ, hℓ, _ => ⟨hℓ, le_maxD_of_mem f path t hwf ℓ hℓ⟩
  | _ + 1, _, _, _, empty, _, _, _, hℓ, _ => by simp at hℓ
  | _ + 1, f, _, path, leaf idx D poly, hwf, _, ℓ, hℓ, _ =>
    ⟨hℓ, le_maxD_of_mem f path (leaf idx D poly) hwf ℓ hℓ⟩
  | _ + 1, 0, _, _, node _ _, _, _, _, hℓ, _ => by simp at hℓ
  | n + 1, f + 1, H, path, node D cs, hwf, hH, ℓ, hℓ, hdig => by
    obtain ⟨d, hd, hℓ', -, hwf'⟩ := exists_child hwf hℓ
    have hd' : digit p e chi H = d := by
      rw [hdig H le_rfl (by omega), ← hH]
      exact digit_of_mem_child hwf' hℓ'
    have hstep : descend p e chi (n + 1) H (node D cs) = descend p e chi n (H + 1) cs[d] := by
      rw [descend, hd', getD_of_lt _ _ hd]
    rw [hstep]
    obtain ⟨h1, h2⟩ := mem_descend chi n f (H + 1) (d :: path) cs[d] hwf' (by simp [hH]) ℓ hℓ'
      fun H' h1 h2 => hdig H' (by omega) (by omega)
    exact ⟨leaves_mono f _ h1, h2⟩

theorem mem_expectedLeaves (p c e : ℕ) : ∀ (listed : List (List ℕ)) (i j : ℕ)
    (hj : j < listed.length),
    (i + j, discExp p c (p ^ c) e listed[j], listed[j]) ∈ expectedLeaves p c e i listed
  | [], _, _, hj => by simp at hj
  | q :: qs, i, 0, _ => by simp [expectedLeaves]
  | q :: qs, i, j + 1, hj => by
    have := mem_expectedLeaves p c e qs (i + 1) j (by simpa using hj)
    have hij : i + 1 + j = i + (j + 1) := by omega
    rw [hij] at this
    rw [expectedLeaves]
    exact List.mem_cons_of_mem _ (by simpa using this)

theorem indices_of_isEmpty {t : Trie} (h : t.isEmpty = true) (f : ℕ) : t.indices f = [] := by
  cases t <;> simp_all [isEmpty, indices]

/-- **The lookup finds every listed polynomial that agrees.** -/
theorem lookup_spec {p c e : ℕ} (he : 0 < e) {listed : List (List ℕ)} {trie : Trie}
    (htrie : trieOK p c e listed trie = true) {j : ℕ} (hj : j < listed.length) {chi : List ℕ}
    (hchi : chi.length = e) {V : ℕ} (hag : agrees p c e V 0 chi (listed.getD j []) = true) :
    j ∈ (trie.lookup p c e V chi).indices (e * c + 1) ∧
      discExp p c (p ^ c) e (listed.getD j []) ≤ (trie.lookup p c e V chi).maxD := by
  rw [trieOK, Bool.and_eq_true, beq_iff_eq] at htrie
  obtain ⟨hwf, hleaves⟩ := htrie
  rw [getD_of_lt _ _ hj] at hag ⊢
  have hmem := mem_expectedLeaves p c e listed 0 j hj
  rw [Nat.zero_add, ← hleaves] at hmem
  obtain ⟨h1, h2⟩ := mem_descend chi (min V (e * c)) (e * c + 1) 0 [] trie hwf rfl _ hmem
    fun H' _ hH' => digit_eq_of_agrees he hchi hag
      (lt_of_lt_of_le (by simpa using hH') (min_le_left _ _))
      (lt_of_lt_of_le (by simpa using hH') (min_le_right _ _))
  rw [lookup]
  generalize descend p e chi (min V (e * c)) 0 trie = T at h1 h2
  cases T with
  | empty => simp at h1
  | leaf idx D poly =>
    obtain ⟨rfl, rfl, rfl⟩ : j = idx ∧ discExp p c (p ^ c) e listed[j] = D ∧ listed[j] = poly := by
      simpa using h1
    simp [confirm, hag, indices, maxD]
  | node D cs => exact ⟨List.mem_map_of_mem (f := (·.1)) h1, h2⟩

end Trie

end Enumeration
