import Enumeration.Checker
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# What the checker's bookkeeping computes

Statements about natural numbers, codes and lists only:

* `le_vp_iff`: `vp p c n` is the largest `k ≤ c` with `p ^ k ∣ n`; `vp_mod`: it only depends on
  `n` modulo `p ^ c`.
* `isPascal_pascalRows`: the table of binomial coefficients.
* `levelBound_le`, `levelBound_le_term`: `levelBound` is at most `e * c` and at most each term
  `e * v_p(C(i, j) χ_i) + (i - j) + (m + 1) j`.
* `discExp_eq_term`: `discExp`, when below `e * c`, is attained at some index.
* `agrees_of_forall`, `forall_of_agrees`: `agrees` is the conjunction of the coefficientwise
  congruences.
* `collect_count`: `collect` concatenates, so counts add up.
-/

namespace Enumeration

/-! ### `vp` -/

theorem vp_le (p : ℕ) : ∀ c n : ℕ, vp p c n ≤ c
  | 0, _ => le_rfl
  | c + 1, n => by
    rw [vp]
    split_ifs
    · exact Nat.succ_le_succ (vp_le p c _)
    · exact Nat.zero_le _

theorem le_vp_iff {p : ℕ} (hp : 1 < p) : ∀ c n k : ℕ, k ≤ c → (k ≤ vp p c n ↔ p ^ k ∣ n)
  | 0, n, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    simp
  | c + 1, n, 0, _ => by simp
  | c + 1, n, k + 1, hk => by
    rw [vp]
    split_ifs with h
    · have hpn : p ∣ n := Nat.dvd_of_mod_eq_zero h
      rw [Nat.add_le_add_iff_right, le_vp_iff hp c (n / p) k (Nat.le_of_succ_le_succ hk), pow_succ]
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q, by rw [← Nat.div_mul_cancel hpn, hq]; ring⟩
      · intro hd
        exact Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
    · simp only [Nat.le_zero, Nat.add_one_ne_zero, false_iff]
      intro hd
      exact h (Nat.mod_eq_zero_of_dvd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hd))

theorem vp_mod {p : ℕ} (hp : 1 < p) (c n : ℕ) : vp p c (n % p ^ c) = vp p c n := by
  have key : ∀ k ≤ c, (k ≤ vp p c (n % p ^ c) ↔ k ≤ vp p c n) := fun k hk => by
    rw [le_vp_iff hp c _ k hk, le_vp_iff hp c _ k hk, Nat.dvd_mod_iff (pow_dvd_pow p hk)]
  exact le_antisymm ((key _ (vp_le p c _)).1 le_rfl) ((key _ (vp_le p c _)).2 le_rfl)

/-! ### Lists -/

/-! ### Lists -/

theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem getD_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-! ### Pascal's triangle -/

/-- `rows` holds the rows `0, …, e` of Pascal's triangle. -/
def IsPascal (rows : List (List ℕ)) (e : ℕ) : Prop :=
  rows.length = e + 1 ∧
    ∀ i ≤ e, (rows.getD i []).length = i + 1 ∧ ∀ j, (rows.getD i []).getD j 0 = i.choose j

theorem length_pascalNext (r : List ℕ) : (pascalNext r).length = r.length + 1 := by
  simp [pascalNext]

theorem getD_pascalNext {i : ℕ} {r : List ℕ} (hlen : r.length = i + 1)
    (hr : ∀ j, r.getD j 0 = i.choose j) (j : ℕ) : (pascalNext r).getD j 0 = (i + 1).choose j := by
  by_cases hj : j < r.length + 1
  · have h1 : j < (pascalNext r).length := by rw [length_pascalNext]; exact hj
    rw [getD_of_lt _ _ h1]
    simp only [pascalNext, List.getElem_zipWith]
    cases j with
    | zero =>
      have h0 := hr 0
      rw [getD_of_lt _ _ (by omega)] at h0
      simp [List.getElem_append_left (show 0 < r.length by omega), h0]
    | succ j =>
      have hj' : j < r.length := by omega
      have ha : (0 :: r)[j + 1]'(by simp; omega) = i.choose j := by
        have := hr j
        rw [getD_of_lt _ _ hj'] at this
        simpa using this
      have hb : (r ++ [0])[j + 1]'(by simp; omega) = i.choose (j + 1) := by
        by_cases hj2 : j + 1 < r.length
        · have := hr (j + 1)
          rw [getD_of_lt _ _ hj2] at this
          rw [List.getElem_append_left hj2, this]
        · have hj3 : j + 1 = r.length := by omega
          rw [List.getElem_append_right (by omega)]
          simp only [hj3, Nat.sub_self, List.getElem_cons_zero]
          rw [← hj3, hlen] at *
          exact (Nat.choose_eq_zero_of_lt (by omega)).symm
      rw [ha, hb, Nat.choose_succ_succ]
  · rw [getD_of_le _ _ (by rw [length_pascalNext]; omega)]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

theorem length_pascalRows : ∀ (n : ℕ) (r : List ℕ), (pascalRows n r).length = n + 1
  | 0, _ => rfl
  | n + 1, r => by simp [pascalRows, length_pascalRows n]

theorem getD_pascalRows : ∀ (n i₀ : ℕ) (r : List ℕ), r.length = i₀ + 1 →
    (∀ j, r.getD j 0 = i₀.choose j) → ∀ k ≤ n,
      ((pascalRows n r).getD k []).length = i₀ + k + 1 ∧
        ∀ j, ((pascalRows n r).getD k []).getD j 0 = (i₀ + k).choose j
  | 0, i₀, r, hlen, hr, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    simpa [pascalRows] using ⟨hlen, hr⟩
  | n + 1, i₀, r, hlen, hr, 0, _ => by simpa [pascalRows] using ⟨hlen, hr⟩
  | n + 1, i₀, r, hlen, hr, k + 1, hk => by
    have := getD_pascalRows n (i₀ + 1) (pascalNext r) (by rw [length_pascalNext, hlen])
      (getD_pascalNext hlen hr) k (Nat.le_of_succ_le_succ hk)
    simpa [pascalRows, Nat.add_assoc, Nat.add_comm 1 k] using this

theorem isPascal_pascalRows (e : ℕ) : IsPascal (pascalRows e [1]) e := by
  refine ⟨length_pascalRows e _, fun i hi => ?_⟩
  have := getD_pascalRows e 0 [1] rfl (fun j => by cases j <;> simp) i hi
  simpa using this

/-! ### `rowBound` and `levelBound` -/

section Bounds

variable {σ : Type} (Bs : Base σ)

theorem rowBound_le_acc (e m i : ℕ) (a : σ) : ∀ (bs : List ℕ) (j acc : ℕ),
    rowBound Bs e m i a j bs acc ≤ acc
  | [], _, _ => le_rfl
  | _ :: bs, j, _ => (rowBound_le_acc e m i a bs (j + 1) _).trans (min_le_left _ _)

theorem rowBound_le_term (e m i : ℕ) (a : σ) : ∀ (bs : List ℕ) (j acc k : ℕ), k < bs.length →
    rowBound Bs e m i a j bs acc ≤
      e * Bs.vp (Bs.ops.nsmul (bs.getD k 0) a) + (i - (j + k)) + (m + 1) * (j + k)
  | b :: bs, j, acc, 0, _ => by
    simpa [rowBound] using
      (rowBound_le_acc Bs e m i a bs (j + 1) _).trans (min_le_right _ _)
  | b :: bs, j, acc, k + 1, hk => by
    have h := rowBound_le_term e m i a bs (j + 1) (min acc
      (e * Bs.vp (Bs.ops.nsmul b a) + (i - j) + (m + 1) * j)) k (by simpa using hk)
    have hjk : j + 1 + k = j + (k + 1) := by omega
    rw [hjk] at h
    simpa [rowBound] using h

theorem levelBoundAux_le_acc (e m : ℕ) : ∀ (as : List σ) (rs : List (List ℕ)) (i acc : ℕ),
    levelBoundAux Bs e m i as rs acc ≤ acc
  | [], _, _, _ => by simp [levelBoundAux]
  | _ :: _, [], _, _ => by simp [levelBoundAux]
  | a :: as, r :: rs, i, acc => by
    rw [levelBoundAux]
    exact (levelBoundAux_le_acc e m as rs (i + 1) _).trans (rowBound_le_acc ..)

theorem levelBoundAux_le_term (e m : ℕ) (d : σ) :
    ∀ (as : List σ) (rs : List (List ℕ)) (i₀ acc k j : ℕ), k < as.length → k < rs.length →
      j < (rs.getD k []).tail.length →
      levelBoundAux Bs e m i₀ as rs acc ≤
        e * Bs.vp (Bs.ops.nsmul ((rs.getD k []).tail.getD j 0) (as.getD k d)) +
          (i₀ + k - (1 + j)) + (m + 1) * (1 + j)
  | a :: as, r :: rs, i₀, acc, 0, j, _, _, hj => by
    rw [levelBoundAux]
    refine (levelBoundAux_le_acc Bs e m as rs (i₀ + 1) _).trans ?_
    simpa using rowBound_le_term Bs e m i₀ a r.tail 1 acc j (by simpa using hj)
  | a :: as, r :: rs, i₀, acc, k + 1, j, hk, hk', hj => by
    rw [levelBoundAux]
    have h := levelBoundAux_le_term e m d as rs (i₀ + 1) (rowBound Bs e m i₀ a 1 r.tail acc)
      k j (by simpa using hk) (by simpa using hk') (by simpa using hj)
    have hik : i₀ + 1 + k = i₀ + (k + 1) := by omega
    rw [hik] at h
    simpa using h

theorem levelBound_le (c e m : ℕ) (rows : List (List ℕ)) (chi : List σ) :
    levelBound Bs c e m rows chi ≤ e * c :=
  levelBoundAux_le_acc ..

theorem levelBound_le_term {c e m : ℕ} {rows : List (List ℕ)} (hrows : IsPascal rows e)
    {chi : List σ} (hchi : chi.length = e) {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (hi : i ≤ e) :
    levelBound Bs c e m rows chi ≤
      e * Bs.vp (Bs.ops.nsmul (i.choose j) ((chi ++ [Bs.ops.one]).getD i Bs.ops.zero)) + (i - j) +
        (m + 1) * j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
  obtain ⟨hlen, hrow⟩ := hrows
  obtain ⟨hrl, hrc⟩ := hrow i hi
  have htl : (rows.getD i []).tail.length = i := by rw [List.length_tail, hrl]; rfl
  have hget : (rows.getD i []).tail.getD j 0 = i.choose (1 + j) := by
    rw [← hrc (1 + j)]
    generalize rows.getD i [] = r at hrl
    cases r with
    | nil => simp at hrl
    | cons a l => rw [Nat.add_comm 1 j]; rfl
  have h := levelBoundAux_le_term Bs e m Bs.ops.zero (chi ++ [Bs.ops.one]) rows 0 (e * c) i j
    (by simp [hchi]; omega) (by omega) (by omega)
  rw [hget] at h
  simpa [levelBound] using h

/-! ### `discExp` -/

theorem discExpAux_eq (e : ℕ) (d : σ) : ∀ (as : List σ) (i₀ acc : ℕ),
    discExpAux Bs e i₀ as acc = acc ∨ ∃ k < as.length, i₀ + k ≠ 0 ∧
      discExpAux Bs e i₀ as acc =
        e * Bs.vp (Bs.ops.nsmul (i₀ + k) (as.getD k d)) + (i₀ + k - 1)
  | [], _, _ => Or.inl rfl
  | a :: as, i₀, acc => by
    rw [discExpAux]
    rcases discExpAux_eq e d as (i₀ + 1) _ with h | ⟨k, hk, -, h⟩
    · rw [h]
      split_ifs with h0
      · exact Or.inl rfl
      · rcases min_choice acc (e * Bs.vp (Bs.ops.nsmul i₀ a) + (i₀ - 1)) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨0, by simp, by simpa using h0, by simpa using h'⟩
    · refine Or.inr ⟨k + 1, by simpa using hk, by omega, ?_⟩
      have hik : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [h, hik]
      simp

/-- Below `e * c`, the value of `discExp` is the term of some index `i + 1`, `i < e`. -/
theorem discExp_eq_term {c e : ℕ} {phi : List σ} (hphi : phi.length = e)
    (h : discExp Bs c e phi < e * c) :
    ∃ i < e, discExp Bs c e phi =
      e * Bs.vp (Bs.ops.nsmul (i + 1) ((phi ++ [Bs.ops.one]).getD (i + 1) Bs.ops.zero)) + i := by
  rcases discExpAux_eq Bs e Bs.ops.zero (phi ++ [Bs.ops.one]) 0 (e * c) with h' | ⟨k, hk, hk0, h'⟩
  · exact absurd h (by rw [discExp, h']; exact lt_irrefl _)
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    refine ⟨i, by simp [hphi] at hk; omega, ?_⟩
    rw [discExp, h']
    simp

/-! ### `agrees` -/

theorem agrees_of_forall (c e V : ℕ) (d : σ) : ∀ (i₀ : ℕ) (as bs : List σ),
    as.length = bs.length →
    (∀ k < as.length,
      Bs.eqMod (min c ((V - (i₀ + k) + (e - 1)) / e)) (as.getD k d) (bs.getD k d) = true) →
    agrees Bs c e V i₀ as bs = true
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | i₀, a :: as, b :: bs, hlen, h => by
    rw [agrees, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by simp), agrees_of_forall c e V d (i₀ + 1) as bs
      (by simpa using hlen) fun k hk => ?_⟩
    have := h (k + 1) (by simpa using hk)
    have hik : i₀ + (k + 1) = i₀ + 1 + k := by omega
    rw [hik] at this
    simpa using this

/-- What `agrees` compares. -/
theorem forall_of_agrees (c e V : ℕ) (d : σ) : ∀ (i₀ : ℕ) (as bs : List σ),
    agrees Bs c e V i₀ as bs = true →
    ∀ k < as.length,
      Bs.eqMod (min c ((V - (i₀ + k) + (e - 1)) / e)) (as.getD k d) (bs.getD k d) = true
  | _, [], _, _, k, hk => by simp at hk
  | _, _ :: _, [], h, _, _ => by simp [agrees] at h
  | i₀, a :: as, b :: bs, h, k, hk => by
    rw [agrees, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have := forall_of_agrees c e V d (i₀ + 1) as bs h.2 k (by simpa using hk)
      have hik : i₀ + 1 + k = i₀ + (k + 1) := by omega
      rw [hik] at this
      simpa using this

theorem length_eq_of_agrees (c e V : ℕ) : ∀ (i₀ : ℕ) (as bs : List σ),
    agrees Bs c e V i₀ as bs = true → as.length = bs.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp [agrees] at h
  | _, _ :: _, [], h => by simp [agrees] at h
  | i₀, a :: as, b :: bs, h => by
    rw [agrees, Bool.and_eq_true] at h
    simpa using length_eq_of_agrees c e V (i₀ + 1) as bs h.2

end Bounds

/-! ### `collect` -/

theorem collect_count {α : Type} {f : α → Option (List ℕ)} (j : ℕ) (bound : α → ℕ) :
    ∀ {l : List α} {L : List ℕ}, collect f l = some L →
      (∀ a ∈ l, ∀ r, f a = some r → bound a ≤ r.count j) → (l.map bound).sum ≤ L.count j
  | [], L, _, _ => by simp
  | a :: as, L, h, hb => by
    rw [collect] at h
    split at h
    · rename_i r rs hr hrs
      obtain rfl : r ++ rs = L := by simpa using h
      rw [List.map_cons, List.sum_cons, List.count_append]
      exact Nat.add_le_add (hb a List.mem_cons_self r hr)
        (collect_count j bound hrs fun x hx r hr => hb x (List.mem_cons_of_mem _ hx) r hr)
    · exact absurd h (by simp)

end Enumeration
