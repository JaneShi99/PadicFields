import Enumeration.Valuation

/-!
# The digit lemma, for rings

Let `A ⊆ B` be discrete valuation rings, `B` ramified of index `e` over `A`. Let `χ` be monic of
degree `e` over `A` and `π'` a uniformizer of `B` with `v(χ(π')) > e a + i`, where `i < e`. Let
`β ≡ π' + γ π' ^ (m + 1) mod π' ^ (m + 2)` be a root of a monic `ψ` of degree `e`, with `γ` in
`A` and `m ≥ 1`. Suppose that every Taylor term `(r, j)`, `1 ≤ j ≤ r`, of `χ` at `π'` has weight
`e v(C(r, j) χ_r) + (r - j) + (m + 1) j ≥ e a + i`. Then

`ψ_i ≡ χ_i - ∑ C(r, j) χ_r (-χ_0) ^ (a - v_rj) γ ^ j  (mod p ^ (a + 1))`,

the sum over the terms of weight exactly `e a + i` (`coeff_congr`; `coeff_congr_rows` has the sum
in the order in which the checker goes through the terms). This is what rule C of the traversal
uses (`Enumeration/RuleC.lean`): the digit number `a` of `ψ_i` is determined by `γ`.

The proof compares `χ(β)` in two ways modulo `π' ^ (e a + i + 1)`. By Taylor's formula at `π'`
it is the sum of the terms of weight `e a + i`, in which `π' ^ e` may be replaced by `-χ_0`
(`addVal_pow_add_coeff_zero`, `le_addVal_pow_sub`). As `ψ(β) = 0` it is `(χ - ψ)(β)`, whose
terms have pairwise distinct valuations modulo `e`, so only `(χ_i - ψ_i) β ^ i` counts
(`le_addVal_aeval_sub_term`).
-/

open IsDiscreteValuationRing Polynomial

namespace Enumeration

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] {e : ℕ}

/-- The change of `χ(β)` when `β` moves by `δ` with `v(δ) ≥ M`: every Taylor term of order
`j ≥ 1` has valuation `≥ e v(C(i,j) χ_i) + (i - j) + M j`. -/
theorem le_addVal_aeval_sub (hram : IsRamified A B e) {β β' : B} (hβ' : addVal B β' = 1)
    {M : ℕ} (hβ : (M : ℕ∞) ≤ addVal B (β - β')) (χ : A[X]) {N : ℕ∞}
    (h : ∀ i j : ℕ, 1 ≤ j → j ≤ i →
      N ≤ (e : ℕ∞) * addVal A ((i.choose j : A) * χ.coeff i) + ((i - j : ℕ) : ℕ∞) +
        ((M * j : ℕ) : ℕ∞)) :
    N ≤ addVal B (aeval β χ - aeval β' χ) := by
  have hβe : β = β' + (β - β') := by ring
  rw [hβe, aeval_add_eq_sum, Finset.sum_range_succ', hasseDeriv_zero, pow_zero, mul_one,
    LinearMap.id_apply, add_sub_cancel_right]
  refine (addVal B).map_le_sum fun j _ => ?_
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine (addVal B).map_le_sum fun k _ => ?_
  rw [addVal_mul, addVal_smul_pow hram hβ', addVal_pow, hasseDeriv_coeff]
  refine (h (k + (j + 1)) (j + 1) (Nat.le_add_left 1 j) (Nat.le_add_left _ k)).trans ?_
  rw [Nat.add_sub_cancel]
  gcongr
  calc ((M * (j + 1) : ℕ) : ℕ∞) = ((j + 1 : ℕ) : ℕ∞) * (M : ℕ∞) := by push_cast; ring
    _ ≤ (j + 1) • addVal B (β - β') := by rw [nsmul_eq_mul]; push_cast; gcongr

/-- A node polynomial is Eisenstein at its uniformizer: if `χ` is monic of degree `e` and
`v(χ(π')) > e`, then `v(π' ^ e + χ_0) > e`. -/
theorem addVal_pow_add_coeff_zero (hram : IsRamified A B e) (he : e ≠ 0) {π' : B}
    (hπ : addVal B π' = 1) {χ : A[X]} (hχ : χ.Monic) (hχd : χ.natDegree = e)
    (hroot : ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (aeval π' χ)) :
    ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (π' ^ e + algebraMap A B (χ.coeff 0)) := by
  have hsplit : aeval π' χ = π' ^ e + ∑ r ∈ Finset.range e, χ.coeff r • π' ^ r := by
    rw [aeval_eq_sum_range, hχd, Finset.sum_range_succ, ← hχd, hχ.coeff_natDegree, one_smul,
      add_comm, hχd]
  -- the lower part has valuation exactly `e`
  have hpe : addVal B (π' ^ e) = e := by rw [addVal_pow, hπ, nsmul_eq_mul, mul_one]
  set L := ∑ r ∈ Finset.range e, χ.coeff r • π' ^ r with hL
  have hLv : addVal B L = e := by
    have hL' : L = aeval π' χ - π' ^ e := by rw [hsplit]; ring
    rw [hL', sub_eq_add_neg, (addVal B).map_add_eq_of_lt_right, (addVal B).map_neg, hpe]
    rw [(addVal B).map_neg, hpe]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self e) hroot
  -- so every middle coefficient is divisible by the uniformizer of `A`
  have hdeg : (χ - X ^ e).natDegree < e := by
    by_cases h0 : χ - X ^ e = 0
    · rw [h0, natDegree_zero]; exact Nat.pos_of_ne_zero he
    · rw [natDegree_lt_iff_degree_lt h0]
      have hd : χ.degree = e := by rw [degree_eq_natDegree hχ.ne_zero, hχd]
      have := degree_sub_lt_left (p := χ) (q := X ^ e) (by rw [hd, degree_X_pow]) hχ.ne_zero
        (by rw [hχ.leadingCoeff, leadingCoeff_X_pow])
      rwa [hd] at this
  have hval : (e : ℕ∞) ≤ addVal B (aeval π' (χ - X ^ e)) := by
    rw [map_sub, aeval_X_pow, sub_eq_add_neg, (addVal B).map_add_eq_of_lt_right,
      (addVal B).map_neg, hpe]
    rw [(addVal B).map_neg, hpe]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self e) hroot
  have hcoef : ∀ r, 0 < r → r < e → ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (χ.coeff r • π' ^ r) := by
    intro r hr0 hre
    have key := le_coeff_of_le_addVal_aeval hram he hπ hdeg hval hre
    rw [coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hre), sub_zero] at key
    rw [addVal_smul_pow hram hπ]
    have hv : addVal A (χ.coeff r) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add] at key
      exact absurd (Nat.cast_le.1 key) (by omega)
    have h1 : (1 : ℕ∞) ≤ addVal A (χ.coeff r) := Order.one_le_iff_ne_zero.2 hv
    have hr1 : (1 : ℕ∞) ≤ r := by exact_mod_cast hr0
    calc ((e + 1 : ℕ) : ℕ∞) = (e : ℕ∞) * 1 + 1 := by push_cast; ring
      _ ≤ _ := by gcongr
  -- `π' ^ e + χ_0 = χ(π') - ∑_{0 < r < e} χ_r π' ^ r`
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := Nat.exists_eq_succ_of_ne_zero he
  have hid : π' ^ (n + 1) + algebraMap A B (χ.coeff 0) =
      aeval π' χ - ∑ r ∈ Finset.range n, χ.coeff (r + 1) • π' ^ (r + 1) := by
    rw [hsplit, hL, Finset.sum_range_succ', pow_zero, Algebra.smul_def, mul_one]; ring
  rw [hid]
  refine le_trans (le_min hroot ((addVal B).map_le_sum fun r hr => ?_)) ((addVal B).map_sub _ _)
  exact hcoef (r + 1) (Nat.succ_pos r) (Nat.succ_lt_succ (Finset.mem_range.1 hr))

/-- Replacing `π' ^ (e k)` by `(-χ_0) ^ k` in a term `d π' ^ (e k + i)` costs one valuation:
`v(d (π' ^ (e k) - (-χ_0) ^ k) π' ^ i) ≥ e v(d) + e k + i + 1`. -/
theorem le_addVal_pow_sub (hram : IsRamified A B e) {π' : B} (hπ : addVal B π' = 1) {c0 : A}
    (hc0 : ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (π' ^ e + algebraMap A B c0)) (d : A) (k i : ℕ) :
    (e : ℕ∞) * addVal A d + ((e * k + i + 1 : ℕ) : ℕ∞) ≤
      addVal B (algebraMap A B d * (π' ^ (e * k) - algebraMap A B ((-c0) ^ k)) * π' ^ i) := by
  -- `x ^ k - y ^ k = (∑ x ^ l y ^ (k - 1 - l)) (x - y)`, `v(x - y) ≥ e + 1`, `v(x), v(y) ≥ e`
  set x := π' ^ e with hx
  set y := -algebraMap A B c0 with hy
  have hxv : (e : ℕ∞) ≤ addVal B x := by rw [hx, addVal_pow, hπ, nsmul_eq_mul, mul_one]
  have hxy : ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (x - y) := by rwa [hy, sub_neg_eq_add]
  have hyv : (e : ℕ∞) ≤ addVal B y := by
    have : y = x - (x - y) := by ring
    rw [this]
    refine le_trans (le_min hxv (le_trans ?_ hxy)) ((addVal B).map_sub _ _)
    exact_mod_cast Nat.le_succ e
  have hpow : π' ^ (e * k) - algebraMap A B ((-c0) ^ k) = x ^ k - y ^ k := by
    rw [hx, hy, ← pow_mul, map_pow, map_neg]
  rw [hpow]
  clear_value x y
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rw [← geom_sum₂_mul, addVal_mul, addVal_mul, addVal_mul, addVal_pow, hπ, nsmul_eq_mul,
    mul_one, hram d]
  have hsum : ((e * (k - 1) : ℕ) : ℕ∞) ≤
      addVal B (∑ l ∈ Finset.range k, x ^ l * y ^ (k - 1 - l)) := by
    refine (addVal B).map_le_sum fun l hl => ?_
    rw [addVal_mul, addVal_pow, addVal_pow, nsmul_eq_mul, nsmul_eq_mul]
    have hl' := Finset.mem_range.1 hl
    calc ((e * (k - 1) : ℕ) : ℕ∞) = (l : ℕ∞) * e + ((k - 1 - l : ℕ) : ℕ∞) * e := by
          rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]; push_cast; ring
      _ ≤ _ := by gcongr
  calc (e : ℕ∞) * addVal A d + ((e * k + i + 1 : ℕ) : ℕ∞)
      = (e : ℕ∞) * addVal A d + (((e * (k - 1) : ℕ) : ℕ∞) + ((e + 1 : ℕ) : ℕ∞)) + (i : ℕ∞) := by
        have : e * k = e * (k - 1) + e := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
        rw [this]; push_cast; ring
    _ ≤ _ := by gcongr

/-- Reading off a coefficient: `v_B(a π' ^ i) ≥ e k + i + 1` gives `v_A(a) ≥ k + 1`. -/
theorem le_addVal_of_le_addVal_mul_pow (hram : IsRamified A B e) (he : 0 < e) {π' : B}
    (hπ : addVal B π' = 1) {a : A} {k i : ℕ}
    (h : ((e * k + i + 1 : ℕ) : ℕ∞) ≤ addVal B (algebraMap A B a * π' ^ i)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ addVal A a := by
  rw [← Algebra.smul_def, addVal_smul_pow hram hπ] at h
  rcases eq_or_ne (addVal A a) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  lift addVal A a to ℕ using hfin with v
  have h' : e * k + i + 1 ≤ e * v + i := by exact_mod_cast h
  exact_mod_cast (Nat.mul_lt_mul_left he).1 (by omega : e * k < e * v)

/-- A root `β` of `ψ` near `χ`: if `v(χ(β)) ≥ e a + i` then
`v(χ(β) - (χ_i - ψ_i) β ^ i) ≥ e a + i + 1` (the other terms have other valuations mod `e`). -/
theorem le_addVal_aeval_sub_term (hram : IsRamified A B e) (he : e ≠ 0) {β : B}
    (hβ : addVal B β = 1) {χ ψ : A[X]} (hχ : χ.Monic) (hψ : ψ.Monic) (hχd : χ.natDegree = e)
    (hψd : ψ.natDegree = e) (hroot : aeval β ψ = 0) {a i : ℕ} (hi : i < e)
    (hN : ((e * a + i : ℕ) : ℕ∞) ≤ addVal B (aeval β χ)) :
    ((e * a + i + 1 : ℕ) : ℕ∞) ≤
      addVal B (aeval β χ - algebraMap A B (χ.coeff i - ψ.coeff i) * β ^ i) := by
  classical
  have hdeg : (χ - ψ).natDegree < e := by
    by_cases h0 : χ - ψ = 0
    · rw [h0, natDegree_zero]; exact Nat.pos_of_ne_zero he
    · rw [natDegree_lt_iff_degree_lt h0]
      have hd : χ.degree = e := by rw [degree_eq_natDegree hχ.ne_zero, hχd]
      have := degree_sub_lt_left (p := χ) (q := ψ) (by rw [hd, degree_eq_natDegree hψ.ne_zero, hψd])
        hχ.ne_zero (by rw [hχ.leadingCoeff, hψ.leadingCoeff])
      rwa [hd] at this
  have hP : aeval β χ = aeval β (χ - ψ) := by rw [map_sub, hroot, sub_zero]
  rw [hP] at hN ⊢
  rw [aeval_eq_sum_range' hdeg, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi),
    coeff_sub, Algebra.smul_def, add_sub_cancel_left]
  refine (addVal B).map_le_sum fun r hr => ?_
  obtain ⟨hri, hr⟩ := Finset.mem_erase.1 hr
  have hre := Finset.mem_range.1 hr
  have key := le_coeff_of_le_addVal_aeval hram he hβ hdeg hN hre
  rw [addVal_smul_pow hram hβ]
  rcases eq_or_ne (addVal A ((χ - ψ).coeff r)) ⊤ with htop | hfin
  · rw [htop, ENat.mul_top (by exact_mod_cast he), top_add]; exact le_top
  lift addVal A ((χ - ψ).coeff r) to ℕ using hfin with v
  have key' : e * a + i ≤ e * v + r := by exact_mod_cast key
  have hne : e * v + r ≠ e * a + i := by
    intro h
    have := congrArg (· % e) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hre, Nat.mod_eq_of_lt hi] at this
    exact hri this
  exact_mod_cast (show e * a + i + 1 ≤ e * v + r by omega)

/-- Congruence modulo `π' ^ N`, as a valuation inequality. -/
private def Cong (N : ℕ) (x y : B) : Prop := (N : ℕ∞) ≤ addVal B (x - y)

/-- `Cong N` is transitive. -/
private theorem Cong.trans {N : ℕ} {x y z : B} (h1 : Cong N x y) (h2 : Cong N y z) :
    Cong N x z := by
  unfold Cong at *
  rw [show x - z = (x - y) + (y - z) by ring]
  exact le_trans (le_min h1 h2) ((addVal B).map_add _ _)

/-- `Cong N` is symmetric. -/
private theorem Cong.symm {N : ℕ} {x y : B} (h : Cong N x y) : Cong N y x := by
  unfold Cong at *
  rwa [← neg_sub, (addVal B).map_neg]

/-- Termwise congruences add up. -/
private theorem Cong.sum {ι : Type*} (s : Finset ι) {N : ℕ} (f g : ι → B)
    (h : ∀ x ∈ s, Cong N (f x) (g x)) : Cong N (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  unfold Cong at *
  rw [← Finset.sum_sub_distrib]
  exact (addVal B).map_le_sum h

/-- An element of valuation `≥ N` is `≡ 0` modulo `π' ^ N`. -/
private theorem Cong.zero_of_le {N : ℕ} {x : B} (h : (N : ℕ∞) ≤ addVal B x) : Cong N x 0 := by
  unfold Cong; rwa [sub_zero]

/-- **The digit lemma, ring form.** `β` is in the region of the child `γ` of the node
`(π', χ, m)`, and a root of `ψ`; `H = e a + i` is a level bound with every Taylor term of weight
`≥ H` (`hw`), the terms of weight exactly `H` being the selected ones (`hsel`, `hnsel`). Then
`ψ_i ≡ χ_i - ∑_{sel} C(r, j) χ_r (-χ_0) ^ (a - v_{rj}) γ ^ j  (mod p ^ (a + 1))`. -/
theorem coeff_congr (hram : IsRamified A B e) (he : e ≠ 0) {π' β : B} (hπ : addVal B π' = 1)
    {m : ℕ} (hm : 1 ≤ m) (γ : A)
    (hβ : ((m + 2 : ℕ) : ℕ∞) ≤ addVal B (β - (π' + algebraMap A B γ * π' ^ (m + 1))))
    {χ ψ : A[X]} (hχ : χ.Monic) (hψ : ψ.Monic) (hχd : χ.natDegree = e) (hψd : ψ.natDegree = e)
    (hroot : aeval β ψ = 0) {a i : ℕ} (hi : i < e)
    (h0 : ((e * a + i + 1 : ℕ) : ℕ∞) ≤ addVal B (aeval π' χ))
    (hχ0 : ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (π' ^ e + algebraMap A B (χ.coeff 0)))
    (sel : ℕ → ℕ → Prop) [DecidableRel sel] (vv : ℕ → ℕ → ℕ)
    (hw : ∀ r j : ℕ, 1 ≤ j → j ≤ r → ((e * a + i : ℕ) : ℕ∞) ≤
      (e : ℕ∞) * addVal A ((r.choose j : A) * χ.coeff r) + ((r - j : ℕ) : ℕ∞) +
        (((m + 1) * j : ℕ) : ℕ∞))
    (hsel : ∀ r j : ℕ, 1 ≤ j → j ≤ r → sel r j →
      e * vv r j + r + m * j = e * a + i ∧
        (vv r j : ℕ∞) ≤ addVal A ((r.choose j : A) * χ.coeff r))
    (hnsel : ∀ r j : ℕ, 1 ≤ j → j ≤ r → ¬ sel r j → ((e * a + i + 1 : ℕ) : ℕ∞) ≤
      (e : ℕ∞) * addVal A ((r.choose j : A) * χ.coeff r) + ((r - j : ℕ) : ℕ∞) +
        (((m + 1) * j : ℕ) : ℕ∞)) :
    ((a + 1 : ℕ) : ℕ∞) ≤ addVal A (χ.coeff i - ψ.coeff i -
      ∑ j ∈ Finset.range (e + 1), ∑ k ∈ Finset.range (e + 1),
        if 1 ≤ j ∧ sel (k + j) j then
          ((k + j).choose j : A) * χ.coeff (k + j) * (-χ.coeff 0) ^ (a - vv (k + j) j) * γ ^ j
        else 0) := by
  set H := e * a + i with hH
  set πγ := π' + algebraMap A B γ * π' ^ (m + 1) with hπγ
  have hπγ1 : addVal B πγ = 1 := by
    rw [hπγ, (addVal B).map_add_eq_of_lt_left, hπ]
    rw [hπ, addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
    refine lt_of_lt_of_le ?_ le_add_self
    exact_mod_cast Nat.lt_succ_of_le hm
  -- (1) `χ(β) ≡ χ(πγ)`: lemma (A) with `M = m + 2`
  have s1 : Cong (H + 1) (aeval β χ) (aeval πγ χ) := by
    refine le_addVal_aeval_sub hram hπγ1 hβ χ fun r j hj hjr => ?_
    have h2 : (((m + 2) * j : ℕ) : ℕ∞) = (((m + 1) * j : ℕ) : ℕ∞) + (j : ℕ∞) := by
      push_cast; ring
    calc ((H + 1 : ℕ) : ℕ∞) = (H : ℕ∞) + 1 := by push_cast; ring
      _ ≤ ((e : ℕ∞) * addVal A ((r.choose j : A) * χ.coeff r) + ((r - j : ℕ) : ℕ∞) +
            (((m + 1) * j : ℕ) : ℕ∞)) + (j : ℕ∞) :=
          add_le_add (hw r j hj hjr) (by exact_mod_cast hj)
      _ = _ := by rw [h2]; ring
  -- (2) Taylor at `π'`, exactly, and the unselected terms vanish modulo `π' ^ (H + 1)`;
  -- (3) lemma (P) on each selected term
  have s23 : Cong (H + 1) (aeval πγ χ)
      (algebraMap A B (∑ j ∈ Finset.range (e + 1), ∑ k ∈ Finset.range (e + 1),
        if 1 ≤ j ∧ sel (k + j) j then
          ((k + j).choose j : A) * χ.coeff (k + j) * (-χ.coeff 0) ^ (a - vv (k + j) j) * γ ^ j
        else 0) * π' ^ i) := by
    rw [map_sum, Finset.sum_mul, hπγ, aeval_add_eq_sum, hχd, Finset.sum_range_succ',
      Finset.sum_range_succ' (fun j => algebraMap A B (∑ k ∈ Finset.range (e + 1), _) * π' ^ i)]
    have hz : algebraMap A B (∑ k ∈ Finset.range (e + 1),
        if 1 ≤ 0 ∧ sel (k + 0) 0 then
          ((k + 0).choose 0 : A) * χ.coeff (k + 0) * (-χ.coeff 0) ^ (a - vv (k + 0) 0) * γ ^ 0
        else 0) * π' ^ i = 0 := by simp
    rw [hz, add_zero]
    refine Cong.trans (y := (∑ j ∈ Finset.range e,
        aeval π' (hasseDeriv (j + 1) χ) * (algebraMap A B γ * π' ^ (m + 1)) ^ (j + 1)) + 0) ?_ ?_
    · unfold Cong
      rw [add_zero, add_sub_cancel_left, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one]
      exact h0
    rw [add_zero]
    refine Cong.sum _ _ _ fun j _ => ?_
    have hdeg : (hasseDeriv (j + 1) χ).natDegree < e + 1 :=
      lt_of_le_of_lt (natDegree_hasseDeriv_le _ _) (by omega)
    rw [aeval_eq_sum_range' hdeg, Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Cong.sum _ _ _ fun k _ => ?_
    rw [hasseDeriv_coeff]
    set r := k + (j + 1) with hr
    have hj1 : 1 ≤ j + 1 := Nat.le_add_left 1 j
    have hjr : j + 1 ≤ r := Nat.le_add_left _ k
    by_cases hs : sel r (j + 1)
    · rw [ite_eq_left ⟨hj1, hs⟩]
      obtain ⟨hvv, hvle⟩ := hsel r (j + 1) hj1 hjr hs
      have hvva : vv r (j + 1) ≤ a := by
        by_contra hlt
        have h1 : e * (a + 1) ≤ e * vv r (j + 1) := Nat.mul_le_mul_left e (not_le.1 hlt)
        rw [Nat.mul_succ] at h1
        omega
      have hmul : e * vv r (j + 1) ≤ e * a := Nat.mul_le_mul_left e hvva
      have hsub : e * (a - vv r (j + 1)) = e * a - e * vv r (j + 1) := Nat.mul_sub _ _ _
      have hka : k + (m + 1) * (j + 1) = e * (a - vv r (j + 1)) + i := by
        have h1 : (m + 1) * (j + 1) = m * (j + 1) + (j + 1) := by ring
        have hrk : r = k + (j + 1) := hr
        omega
      have hP := le_addVal_pow_sub hram hπ hχ0
        ((r.choose (j + 1) : A) * χ.coeff r * γ ^ (j + 1)) (a - vv r (j + 1)) i
      unfold Cong
      have heq : ((r.choose (j + 1) : A) * χ.coeff r) • π' ^ k *
            (algebraMap A B γ * π' ^ (m + 1)) ^ (j + 1) -
          algebraMap A B ((r.choose (j + 1) : A) * χ.coeff r * (-χ.coeff 0) ^ (a - vv r (j + 1)) *
            γ ^ (j + 1)) * π' ^ i =
          algebraMap A B ((r.choose (j + 1) : A) * χ.coeff r * γ ^ (j + 1)) *
            (π' ^ (e * (a - vv r (j + 1))) - algebraMap A B ((-χ.coeff 0) ^ (a - vv r (j + 1)))) *
            π' ^ i := by
        rw [Algebra.smul_def, mul_pow, ← pow_mul]
        have : π' ^ k * π' ^ ((m + 1) * (j + 1)) = π' ^ (e * (a - vv r (j + 1))) * π' ^ i := by
          rw [← pow_add, ← pow_add, ← hka, mul_comm (m + 1)]
        simp only [map_mul, map_pow, map_natCast]
        linear_combination ((r.choose (j + 1) : B) * algebraMap A B (χ.coeff r) *
          algebraMap A B γ ^ (j + 1)) * this
      rw [heq]
      refine le_trans ?_ hP
      have hd : (vv r (j + 1) : ℕ∞) ≤ addVal A ((r.choose (j + 1) : A) * χ.coeff r * γ ^ (j + 1)) :=
        hvle.trans (by rw [addVal_mul (a := _ * _)]; exact le_self_add)
      calc ((H + 1 : ℕ) : ℕ∞) = (e : ℕ∞) * (vv r (j + 1) : ℕ∞) +
            ((e * (a - vv r (j + 1)) + i + 1 : ℕ) : ℕ∞) := by
            rw [hH, ← Nat.cast_mul, ← Nat.cast_add]
            congr 1
            omega
        _ ≤ _ := by gcongr
    · rw [ite_eq_right (fun h => hs h.2), map_zero, zero_mul]
      refine Cong.zero_of_le ?_
      rw [Algebra.smul_def]
      simp only [addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
      refine le_trans (hnsel r (j + 1) hj1 hjr hs) ?_
      rw [show r - (j + 1) = k by omega, addVal_mul, hram, addVal_mul]
      have : (((m + 1) * (j + 1) : ℕ) : ℕ∞) ≤
          ((j + 1 : ℕ) : ℕ∞) * (addVal B (algebraMap A B γ) + ((m + 1 : ℕ) : ℕ∞)) := by
        calc (((m + 1) * (j + 1) : ℕ) : ℕ∞) = ((j + 1 : ℕ) : ℕ∞) * ((m + 1 : ℕ) : ℕ∞) := by
              push_cast; ring
          _ ≤ _ := by gcongr; exact le_add_self
      gcongr
  -- (4) lemma (D), then `β ^ i ≡ π' ^ i`
  have hdiff : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π') := by
    rw [show β - π' = (β - πγ) + algebraMap A B γ * π' ^ (m + 1) by rw [hπγ]; ring]
    refine le_trans (le_min (le_trans (by exact_mod_cast Nat.le_succ (m + 1)) hβ) ?_)
      ((addVal B).map_add _ _)
    rw [addVal_mul, addVal_pow, hπ, nsmul_eq_mul, mul_one]
    exact le_add_self
  have hβ1 : addVal B β = 1 := by
    rw [show β = π' + (β - π') by ring, (addVal B).map_add_eq_of_lt_left, hπ]
    rw [hπ]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.succ_lt_succ (Nat.pos_of_ne_zero
      (by omega : m ≠ 0))) hdiff
  have hN : ((e * a + i : ℕ) : ℕ∞) ≤ addVal B (aeval β χ) :=
    le_addVal_aeval_of_close hram hπ hdiff χ
      (le_trans (by exact_mod_cast Nat.le_succ _) h0) hw
  have s4 : Cong (H + 1) (aeval β χ) (algebraMap A B (χ.coeff i - ψ.coeff i) * π' ^ i) := by
    refine Cong.trans (le_addVal_aeval_sub_term hram he hβ1 hχ hψ hχd hψd hroot hi hN) ?_
    have hD := le_coeff_sub_of_root hram he hβ1 hχ hψ hχd hψd hroot hN hi
    unfold Cong
    rw [← mul_sub, addVal_mul, hram]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    have hpow : ((i + 1 : ℕ) : ℕ∞) ≤ addVal B (β ^ i - π' ^ i) := by
      rw [← geom_sum₂_mul, addVal_mul]
      have hs : ((i - 1 : ℕ) : ℕ∞) ≤ addVal B (∑ l ∈ Finset.range i, β ^ l * π' ^ (i - 1 - l)) := by
        refine (addVal B).map_le_sum fun l hl => ?_
        rw [addVal_mul, addVal_pow, addVal_pow, hβ1, hπ, nsmul_eq_mul, nsmul_eq_mul, mul_one,
          mul_one, ← Nat.cast_add]
        exact_mod_cast (show i - 1 ≤ l + (i - 1 - l) by omega)
      calc ((i + 1 : ℕ) : ℕ∞) ≤ ((i - 1 : ℕ) : ℕ∞) + ((m + 1 : ℕ) : ℕ∞) := by
            rw [← Nat.cast_add]; exact_mod_cast (show i + 1 ≤ i - 1 + (m + 1) by omega)
        _ ≤ _ := add_le_add hs hdiff
    rcases eq_or_ne (addVal A (χ.coeff i - ψ.coeff i)) ⊤ with htop | hfin
    · rw [htop, ENat.mul_top (by exact_mod_cast he), top_add]; exact le_top
    lift addVal A (χ.coeff i - ψ.coeff i) to ℕ using hfin with v
    have hv : e * a + i ≤ e * v + i := by exact_mod_cast hD
    calc ((H + 1 : ℕ) : ℕ∞) ≤ ((e * v : ℕ) : ℕ∞) + ((i + 1 : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add]; exact_mod_cast (show e * a + i + 1 ≤ e * v + (i + 1) by omega)
      _ ≤ _ := by push_cast at hpow ⊢; gcongr
  -- (5) read off with lemma (R)
  have s5 : Cong (H + 1) (algebraMap A B (χ.coeff i - ψ.coeff i) * π' ^ i)
      (algebraMap A B (∑ j ∈ Finset.range (e + 1), ∑ k ∈ Finset.range (e + 1),
        if 1 ≤ j ∧ sel (k + j) j then
          ((k + j).choose j : A) * χ.coeff (k + j) * (-χ.coeff 0) ^ (a - vv (k + j) j) * γ ^ j
        else 0) * π' ^ i) :=
    (s4.symm.trans s1).trans s23
  refine le_addVal_of_le_addVal_mul_pow (i := i) hram (Nat.pos_of_ne_zero he) hπ ?_
  unfold Cong at s5
  rwa [← sub_mul, ← map_sub] at s5

/-- Summing over the pairs `1 ≤ j ≤ r ≤ e` by columns `j` (with `r = k + j`) or by rows `r`
(with `j = l + 1`) gives the same result. -/
private theorem sum_cols_eq_sum_rows {M : Type*} [AddCommMonoid M] (e : ℕ) (F : ℕ → ℕ → M) :
    ∑ j ∈ Finset.range (e + 1), ∑ k ∈ Finset.range (e + 1),
      (if 1 ≤ j ∧ k + j ≤ e then F (k + j) j else 0) =
    ∑ r ∈ Finset.range (e + 1), ∑ l ∈ Finset.range r, F r (l + 1) := by
  have hR : ∀ r ∈ Finset.range (e + 1), ∑ l ∈ Finset.range r, F r (l + 1) =
      ∑ l ∈ Finset.range (e + 1), if l < r then F r (l + 1) else 0 := by
    intro r hr
    rw [← Finset.sum_filter]
    congr 1
    ext l; simp only [Finset.mem_range, Finset.mem_filter] at hr ⊢; omega
  rw [Finset.sum_congr rfl hR, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter,
    ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => (x.2 + x.1, x.1 - 1)) (fun y => (y.2 + 1, y.1 - (y.2 + 1)))
    ?_ ?_ ?_ ?_ ?_ <;>
  intro x hx <;> simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · dsimp only; congr 1; omega

/-- **The digit lemma, in the order of the checker.** `coeff_congr` with the sum over the rows
`r ≤ e` and, in each row, over `j = l + 1 ≤ r`; the hypotheses are asked for `r ≤ e` only. -/
theorem coeff_congr_rows (hram : IsRamified A B e) (he : e ≠ 0) {π' β : B} (hπ : addVal B π' = 1)
    {m : ℕ} (hm : 1 ≤ m) (γ : A)
    (hβ : ((m + 2 : ℕ) : ℕ∞) ≤ addVal B (β - (π' + algebraMap A B γ * π' ^ (m + 1))))
    {χ ψ : A[X]} (hχ : χ.Monic) (hψ : ψ.Monic) (hχd : χ.natDegree = e) (hψd : ψ.natDegree = e)
    (hroot : aeval β ψ = 0) {a i : ℕ} (hi : i < e)
    (h0 : ((e * a + i + 1 : ℕ) : ℕ∞) ≤ addVal B (aeval π' χ))
    (hχ0 : ((e + 1 : ℕ) : ℕ∞) ≤ addVal B (π' ^ e + algebraMap A B (χ.coeff 0)))
    (sel : ℕ → ℕ → Prop) [DecidableRel sel] (vv : ℕ → ℕ → ℕ)
    (hw : ∀ r j : ℕ, 1 ≤ j → j ≤ r → r ≤ e → ((e * a + i : ℕ) : ℕ∞) ≤
      (e : ℕ∞) * addVal A ((r.choose j : A) * χ.coeff r) + ((r - j : ℕ) : ℕ∞) +
        (((m + 1) * j : ℕ) : ℕ∞))
    (hsel : ∀ r j : ℕ, 1 ≤ j → j ≤ r → r ≤ e → sel r j →
      e * vv r j + r + m * j = e * a + i ∧
        (vv r j : ℕ∞) ≤ addVal A ((r.choose j : A) * χ.coeff r))
    (hnsel : ∀ r j : ℕ, 1 ≤ j → j ≤ r → r ≤ e → ¬ sel r j → ((e * a + i + 1 : ℕ) : ℕ∞) ≤
      (e : ℕ∞) * addVal A ((r.choose j : A) * χ.coeff r) + ((r - j : ℕ) : ℕ∞) +
        (((m + 1) * j : ℕ) : ℕ∞)) :
    ((a + 1 : ℕ) : ℕ∞) ≤ addVal A (χ.coeff i - ψ.coeff i -
      ∑ r ∈ Finset.range (e + 1), ∑ l ∈ Finset.range r,
        if sel r (l + 1) then
          (r.choose (l + 1) : A) * χ.coeff r * (-χ.coeff 0) ^ (a - vv r (l + 1)) * γ ^ (l + 1)
        else 0) := by
  -- the terms with `r > e` vanish, as `χ_r = 0`
  have htop : ∀ r j : ℕ, e < r → (e : ℕ∞) * addVal A ((r.choose j : A) * χ.coeff r) = ⊤ := by
    intro r j hr
    rw [coeff_eq_zero_of_natDegree_lt (hχd ▸ hr), mul_zero, addVal_zero,
      ENat.mul_top (by exact_mod_cast he)]
  have key := coeff_congr hram he hπ hm γ hβ hχ hψ hχd hψd hroot hi h0 hχ0
    (fun r j => r ≤ e ∧ sel r j) vv
    (fun r j hj hjr => by
      rcases le_or_gt r e with hre | hre
      · exact hw r j hj hjr hre
      · rw [htop r j hre, top_add, top_add]; exact le_top)
    (fun r j hj hjr hs => hsel r j hj hjr hs.1 hs.2)
    (fun r j hj hjr hs => by
      rcases le_or_gt r e with hre | hre
      · exact hnsel r j hj hjr hre fun h => hs ⟨hre, h⟩
      · rw [htop r j hre, top_add, top_add]; exact le_top)
  refine le_of_le_of_eq key ?_
  congr 2
  rw [← sum_cols_eq_sum_rows e fun r j => if sel r j then
    (r.choose j : A) * χ.coeff r * (-χ.coeff 0) ^ (a - vv r j) * γ ^ j else 0]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [ite_and]

end Enumeration
