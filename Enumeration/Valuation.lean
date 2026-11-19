import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Valuations of power-basis expansions in a totally ramified extension of valuation rings

Let `A ⊆ B` be discrete valuation rings with `v_B = e · v_A` on `A` (`IsRamified A B e`), and let
`β` be a uniformizer of `B`. The terms of `∑_{i < e} a_i β ^ i` (`a_i ∈ A`) have the valuations
`e · v_A(a_i) + i`, which are pairwise distinct, so

* `addVal_aeval_eq`: `v_B(P(β)) = min_{i < e} (e · v_A(P_i) + i)` for `P ∈ A[X]` of degree `< e`.

Three consequences carry the root-counting argument of this library (the Krasner–Monge lemma of
Guàrdia–Jones–Keating–Pauli–Roberts–Roe, *Distinguished defining polynomials for extensions of
p-adic fields*, Proposition 6.6 (1), in the form that needs no minimal polynomials):

* `le_addVal_aeval_of_close`: a lower bound for `v_B(χ(β))` when `β ≡ π' mod π' ^ (m + 1)`, from
  the Taylor expansion `χ(π' + δ) = ∑_j χ^{[j]}(π') δ ^ j` and the coefficients of the Hasse
  derivatives `χ^{[j]}`.
* `le_coeff_sub_of_root`: if `ψ` is monic of degree `e` with `ψ(β) = 0` and `χ` is monic of
  degree `e`, then `e · v_A(χ_i - ψ_i) + i ≥ v_B(χ(β))` for all `i < e`: a polynomial with a root
  near a root of `χ` has coefficients near those of `χ`.
* `addVal_eq_one_of_eisenstein`: a root in `B` of an Eisenstein polynomial of degree `e` is a
  uniformizer.
-/

open IsDiscreteValuationRing Polynomial

namespace Enumeration

section Sum

variable {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

/-- The valuation of a finite sum whose nonzero terms have pairwise distinct valuations is the
least of the valuations of the terms. -/
theorem addVal_sum_eq_inf {ι : Type*} (s : Finset ι) (t : ι → B)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → addVal B (t i) = addVal B (t j) → addVal B (t i) = ⊤) :
    addVal B (∑ i ∈ s, t i) = s.inf fun i => addVal B (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun i hi j hj =>
      h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.inf_insert]
    by_cases hne : addVal B (t a) = addVal B (∑ i ∈ s, t i)
    · have htop : addVal B (t a) = ⊤ := by
        by_contra hfin
        rcases s.eq_empty_or_nonempty with rfl | hs
        · rw [Finset.sum_empty, addVal_zero] at hne
          exact hfin hne
        · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf s hs fun i => addVal B (t i)
          rw [ih', hjeq] at hne
          exact hfin (h a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
            (fun haj => ha (haj ▸ hj)) hne)
      rw [addVal_eq_top_iff.1 htop, zero_add, addVal_zero, top_inf_eq, ih']
    · rw [(addVal B).map_add_of_distinct_val hne, ih']

end Sum

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] {e : ℕ}

/-- `B` is ramified of index `e` over `A`: the valuation of `B` restricts to `e` times the
valuation of `A`. -/
def IsRamified (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B] (e : ℕ) : Prop :=
  ∀ a : A, addVal B (algebraMap A B a) = e * addVal A a

/-- The valuation of a term `a β ^ i` for a uniformizer `β`. -/
theorem addVal_smul_pow (hram : IsRamified A B e) {β : B} (hβ : addVal B β = 1) (a : A) (i : ℕ) :
    addVal B (a • β ^ i) = e * addVal A a + i := by
  rw [Algebra.smul_def, addVal_mul, hram, addVal_pow, hβ, nsmul_eq_mul, mul_one]

/-- **The valuation of a power-basis expansion.** For a uniformizer `β` of `B` and `P ∈ A[X]` of
degree `< e`, `v_B(P(β)) = min_{i < e} (e · v_A(P_i) + i)`. -/
theorem addVal_aeval_eq (hram : IsRamified A B e) (he : e ≠ 0) {β : B} (hβ : addVal B β = 1)
    {P : A[X]} (hP : P.natDegree < e) :
    addVal B (aeval β P) =
      (Finset.range e).inf fun i => (e : ℕ∞) * addVal A (P.coeff i) + i := by
  rw [aeval_eq_sum_range' hP, addVal_sum_eq_inf]
  · exact Finset.inf_congr rfl fun i _ => addVal_smul_pow hram hβ _ _
  · intro i hi j hj hij h
    rw [addVal_smul_pow hram hβ, addVal_smul_pow hram hβ] at h
    rw [addVal_smul_pow hram hβ]
    by_contra hne
    have he' : (e : ℕ∞) ≠ 0 := by exact_mod_cast he
    have hx : addVal A (P.coeff i) ≠ ⊤ := fun hx => hne (by rw [hx, ENat.mul_top he', top_add])
    have hy : addVal A (P.coeff j) ≠ ⊤ := fun hy => by
      rw [hy, ENat.mul_top he', top_add] at h
      exact hne h
    lift addVal A (P.coeff i) to ℕ using hx with x
    lift addVal A (P.coeff j) to ℕ using hy with y
    have h' : e * x + i = e * y + j := by exact_mod_cast h
    have h'' := congrArg (· % e) h'
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.1 hi),
      Nat.mod_eq_of_lt (Finset.mem_range.1 hj)] at h''
    exact hij h''

/-- Reading off the coefficients: if `v_B(P(β)) ≥ N` then `e · v_A(P_i) + i ≥ N` for `i < e`. -/
theorem le_coeff_of_le_addVal_aeval (hram : IsRamified A B e) (he : e ≠ 0) {β : B}
    (hβ : addVal B β = 1) {P : A[X]} (hP : P.natDegree < e) {N : ℕ∞}
    (h : N ≤ addVal B (aeval β P)) {i : ℕ} (hi : i < e) :
    N ≤ e * addVal A (P.coeff i) + i := by
  rw [addVal_aeval_eq hram he hβ hP] at h
  exact h.trans (Finset.inf_le (Finset.mem_range.2 hi))

/-- The ultrametric lower bound for the valuation of a polynomial value. -/
theorem le_addVal_aeval (hram : IsRamified A B e) {β : B} (P : A[X]) {N : ℕ∞}
    (h : ∀ i, N ≤ e * addVal A (P.coeff i) + i * addVal B β) : N ≤ addVal B (aeval β P) := by
  rw [aeval_eq_sum_range]
  refine (addVal B).map_le_sum fun i _ => ?_
  rw [Algebra.smul_def, addVal_mul, hram, addVal_pow, nsmul_eq_mul]
  exact h i

omit [IsDomain A] [IsDiscreteValuationRing A] [IsDomain B] [IsDiscreteValuationRing B] in
/-- Taylor's formula with Hasse derivatives, for the value of a polynomial over `A` in `B`. -/
theorem aeval_add_eq_sum (χ : A[X]) (x δ : B) :
    aeval (x + δ) χ = ∑ j ∈ Finset.range (χ.natDegree + 1), aeval x (hasseDeriv j χ) * δ ^ j := by
  have h := taylor_eval x (χ.map (algebraMap A B)) δ
  rw [add_comm, aeval_def, ← eval_map, ← h, eval_eq_sum_range' (n := χ.natDegree + 1)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylor_coeff, hasseDeriv_map, eval_map, ← aeval_def]
  · rw [natDegree_taylor]
    exact Nat.lt_succ_of_le natDegree_map_le

/-- **The level bound.** If `β ≡ π' mod π' ^ (m + 1)` for a uniformizer `π'`, then `v_B(χ(β))` is
at least the minimum of `v_B(χ(π'))` and of
`e · v_A(C(i, j) χ_i) + (i - j) + (m + 1) j` over `1 ≤ j ≤ i`. -/
theorem le_addVal_aeval_of_close (hram : IsRamified A B e) {π' β : B} (hπ : addVal B π' = 1)
    {m : ℕ} (hβ : ((m + 1 : ℕ) : ℕ∞) ≤ addVal B (β - π')) (χ : A[X]) {N : ℕ∞}
    (h0 : N ≤ addVal B (aeval π' χ))
    (h : ∀ i j : ℕ, 1 ≤ j → j ≤ i →
      N ≤ (e : ℕ∞) * addVal A ((i.choose j : A) * χ.coeff i) + ((i - j : ℕ) : ℕ∞) +
        (((m + 1) * j : ℕ) : ℕ∞)) :
    N ≤ addVal B (aeval β χ) := by
  have hβ' : β = π' + (β - π') := by ring
  rw [hβ', aeval_add_eq_sum]
  refine (addVal B).map_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using h0
  · rw [aeval_eq_sum_range, Finset.sum_mul]
    refine (addVal B).map_le_sum fun k _ => ?_
    rw [addVal_mul, addVal_smul_pow hram hπ, addVal_pow, hasseDeriv_coeff]
    refine (h (k + j) j hj (Nat.le_add_left j k)).trans ?_
    rw [Nat.add_sub_cancel]
    gcongr
    calc (((m + 1) * j : ℕ) : ℕ∞) = (j : ℕ∞) * ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ j • addVal B (β - π') := by rw [nsmul_eq_mul]; gcongr

/-- **Coefficients of a polynomial with a nearby root.** Let `χ`, `ψ` be monic of degree `e` and
let the uniformizer `β` be a root of `ψ`. Then `e · v_A(χ_i - ψ_i) + i ≥ v_B(χ(β))` for `i < e`. -/
theorem le_coeff_sub_of_root (hram : IsRamified A B e) (he : e ≠ 0) {β : B}
    (hβ : addVal B β = 1) {χ ψ : A[X]} (hχ : χ.Monic) (hψ : ψ.Monic) (hχd : χ.natDegree = e)
    (hψd : ψ.natDegree = e) (hroot : aeval β ψ = 0) {N : ℕ∞} (hN : N ≤ addVal B (aeval β χ))
    {i : ℕ} (hi : i < e) :
    N ≤ e * addVal A (χ.coeff i - ψ.coeff i) + i := by
  have hdeg : (χ - ψ).natDegree < e := by
    by_cases h0 : χ - ψ = 0
    · rw [h0, natDegree_zero]
      exact Nat.pos_of_ne_zero he
    · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub]
      rcases hk.eq_or_lt with rfl | hk
      · rw [← hχd, hχ.coeff_natDegree, hχd, ← hψd, hψ.coeff_natDegree, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hχd ▸ hk), coeff_eq_zero_of_natDegree_lt (hψd ▸ hk),
          sub_self]
  have h := le_coeff_of_le_addVal_aeval hram he hβ hdeg (N := N)
    (by rw [map_sub, hroot, sub_zero]; exact hN) hi
  rwa [coeff_sub] at h

/-- **Roots of Eisenstein polynomials are uniformizers.** If `ψ` is monic of degree `e` over `A`
with non-unit lower coefficients and constant coefficient a uniformizer, then every root of `ψ` in
`B` is a uniformizer. -/
theorem addVal_eq_one_of_eisenstein (hram : IsRamified A B e) (he : e ≠ 0) {ψ : A[X]}
    (hψ : ψ.Monic) (hψd : ψ.natDegree = e) (h1 : ∀ i < e, 1 ≤ addVal A (ψ.coeff i))
    (h0 : addVal A (ψ.coeff 0) = 1) {β : B} (hroot : aeval β ψ = 0) : addVal B β = 1 := by
  have he' : (e : ℕ∞) ≠ 0 := by exact_mod_cast he
  have hsum : aeval β ψ = β ^ e + ∑ i ∈ Finset.range e, ψ.coeff i • β ^ i := by
    rw [aeval_eq_sum_range, hψd, Finset.sum_range_succ, ← hψd, hψ.coeff_natDegree, one_smul,
      add_comm]
  rw [hroot] at hsum
  have hpow : β ^ e = -∑ i ∈ Finset.range e, ψ.coeff i • β ^ i :=
    eq_neg_of_add_eq_zero_left hsum.symm
  have hterm : ∀ i, addVal B (ψ.coeff i • β ^ i) =
      e * addVal A (ψ.coeff i) + i * addVal B β := fun i => by
    rw [Algebra.smul_def, addVal_mul, hram, addVal_pow, nsmul_eq_mul]
  -- `β` is not a unit
  have hv1 : 1 ≤ addVal B β := by
    rw [Order.one_le_iff_ne_zero]
    intro hv0
    have h2 : (1 : ℕ∞) ≤ addVal B (β ^ e) := by
      rw [hpow, (addVal B).map_neg]
      refine (addVal B).map_le_sum fun i hi => ?_
      rw [hterm]
      calc (1 : ℕ∞) ≤ e * 1 := by rw [mul_one]; exact Order.one_le_iff_ne_zero.2 he'
        _ ≤ e * addVal A (ψ.coeff i) := by gcongr; exact h1 i (Finset.mem_range.1 hi)
        _ ≤ _ := le_self_add
    rw [addVal_pow, hv0, smul_zero] at h2
    exact absurd h2 (by norm_num)
  -- the constant term dominates the lower part
  have hL : addVal B (∑ i ∈ Finset.range e, ψ.coeff i • β ^ i) = e := by
    obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := Nat.exists_eq_succ_of_ne_zero he
    have ht0 : addVal B (ψ.coeff 0 • β ^ 0) = (n + 1 : ℕ) := by
      rw [hterm, h0]; simp
    have hrest : ((n + 1 : ℕ) : ℕ∞) + 1 ≤
        addVal B (∑ i ∈ Finset.range n, ψ.coeff (i + 1) • β ^ (i + 1)) := by
      refine (addVal B).map_le_sum fun i hi => ?_
      rw [hterm]
      have hi' : i + 1 < n + 1 := Nat.succ_lt_succ (Finset.mem_range.1 hi)
      calc ((n + 1 : ℕ) : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) * 1 + 1 * 1 := by simp
        _ ≤ ((n + 1 : ℕ) : ℕ∞) * addVal A (ψ.coeff (i + 1)) +
            ((i + 1 : ℕ) : ℕ∞) * addVal B β := by
          gcongr
          · exact h1 _ hi'
          · exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)
    rw [Finset.sum_range_succ', (addVal B).map_add_eq_of_lt_right, ht0]
    rw [ht0]
    exact lt_of_lt_of_le (ENat.lt_add_one_iff (ENat.natCast_ne_top _) |>.2 le_rfl) hrest
  have hpow' : (e : ℕ∞) * addVal B β = e := by
    rw [← nsmul_eq_mul, ← addVal_pow, hpow, (addVal B).map_neg, hL]
  have hfin : addVal B β ≠ ⊤ := fun h => by
    rw [h, ENat.mul_top he'] at hpow'
    exact ENat.natCast_ne_top _ hpow'.symm
  lift addVal B β to ℕ using hfin with v
  have : e * v = e * 1 := by rw [mul_one]; exact_mod_cast hpow'
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he) this

/-- **The different exponent.** For a uniformizer `β` and `ψ` of degree `e`,
`v_B(ψ'(β)) = min_{i < e} (e · v_A((i + 1) ψ_{i+1}) + i)`. -/
theorem addVal_aeval_derivative (hram : IsRamified A B e) (he : e ≠ 0) {β : B}
    (hβ : addVal B β = 1) {ψ : A[X]} (hψd : ψ.natDegree = e) :
    addVal B (aeval β (derivative ψ)) =
      (Finset.range e).inf fun i => (e : ℕ∞) * addVal A (ψ.coeff (i + 1) * ((i : A) + 1)) + i := by
  rw [addVal_aeval_eq hram he hβ (by rw [← hψd]; exact natDegree_derivative_lt (hψd ▸ he))]
  simp only [coeff_derivative]

end Enumeration
