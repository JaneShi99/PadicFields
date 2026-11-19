import Enumeration.Model
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.ModEq

/-!
# The base `ℤ_p`: natural numbers as codes

For a discrete valuation ring `A` in which the prime number `p` is a uniformizer and whose
residue classes are represented by `0, …, p - 1`, the base `natBase p c` is a model of
`A / p ^ c`, with the cast `ℕ → A` as interpretation (`natBase_model`).

The dictionary between `vp` and the valuation: `le_addVal_natCast_iff` (`k ≤ v_A(n) ↔ p ^ k ∣ n`),
`vp_le_addVal`, `addVal_eq_vp`, and `mod_eq_of_le_addVal_sub` for congruences.
-/

open IsDiscreteValuationRing

namespace Enumeration

/-! ### Valuations of natural numbers -/

section Dict

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {p : ℕ}
  (hp : p.Prime) (hpA : Irreducible (p : A))

include hp hpA

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem dvd_of_natCast_dvd_natCast {m : ℕ} (h : (p : A) ∣ (m : A)) : p ∣ m := by
  by_contra hpm
  have hco : IsCoprime (p : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  obtain ⟨a, b, hab⟩ := hco
  have h1 : (a : A) * (p : A) + (b : A) * (m : A) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → A) hab
  have h2 : (p : A) ∣ 1 := by
    rw [← h1]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
  exact hpA.not_isUnit (isUnit_of_dvd_one h2)

omit [IsDiscreteValuationRing A] in
theorem pow_dvd_natCast_iff : ∀ k n : ℕ, (p : A) ^ k ∣ (n : A) ↔ p ^ k ∣ n
  | 0, n => by simp
  | k + 1, n => by
    constructor
    · intro h
      obtain ⟨n', rfl⟩ := dvd_of_natCast_dvd_natCast hp hpA
        ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans h)
      rw [pow_succ', Nat.cast_mul, mul_dvd_mul_iff_left hpA.ne_zero] at h
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left p ((pow_dvd_natCast_iff k n').1 h)
    · intro h
      exact_mod_cast Nat.cast_dvd_cast (α := A) h

/-- `k ≤ v_A(n)` if and only if `p ^ k ∣ n`. -/
theorem le_addVal_natCast_iff (k n : ℕ) : (k : ℕ∞) ≤ addVal A (n : A) ↔ p ^ k ∣ n := by
  rw [← pow_dvd_natCast_iff hp hpA, ← addVal_le_iff_dvd, addVal_pow, addVal_uniformizer hpA,
    nsmul_eq_mul, mul_one]

theorem vp_le_addVal (c n : ℕ) : (vp p c n : ℕ∞) ≤ addVal A (n : A) :=
  (le_addVal_natCast_iff hp hpA _ _).2 ((le_vp_iff hp.one_lt c n _ (vp_le p c n)).1 le_rfl)

/-- Below the cap, `vp` is the valuation. -/
theorem addVal_eq_vp {c n : ℕ} (h : vp p c n < c) : addVal A (n : A) = vp p c n := by
  refine le_antisymm ?_ (vp_le_addVal hp hpA c n)
  by_contra hlt
  rw [not_le] at hlt
  have h1 : ((vp p c n + 1 : ℕ) : ℕ∞) ≤ addVal A (n : A) := by
    push_cast
    exact Order.add_one_le_of_lt hlt
  rw [le_addVal_natCast_iff hp hpA, ← le_vp_iff hp.one_lt c n _ h] at h1
  omega

/-- A congruence in `A` between natural numbers is a congruence of natural numbers. -/
theorem mod_eq_of_le_addVal_sub {k a b : ℕ} (h : (k : ℕ∞) ≤ addVal A ((a : A) - (b : A))) :
    a % p ^ k = b % p ^ k := by
  wlog hab : b ≤ a generalizing a b
  · exact (this (by rwa [← (addVal A).map_neg, neg_sub]) (le_of_not_ge hab)).symm
  have h' : (k : ℕ∞) ≤ addVal A ((a - b : ℕ) : A) := by rwa [Nat.cast_sub hab]
  rw [le_addVal_natCast_iff hp hpA] at h'
  exact ((Nat.modEq_iff_dvd' hab).2 h').symm

end Dict

/-! ### The model -/

/-- A congruence modulo `p ^ N` gives equal digits below `N`. -/
theorem natDigit_eq {p a b N k : ℕ} (h : a % p ^ N = b % p ^ N) (hk : k < N) :
    a / p ^ k % p = b / p ^ k % p := by
  have key : ∀ x : ℕ, x / p ^ k % p = x % p ^ N % (p ^ k * p) / p ^ k := by
    intro x
    rw [Nat.mod_mod_of_dvd _ (by rw [← pow_succ]; exact pow_dvd_pow p hk),
      Nat.mod_mul_right_div_self]
  rw [key a, key b, h]

/-- **The base `ℤ_p`.** The natural numbers below `p ^ c` are codes of `A / p ^ c`. -/
theorem natBase_model {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {p c : ℕ} (hp : p.Prime) (hpA : Irreducible (p : A)) (hc : 0 < c)
    (hres : ∀ x : A, ∃ n < p, 1 ≤ addVal A (x - (n : A))) :
    (natBase p c).Model p c A (fun n => (n : A)) where
  prime := hp
  irreducible := hpA
  sem := by
    have hM : ((p ^ c : ℕ) : A ⧸ Ideal.span {(p : A) ^ c}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : A) ^ c})), Nat.cast_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have h := (natOps_sem hM (Nat.one_lt_pow hc.ne' hp.one_lt)).of_iff
      (ok' := fun a => (natBase p c).ok a = true) (fun a => by simp [natBase])
    simpa [natBase] using h
  map_zero := Nat.cast_zero
  map_one := Nat.cast_one
  vp_le_c := fun a => vp_le p c a
  vp_le := fun _ => vp_le_addVal hp hpA c _
  vp_eq := fun _ h => addVal_eq_vp hp hpA h
  eqMod_of_le := fun _ _ _ h => by
    simp only [natBase, beq_iff_eq]
    exact mod_eq_of_le_addVal_sub hp hpA h
  digit_eq := fun h hk => by
    simp only [natBase, beq_iff_eq] at h ⊢
    exact natDigit_eq h hk
  reps_ok := fun γ hγ => by
    simp only [natBase, List.mem_range, decide_eq_true_eq] at hγ ⊢
    exact lt_of_lt_of_le hγ (Nat.le_self_pow hc.ne' p)
  reps_cons := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    exact ⟨_, List.range_succ_eq_map⟩
  reps_unit := fun γ hγ => by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp only [natBase, List.range_succ_eq_map, List.tail_cons, List.mem_map, List.mem_range] at hγ
    obtain ⟨n, hn, rfl⟩ := hγ
    by_contra hne
    have h1 : ((1 : ℕ) : ℕ∞) ≤ addVal A ((n.succ : ℕ) : A) := by
      exact_mod_cast Order.one_le_iff_ne_zero.2 hne
    rw [le_addVal_natCast_iff hp hpA, pow_one] at h1
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) (Nat.succ_lt_succ hn) h1
  residue := fun x => by
    obtain ⟨n, hn, h⟩ := hres x
    exact ⟨n, by simp [natBase, hn], h⟩

end Enumeration
