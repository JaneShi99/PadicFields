import Enumeration.Semantics
import Enumeration.Spec
import Enumeration.Valuation
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.GetD

/-!
# From coefficient lists to polynomials, and from `vp` to valuations

* `monicPoly R l`: the monic polynomial `X ^ n + ∑_{i < n} lᵢ Xⁱ` over a ring `R` of a list `l`
  of `n` natural numbers; its coefficients (`coeff_monicPoly`), degree, and values
  (`aeval_monicPoly`, in terms of `evalL`).
* The dictionary for a discrete valuation ring `A` in which the prime number `p` is a
  uniformizer: `le_addVal_natCast_iff` (`k ≤ v_A(n) ↔ p ^ k ∣ n`), `vp_le_addVal`,
  `addVal_eq_vp`, and `mod_eq_of_le_addVal_sub` for congruences.
-/

open Polynomial IsDiscreteValuationRing

namespace Enumeration

/-! ### Polynomials of coefficient lists -/

section Poly

variable (R : Type*) [CommRing R]

/-- `∑ lᵢ Xⁱ` for a coefficient list, lowest coefficient first. -/
noncomputable def lowPoly : List ℕ → R[X]
  | [] => 0
  | a :: l => C (a : R) + X * lowPoly l

/-- The monic polynomial `X ^ n + ∑_{i < n} lᵢ Xⁱ` of a coefficient list of length `n`. -/
noncomputable def monicPoly (l : List ℕ) : R[X] := X ^ l.length + lowPoly R l

theorem coeff_lowPoly : ∀ (l : List ℕ) (i : ℕ), (lowPoly R l).coeff i = (l.getD i 0 : ℕ)
  | [], i => by simp [lowPoly]
  | a :: l, 0 => by simp [lowPoly]
  | a :: l, i + 1 => by simp [lowPoly, coeff_lowPoly l i]

theorem degree_lowPoly_lt (l : List ℕ) : (lowPoly R l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_lowPoly, getD_of_le _ _ hm, Nat.cast_zero]

theorem monicPoly_monic (l : List ℕ) : (monicPoly R l).Monic :=
  monic_X_pow_add (degree_lowPoly_lt R l)

theorem natDegree_monicPoly [Nontrivial R] (l : List ℕ) : (monicPoly R l).natDegree = l.length := by
  rw [monicPoly, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_lowPoly_lt R l

theorem coeff_monicPoly (l : List ℕ) (i : ℕ) :
    (monicPoly R l).coeff i = ((l ++ [1]).getD i 0 : ℕ) := by
  rw [monicPoly, coeff_add, coeff_X_pow, coeff_lowPoly]
  rcases lt_trichotomy i l.length with h | h | h
  · simp only [h.ne, ↓reduceIte, zero_add]
    rw [List.getD_append _ _ _ _ h]
  · subst h
    simp only [↓reduceIte]
    rw [getD_of_le _ _ le_rfl, List.getD_append_right _ _ _ _ le_rfl]
    simp
  · simp only [h.ne', ↓reduceIte, zero_add]
    rw [getD_of_le _ _ h.le, getD_of_le _ _ (by simp; omega)]

variable {R}

theorem map_evalL {T : Type*} [CommRing T] (f : R →+* T) (s : R) :
    ∀ l : List ℕ, f (evalL s l) = evalL (f s) l
  | [] => by simp
  | a :: l => by simp [map_evalL f s l]

end Poly

section Aeval

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem aeval_lowPoly (b : B) : ∀ l : List ℕ, aeval b (lowPoly A l) = evalL b l
  | [] => by simp [lowPoly]
  | a :: l => by simp [lowPoly, aeval_lowPoly b l]

theorem aeval_monicPoly (b : B) (l : List ℕ) :
    aeval b (monicPoly A l) = b ^ l.length + evalL b l := by
  simp [monicPoly, aeval_lowPoly]

end Aeval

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

end Enumeration
