import GeneralMassFormula.Transport

/-!
# Krasner's formula: the number of extensions of `ℚ_p` of a given degree

Let `K` be a nonarchimedean local field with residue field of size `q` which is unramified over
`ℚ_p` (`ℚ_p` itself, or its unramified extension `K_f` of degree `f`, with `q = p^f`), let
`n ≥ 1` and `ν = v_p(n)`. Krasner (*Nombre des extensions d'un degré donné d'un corps p-adique*,
1966; see Pauli–Roblot, Math. Comp. 70 (2001), §3 and §6) counted the totally ramified extensions
of `K` of degree `n` inside a fixed algebraic closure, discriminant by discriminant:

* **Ore's conditions.** Write `j = a n + b` with `0 ≤ b < n`. A totally ramified extension of
  degree `n` with discriminant exponent `n + j − 1` exists if and only if `a = ν` when `b = 0`,
  and `v_p(b) ≤ a < ν` when `b > 0`.
* **Krasner's count.** For such `j`, the number of these extensions is
  `n q^{ε_a}` if `b = 0`, and `n (q − 1) q^{ε_a + ⌊(b − 1) / p^{a+1}⌋}` if `b > 0`, where
  `ε_a = ∑_{k=1}^{a} n / p^k`.

Summing over `j` gives the number `totRam p q n` of totally ramified extensions of degree `n`,
with the closed form (`totRam_eq_closed`)

`totRam p q n = n (q^{ε_ν} + ∑_{a=0}^{ν−1} (p^{a+1} − 1) (q^{ε_{a+1}} − q^{ε_a}))`,

and summing over the residue degrees `f ∣ n` (an extension of `ℚ_p` of degree `n` and residue
degree `f` is a totally ramified extension of degree `n / f` of `K_f`, whose residue field has
`p^f` elements) gives the number of extensions of `ℚ_p` of degree `n` inside a fixed algebraic
closure (`count`):

`count p n = ∑_{f ∣ n} totRam p (p^f) (n / f)`.

For `p ∤ n` this is `σ(n) = ∑_{f ∣ n} f` (`count_eq_sigma_of_not_dvd`).

These are counts of *subfields of a fixed algebraic closure*: an isomorphism class of extensions
`E` of degree `n` contributes `n / w(E)` subfields (`GeneralMassFormula.ncard_isoClass_mul_w`).
No closed formula for the number of *isomorphism classes* is known in general (Hou–Keating,
J. Number Theory 104 (2004), settle the cases `p² ∤ e`); the general mass formula of this library
weights the classes by `1 / (w q^d)` for the same reason.

## Contents

* `eps`, `OreAdmissible`, `totRamDisc`, `totRam`, `count`: the formula, as computable functions
  on `ℕ` (checked by `decide` against the LMFDB counts at the end of the file).
* `oreAdmissible_iff`: Ore's conditions through `padicValNat`.
* `totRam_eq_sum_range`: `totRam` is the sum over `0 ≤ j ≤ n ν`.
* `totRam_eq`, `totRam_eq_closed`: the closed forms of `totRam`.
* `totRam_of_not_dvd`, `count_eq_sigma_of_not_dvd`: the tame case.
* `IsKrasnerCountByDisc`, `IsKrasnerCountPartition`, `IsKrasnerCount`: the **statements** that
  these numbers count the subextensions of `SeparableClosure ℚ_[p]` with the given invariants, in
  the terms of this library (`partition`, `MassFormula.d`, `Module.finrank`). They are definitions
  of propositions, **not theorems**: the proof of Krasner's formula (the measure of the Eisenstein
  polynomials of each discriminant, through Serre's argument) is not part of this library.

The absolute ramification index of the base field is `1` throughout; for a general base field
with `e_K = v_K(p)` the exponents become `∑_{k=1}^{a} n / p^{⌈k / e_K⌉} + ⌊(b − 1) / p^{⌈(a+1) /
e_K⌉}⌋`, with `e_K v_p(b) ≤ a < e_K v_p(n)` in Ore's conditions; this is not formalized here.
-/

open Finset

namespace GeneralMassFormula.Krasner

/-! ### The formula -/

/-- `eps p n a = ∑_{k=1}^{a} n / p^k` (natural-number division; exact for `a ≤ v_p(n)`): the
exponent of `q` in Krasner's formula. -/
def eps (p n a : ℕ) : ℕ := ∑ k ∈ range a, n / p ^ (k + 1)

@[simp] theorem eps_zero (p n : ℕ) : eps p n 0 = 0 := by simp [eps]

theorem eps_succ (p n a : ℕ) : eps p n (a + 1) = eps p n a + n / p ^ (a + 1) := by
  simp [eps, sum_range_succ]

/-- **Ore's conditions** on `j = a n + b`, `0 ≤ b < n` (so `a = j / n`, `b = j % n`), written
through divisibility so that they are decidable by `decide`: `a = v_p(n)` when `b = 0`, and
`v_p(b) ≤ a < v_p(n)` when `b > 0` (`oreAdmissible_iff`). These are exactly the `j` for which a
totally ramified extension of degree `n` with discriminant exponent `n + j − 1` exists. -/
def OreAdmissible (p n j : ℕ) : Prop :=
  if j % n = 0 then p ^ (j / n) ∣ n ∧ ¬ p ^ (j / n + 1) ∣ n
  else ¬ p ^ (j / n + 1) ∣ j % n ∧ p ^ (j / n + 1) ∣ n

instance (p n j : ℕ) : Decidable (OreAdmissible p n j) :=
  inferInstanceAs (Decidable (if j % n = 0 then p ^ (j / n) ∣ n ∧ ¬ p ^ (j / n + 1) ∣ n
    else ¬ p ^ (j / n + 1) ∣ j % n ∧ p ^ (j / n + 1) ∣ n))

/-- **Krasner's count by discriminant.** The number of totally ramified extensions of degree `n`
and discriminant exponent `n + j − 1`, inside a fixed algebraic closure, of a local field with
residue field of size `q` and absolute ramification index `1`: with `j = a n + b`, `0 ≤ b < n`
satisfying Ore's conditions, `n q^{ε_a}` if `b = 0` and `n (q − 1) q^{ε_a + ⌊(b−1)/p^{a+1}⌋}` if
`b > 0`; `0` if `j` is not admissible. -/
def totRamDisc (p q n j : ℕ) : ℕ :=
  if OreAdmissible p n j then
    if j % n = 0 then n * q ^ eps p n (j / n)
    else n * (q - 1) * q ^ (eps p n (j / n) + (j % n - 1) / p ^ (j / n + 1))
  else 0

/-- **Krasner's count.** The number of totally ramified extensions of degree `n`, inside a fixed
algebraic closure, of a local field with residue field of size `q` and absolute ramification
index `1`: the sum of `totRamDisc p q n j` over all `j`. Every admissible `j` satisfies
`j ≤ n v_p(n) < n²` (`totRam_eq_sum_range`), so the sum is taken over `j < n²`. -/
def totRam (p q n : ℕ) : ℕ := ∑ j ∈ range (n * n), totRamDisc p q n j

/-- **The number of extensions of `ℚ_p` of degree `n`** inside a fixed algebraic closure: the
extensions of residue degree `f ∣ n` are the totally ramified extensions of degree `n / f` of the
unramified extension of degree `f`, whose residue field has `p^f` elements. -/
def count (p n : ℕ) : ℕ := ∑ f ∈ n.divisors, totRam p (p ^ f) (n / f)

/-! ### Ore's conditions through `padicValNat` -/

section Ore

variable {p n : ℕ}

/-- Ore's conditions: for `j = a n + b`, `0 ≤ b < n`, `a = v_p(n)` if `b = 0`, and
`v_p(b) ≤ a < v_p(n)` if `b > 0`. -/
theorem oreAdmissible_iff (hp : 1 < p) (hn : n ≠ 0) (j : ℕ) :
    OreAdmissible p n j ↔
      (j % n = 0 ∧ j / n = padicValNat p n) ∨
        (j % n ≠ 0 ∧ padicValNat p (j % n) ≤ j / n ∧ j / n < padicValNat p n) := by
  unfold OreAdmissible
  split_ifs with h
  · rw [pow_dvd_iff_le_padicValNat hp.ne' hn, pow_dvd_iff_le_padicValNat hp.ne' hn]
    simp only [h, eq_self_iff_true, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    omega
  · rw [pow_dvd_iff_le_padicValNat hp.ne' h, pow_dvd_iff_le_padicValNat hp.ne' hn]
    simp only [h, ne_eq, not_false_eq_true, true_and, false_and, false_or]
    omega

/-- `v_p(n) < n`. -/
theorem padicValNat_lt (hp : 1 < p) (hn : n ≠ 0) : padicValNat p n < n :=
  (Nat.lt_pow_self hp).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd)

/-- An admissible `j` satisfies `j ≤ n v_p(n)`. -/
theorem le_of_oreAdmissible (hp : 1 < p) (hn : n ≠ 0) {j : ℕ} (hj : OreAdmissible p n j) :
    j ≤ n * padicValNat p n := by
  have hdm := Nat.div_add_mod j n
  have hlt := Nat.mod_lt j (Nat.pos_of_ne_zero hn)
  rcases (oreAdmissible_iff hp hn j).1 hj with ⟨h0, ha⟩ | ⟨-, -, ha⟩
  · rw [← ha]; omega
  · have h : n * (j / n + 1) ≤ n * padicValNat p n := Nat.mul_le_mul_left n ha
    rw [mul_add, mul_one] at h
    omega

/-- The non-admissible `j` contribute nothing. -/
theorem totRamDisc_of_not_oreAdmissible {q j : ℕ} (hj : ¬ OreAdmissible p n j) :
    totRamDisc p q n j = 0 := by
  simp [totRamDisc, hj]

/-- `n v_p(n) + 1 ≤ n²`: the summation range of `totRam` contains all admissible `j`. -/
theorem mul_padicValNat_add_one_le (hp : 1 < p) (hn : n ≠ 0) :
    n * padicValNat p n + 1 ≤ n * n := by
  have h : n * (padicValNat p n + 1) ≤ n * n := Nat.mul_le_mul_left n (padicValNat_lt hp hn)
  rw [mul_add, mul_one] at h
  have := Nat.pos_of_ne_zero hn
  omega

/-- `totRam` is the sum of `totRamDisc` over `0 ≤ j ≤ n v_p(n)`. -/
theorem totRam_eq_sum_range (hp : 1 < p) (hn : n ≠ 0) (q : ℕ) :
    totRam p q n = ∑ j ∈ range (n * padicValNat p n + 1), totRamDisc p q n j := by
  refine (sum_subset (range_subset.2 (mul_padicValNat_add_one_le hp hn)) ?_).symm
  intro j _ hj
  rw [mem_range, not_lt] at hj
  exact totRamDisc_of_not_oreAdmissible fun h => by
    have := le_of_oreAdmissible hp hn h
    omega

end Ore

/-! ### The closed form -/

section Closed

/-- Summing over `j < n m` is summing over `j = n a + b`, `a < m`, `b < n`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n m : ℕ) :
    ∑ j ∈ range (n * m), f j = ∑ a ∈ range m, ∑ b ∈ range n, f (n * a + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

/-- The block sum of Krasner's formula: for `P ≥ 1`, summing `q^{⌊(b−1)/P⌋}` over the
`b < m P` not divisible by `P` gives `(P − 1) ∑_{c < m} q^c`. -/
theorem sum_filter_not_dvd_pow_div (P q m : ℕ) (hP : 0 < P) :
    ∑ b ∈ (range (m * P)).filter (fun b => ¬ P ∣ b), q ^ ((b - 1) / P) =
      (P - 1) * ∑ c ∈ range m, q ^ c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_filter] at ih ⊢
    rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [sum_range_succ']
    simp only [add_zero, Nat.dvd_mul_left, not_true_eq_false, ↓reduceIte, Nat.add_sub_cancel]
    refine (sum_congr rfl fun r hr => ?_).trans ?_
    · rw [mem_range] at hr
      have hnd : ¬ (P' + 1) ∣ m * (P' + 1) + (r + 1) := by
        rw [Nat.dvd_add_right (Nat.dvd_mul_left _ _)]
        exact fun h => absurd (Nat.le_of_dvd (Nat.succ_pos r) h) (by omega)
      have hdiv : (m * (P' + 1) + (r + 1) - 1) / (P' + 1) = m := by
        have h1 : m * (P' + 1) + (r + 1) - 1 = (P' + 1) * m + r := by rw [mul_comm]; omega
        rw [h1, Nat.mul_add_div (Nat.succ_pos P'), Nat.div_eq_of_lt (by omega), add_zero]
      rw [if_pos hnd, hdiv]
    · rw [sum_const, card_range, smul_eq_mul]

/-- Combined with the geometric sum: `(q − 1)` times the block sum is `(P − 1)(q^m − 1)`. -/
theorem mul_sum_filter_not_dvd_pow_div (P q m : ℕ) (hP : 0 < P) (hq : 1 ≤ q) :
    (q - 1) * ∑ b ∈ (range (m * P)).filter (fun b => ¬ P ∣ b), q ^ ((b - 1) / P) =
      (P - 1) * (q ^ m - 1) := by
  rw [sum_filter_not_dvd_pow_div P q m hP, mul_left_comm, mul_comm (q - 1),
    geom_sum_mul_of_one_le hq]

variable {p n : ℕ}

/-- The value of `totRamDisc` at `j = n a + b`, `b < n`, in terms of `a` and `b`. -/
theorem totRamDisc_mul_add (hp : 1 < p) (hn : n ≠ 0) (q a b : ℕ) (hb : b < n) :
    totRamDisc p q n (n * a + b) =
      if b = 0 then (if a = padicValNat p n then n * q ^ eps p n a else 0)
      else (if a < padicValNat p n then
        (if ¬ p ^ (a + 1) ∣ b then n * (q - 1) * q ^ (eps p n a + (b - 1) / p ^ (a + 1)) else 0)
        else 0) := by
  have hdiv : (n * a + b) / n = a := by
    rw [Nat.mul_add_div (Nat.pos_of_ne_zero hn), Nat.div_eq_of_lt hb, add_zero]
  have hmod : (n * a + b) % n = b := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have key := oreAdmissible_iff hp hn (n * a + b)
  rw [hdiv, hmod] at key
  simp only [totRamDisc, hdiv, hmod]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [add_zero] at key ⊢
    simp only [eq_self_iff_true, ne_eq, not_true_eq_false, false_and, or_false, true_and] at key
    by_cases ha : a = padicValNat p n <;> simp [key, ha]
  · have hvb : padicValNat p b ≤ a ↔ ¬ p ^ (a + 1) ∣ b := by
      rw [pow_dvd_iff_le_padicValNat hp.ne' hb0]
      omega
    simp only [hb0, ne_eq, not_false_eq_true, true_and, false_and, false_or, hvb] at key
    by_cases ha : a < padicValNat p n <;> by_cases hd : p ^ (a + 1) ∣ b <;>
      simp [key, ha, hd, hb0]

/-- **Krasner's formula, summed over the discriminants** (first form):
`totRam p q n = n (q^{ε_ν} + (q − 1) ∑_{a<ν} ∑_{b<n, p^{a+1} ∤ b} q^{ε_a + ⌊(b−1)/p^{a+1}⌋})`. -/
theorem totRam_eq (hp : 1 < p) (hn : n ≠ 0) (q : ℕ) :
    totRam p q n = n * (q ^ eps p n (padicValNat p n) + (q - 1) *
      ∑ a ∈ range (padicValNat p n), ∑ b ∈ (range n).filter (fun b => ¬ p ^ (a + 1) ∣ b),
        q ^ (eps p n a + (b - 1) / p ^ (a + 1))) := by
  have hν := padicValNat_lt hp hn
  rw [totRam, sum_range_mul]
  -- the inner sum over `b`: the term `b = 0` and the terms `b > 0`
  have hinner : ∀ a ∈ range n, ∑ b ∈ range n, totRamDisc p q n (n * a + b) =
      (if a = padicValNat p n then n * q ^ eps p n a else 0) +
        (if a < padicValNat p n then n * (q - 1) *
          ∑ b ∈ (range n).filter (fun b => ¬ p ^ (a + 1) ∣ b),
            q ^ (eps p n a + (b - 1) / p ^ (a + 1)) else 0) := by
    intro a _
    rw [sum_congr rfl fun b hb => totRamDisc_mul_add hp hn q a b (mem_range.1 hb)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [sum_range_succ', if_pos rfl, add_comm]
    congr 1
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs with ha
    · rw [mul_sum, sum_filter, sum_range_succ']
      simp
    · simp
  have hfilter : (range n).filter (fun a => a < padicValNat p n) = range (padicValNat p n) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [sum_congr rfl hinner, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 hν), ← sum_filter,
    hfilter]
  simp only [mul_add, mul_sum, mul_assoc]

/-- **Krasner's formula, summed over the discriminants** (closed form):
`totRam p q n = n (q^{ε_ν} + ∑_{a<ν} (p^{a+1} − 1)(q^{ε_{a+1}} − q^{ε_a}))`. -/
theorem totRam_eq_closed (hp : 1 < p) (hn : n ≠ 0) (q : ℕ) (hq : 1 ≤ q) :
    totRam p q n = n * (q ^ eps p n (padicValNat p n) +
      ∑ a ∈ range (padicValNat p n), (p ^ (a + 1) - 1) *
        (q ^ eps p n (a + 1) - q ^ eps p n a)) := by
  rw [totRam_eq hp hn q, mul_sum]
  congr 2
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  -- `p^{a+1} ∣ n`: the inner sum has the block structure of `sum_filter_not_dvd_pow_div`
  obtain ⟨m, hm⟩ := (pow_dvd_iff_le_padicValNat hp.ne' hn).2 ha
  have hP : 0 < p ^ (a + 1) := pow_pos (by omega) _
  have hrange : range n = range (m * p ^ (a + 1)) := by rw [hm, mul_comm]
  have hdivm : n / p ^ (a + 1) = m := by rw [hm, Nat.mul_div_cancel_left m hP]
  have hsplit : ∀ b, q ^ (eps p n a + (b - 1) / p ^ (a + 1)) =
      q ^ eps p n a * q ^ ((b - 1) / p ^ (a + 1)) := fun b => pow_add _ _ _
  simp_rw [hsplit]
  rw [← mul_sum, mul_left_comm, hrange, mul_sum_filter_not_dvd_pow_div _ q m hP hq, eps_succ,
    hdivm, pow_add q (eps p n a) m, ← Nat.mul_sub_one, mul_left_comm]

/-- The tame case: for `p ∤ n`, every totally ramified extension of degree `n` has discriminant
exponent `n − 1`, and there are `n` of them. -/
theorem totRam_of_not_dvd (hp : 1 < p) (hn : n ≠ 0) (q : ℕ) (hq : 1 ≤ q) (hpn : ¬ p ∣ n) :
    totRam p q n = n := by
  rw [totRam_eq_closed hp hn q hq, padicValNat.eq_zero_of_not_dvd hpn]
  simp

end Closed

/-- **The tame case of `count`.** For `p ∤ n`, the number of extensions of `ℚ_p` of degree `n`
inside a fixed algebraic closure is `σ(n) = ∑_{f ∣ n} f`. -/
theorem count_eq_sigma_of_not_dvd {p n : ℕ} (hp : 1 < p) (hpn : ¬ p ∣ n) :
    count p n = ArithmeticFunction.sigma 1 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [count]
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors n (fun d => d), count]
  refine sum_congr rfl fun f hf => ?_
  have hfn : f ∣ n := Nat.dvd_of_mem_divisors hf
  have hf0 : 0 < f := Nat.pos_of_mem_divisors hf
  have hne : n / f ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hfn) hf0).ne'
  exact totRam_of_not_dvd hp hne (p ^ f) (Nat.one_le_pow _ _ (by omega))
    fun h => hpn (h.trans (Nat.div_dvd_of_dvd hfn))

/-! ### Numerical checks against the LMFDB

The LMFDB lists the extensions of `ℚ_p` of degree `n ≤ 15` up to isomorphism, with their
automorphism counts; the number of subfields of a fixed algebraic closure is `∑ n / |Aut|` over the
isomorphism classes. The values below were read off the LMFDB table `lf_fields` (2026-10-21):
`count p n` for several `(p, n)`, and `totRamDisc p (p^f) e j` for several `(p, e, f)` and
discriminant exponents `c = f (e − 1 + j)`. -/

example : count 2 2 = 7 := by decide
example : count 2 3 = 4 := by decide
example : count 2 4 = 107 := by decide
example : count 2 6 = 124 := by decide
example : count 2 8 = 6835 := by decide
example : count 3 2 = 3 := by decide
example : count 3 3 = 22 := by decide
example : count 3 6 = 228 := by decide
example : count 3 9 = 5323 := by decide
example : count 5 5 = 106 := by decide
example : count 7 7 = 302 := by decide

-- the quartic extensions of `ℚ_2` with `e = 4`, `f = 1`: `c = 4, 6, 8, 9, 10, 11`
example : (totRamDisc 2 2 4 1, totRamDisc 2 2 4 3, totRamDisc 2 2 4 5, totRamDisc 2 2 4 6,
    totRamDisc 2 2 4 7, totRamDisc 2 2 4 8) = (4, 8, 16, 16, 16, 32) := by decide
example : (totRamDisc 2 2 4 0, totRamDisc 2 2 4 2, totRamDisc 2 2 4 4) = (0, 0, 0) := by decide

-- the quartic extensions of `ℚ_2` with `e = 2`, `f = 2`: `c = 4, 6`
example : (totRamDisc 2 4 2 1, totRamDisc 2 4 2 2) = (6, 8) := by decide

-- the extensions of `ℚ_3` of degree `9` with `e = 3`, `f = 3`: `c = 9, 12, 15`
example : (totRamDisc 3 27 3 1, totRamDisc 3 27 3 2, totRamDisc 3 27 3 3) = (78, 78, 81) := by
  decide

/-! ### The statements

What the numbers count, in the terms of this library. These are definitions of propositions; the
library does not prove them. -/

section Statements

open ValuativeRel MassFormula Module

variable (p : ℕ) [Fact p.Prime]

/-- **Krasner's formula by discriminant** (statement). The subextensions of
`SeparableClosure ℚ_[p]` in the `(e, f)` partition with discriminant exponent `d = f (e − 1 + j)`
over `ℚ_p` (that is, discriminant exponent `e + j − 1` over the unramified subfield `K_f`) are
`totRamDisc p (p^f) e j` in number. -/
def IsKrasnerCountByDisc (e f j : ℕ) : Prop :=
  {E ∈ partition ℚ_[p] e f | d E = f * (e - 1 + j)}.ncard = totRamDisc p (p ^ f) e j

/-- **Krasner's formula for the `(e, f)` partition** (statement): the `(e, f)` partition has
`totRam p (p^f) e` members. -/
def IsKrasnerCountPartition (e f : ℕ) : Prop :=
  (partition ℚ_[p] e f).ncard = totRam p (p ^ f) e

/-- **Krasner's formula** (statement): the subextensions of `SeparableClosure ℚ_[p]` of degree `n`
are `count p n` in number. -/
def IsKrasnerCount (n : ℕ) : Prop :=
  {E : IntermediateField ℚ_[p] (SeparableClosure ℚ_[p]) | finrank ℚ_[p] E = n}.ncard = count p n

end Statements

end GeneralMassFormula.Krasner
