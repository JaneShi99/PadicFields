import Enumeration.Checker
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The meaning of the checker's arithmetic

The checker computes with coefficient lists modulo `M = p ^ c`. Here the lists are evaluated in
an arbitrary commutative ring `S` in which `M = 0`, at an element `s` with `χ(s) = 0`; the
operations of `Enumeration.Checker` then compute what they are meant to:

* `evalR_mulX`, `evalR_mul`: multiplication by `X` and the product modulo `χ`;
* `evalR_theta`: `θ = s + γ s ^ (m + 1)`;
* `evalIsZero_powers`: a successful `evalIsZero` means `θ ^ e + ∑ χ'_i θ ^ i = 0`;
* `child_spec`: the polynomial returned by `child` vanishes at `s + γ s ^ (m + 1)`;
* `scalePoly_root`: `scalePoly` is `δ ^ e φ(X / δ)`.

In the application `S = B / p ^ c B` for the ring of integers `B`, and `s` is the class of a
uniformizer. No injectivity is used: only the evaluation maps.
-/

namespace Enumeration

/-! ### Lengths -/

section Length

variable (M : ℕ)

theorem length_subScaled (t : ℕ) : ∀ a f : List ℕ, a.length = f.length →
    (subScaled M t a f).length = a.length
  | [], _, _ => by simp [subScaled]
  | _ :: _, [], h => by simp at h
  | a :: as, f :: fs, h => by
    simp only [subScaled, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
    exact length_subScaled t as fs h

theorem length_addScaled (t : ℕ) : ∀ a b : List ℕ, a.length = b.length →
    (addScaled M t a b).length = a.length
  | [], _, _ => by simp [addScaled]
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [addScaled, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
    exact length_addScaled t as bs h

variable {e : ℕ} {chiR : List ℕ} (hchi : chiR.length = e)

include hchi

theorem length_mulX {a : List ℕ} (ha : a.length = e) : (mulX M chiR a).length = e := by
  cases a with
  | nil => simpa [mulX] using ha
  | cons t rest =>
    have h : (rest ++ [0]).length = chiR.length := by simp [hchi, ← ha]
    rw [mulX, length_subScaled M t _ _ h, h, hchi]

theorem length_foldl_mul (b : List ℕ) (hb : b.length = e) : ∀ (a acc : List ℕ), acc.length = e →
    (a.foldl (fun acc ai => addScaled M ai (mulX M chiR acc) b) acc).length = e
  | [], _, hacc => hacc
  | ai :: as, acc, hacc => by
    refine length_foldl_mul b hb as _ ?_
    rw [length_addScaled M _ _ _ ((length_mulX M hchi hacc).trans hb.symm),
      length_mulX M hchi hacc]

theorem length_mul {a b : List ℕ} (hb : b.length = e) : (mul M chiR a b).length = e :=
  length_foldl_mul M hchi b hb a _ (by simp [hb])

theorem length_mulXPow : ∀ (n : ℕ) {a : List ℕ}, a.length = e → (mulXPow M chiR n a).length = e
  | 0, _, ha => ha
  | n + 1, _, ha => length_mulXPow n (length_mulX M hchi ha)

omit hchi in
theorem length_oneVec (he : 0 < e) : (oneVec e).length = e := by
  simp [oneVec]; omega

theorem length_theta (he : 0 < e) (m gamma : ℕ) : (theta M e chiR m gamma).length = e := by
  have h1 := length_mulX M hchi (length_oneVec he)
  have h2 := length_mulXPow M hchi (m + 1) (length_oneVec he)
  rw [theta, length_addScaled M _ _ _ (h1.trans h2.symm), h1]

omit hchi in
theorem length_scalePoly (e delta : ℕ) : ∀ (i : ℕ) (phi : List ℕ),
    (scalePoly M e delta i phi).length = phi.length
  | _, [] => rfl
  | i, _ :: as => by simp [scalePoly, length_scalePoly e delta (i + 1) as]

end Length

/-! ### Evaluation -/

variable {S : Type*} [CommRing S]

/-- The value at `s` of a coefficient list, highest coefficient first. -/
def evalR (s : S) : List ℕ → S
  | [] => 0
  | a :: l => a * s ^ l.length + evalR s l

/-- The value at `s` of a coefficient list, lowest coefficient first. -/
def evalL (s : S) : List ℕ → S
  | [] => 0
  | a :: l => a + s * evalL s l

@[simp] theorem evalR_nil (s : S) : evalR s [] = 0 := rfl
@[simp] theorem evalR_cons (s : S) (a : ℕ) (l : List ℕ) :
    evalR s (a :: l) = a * s ^ l.length + evalR s l := rfl
@[simp] theorem evalL_nil (s : S) : evalL s [] = 0 := rfl
@[simp] theorem evalL_cons (s : S) (a : ℕ) (l : List ℕ) :
    evalL s (a :: l) = a + s * evalL s l := rfl

theorem evalR_append (s : S) (l₁ l₂ : List ℕ) :
    evalR s (l₁ ++ l₂) = evalR s l₁ * s ^ l₂.length + evalR s l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, pow_add]; ring

theorem evalL_append (s : S) (l₁ l₂ : List ℕ) :
    evalL s (l₁ ++ l₂) = evalL s l₁ + s ^ l₁.length * evalL s l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ]; ring

theorem evalR_reverse (s : S) (l : List ℕ) : evalR s l.reverse = evalL s l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [evalR_append, ih]; ring

theorem evalR_replicate_zero (s : S) (n : ℕ) : evalR s (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

theorem evalR_eq_zero_of_all (s : S) : ∀ l : List ℕ, l.all (· == 0) = true → evalR s l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, evalR_eq_zero_of_all s l h.2]

theorem evalR_oneVec (s : S) (e : ℕ) : evalR s (oneVec e) = 1 := by
  simp [oneVec, evalR_append, evalR_replicate_zero]

/-! ### Reduction modulo `M` and the linear operations -/

section Mod

variable {M : ℕ} (hM : (M : S) = 0)

include hM

theorem cast_mod (x : ℕ) : ((x % M : ℕ) : S) = x := by
  conv_rhs => rw [← Nat.mod_add_div x M]
  simp [hM]

theorem cast_sub_mod (hM0 : 0 < M) (y : ℕ) : ((M - y % M : ℕ) : S) = -y := by
  rw [Nat.cast_sub (Nat.mod_lt _ hM0).le, hM, cast_mod hM, zero_sub]

theorem evalR_subScaled (hM0 : 0 < M) (s : S) (t : ℕ) : ∀ a f : List ℕ, a.length = f.length →
    evalR s (subScaled M t a f) = evalR s a - t * evalR s f
  | [], [], _ => by simp [subScaled]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, f :: fs, h => by
    have h' : as.length = fs.length := by simpa using h
    simp only [subScaled, evalR_cons, length_subScaled M t as fs h',
      evalR_subScaled hM0 s t as fs h', cast_mod hM, Nat.cast_add, cast_sub_mod hM hM0,
      Nat.cast_mul, h']
    ring

theorem evalR_addScaled (s : S) (t : ℕ) : ∀ a b : List ℕ, a.length = b.length →
    evalR s (addScaled M t a b) = evalR s a + t * evalR s b
  | [], [], _ => by simp [addScaled]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have h' : as.length = bs.length := by simpa using h
    simp only [addScaled, evalR_cons, length_addScaled M t as bs h',
      evalR_addScaled s t as bs h', cast_mod hM, Nat.cast_add, Nat.cast_mul, h']
    ring

/-! ### Multiplication modulo `χ` -/

section Ring

variable (hM0 : 0 < M) {e : ℕ} {chiR : List ℕ} (hchi : chiR.length = e) {s : S}
  (hroot : s ^ e + evalR s chiR = 0)

include hM0 hchi hroot

theorem evalR_mulX {a : List ℕ} (ha : a.length = e) :
    evalR s (mulX M chiR a) = s * evalR s a := by
  cases a with
  | nil => simp [mulX]
  | cons t rest =>
    have h : (rest ++ [0]).length = chiR.length := by simp [hchi, ← ha]
    have he : rest.length + 1 = e := by simpa using ha
    have hs : s ^ rest.length * s = -evalR s chiR := by
      rw [← pow_succ, he]; exact eq_neg_of_add_eq_zero_left hroot
    rw [mulX, evalR_subScaled hM hM0 s t _ _ h, evalR_append]
    simp only [evalR_cons, List.length_cons, List.length_nil, evalR_nil, Nat.cast_zero, zero_mul,
      add_zero, zero_add, pow_one]
    linear_combination (-(t : S)) * hs

theorem evalR_foldl_mul (b : List ℕ) (hb : b.length = e) : ∀ (a acc : List ℕ), acc.length = e →
    evalR s (a.foldl (fun acc ai => addScaled M ai (mulX M chiR acc) b) acc) =
      evalR s acc * s ^ a.length + evalR s a * evalR s b
  | [], acc, _ => by simp
  | ai :: as, acc, hacc => by
    have h1 : (mulX M chiR acc).length = b.length := (length_mulX M hchi hacc).trans hb.symm
    have h2 : (addScaled M ai (mulX M chiR acc) b).length = e := by
      rw [length_addScaled M _ _ _ h1, length_mulX M hchi hacc]
    rw [List.foldl_cons, evalR_foldl_mul b hb as _ h2, evalR_addScaled hM s _ _ _ h1,
      evalR_mulX hM hM0 hchi hroot hacc, evalR_cons, List.length_cons, pow_succ]
    ring

theorem evalR_mul {a b : List ℕ} (hb : b.length = e) :
    evalR s (mul M chiR a b) = evalR s a * evalR s b := by
  rw [mul, evalR_foldl_mul hM hM0 hchi hroot b hb a _ (by simp [hb]), evalR_replicate_zero,
    zero_mul, zero_add]

theorem evalR_mulXPow : ∀ (n : ℕ) {a : List ℕ}, a.length = e →
    evalR s (mulXPow M chiR n a) = s ^ n * evalR s a
  | 0, _, _ => by simp [mulXPow]
  | n + 1, a, ha => by
    rw [mulXPow, evalR_mulXPow n (length_mulX M hchi ha), evalR_mulX hM hM0 hchi hroot ha,
      pow_succ]
    ring

theorem evalR_theta (he : 0 < e) (m gamma : ℕ) :
    evalR s (theta M e chiR m gamma) = s + gamma * s ^ (m + 1) := by
  have h1 := length_mulX M hchi (length_oneVec he)
  have h2 := length_mulXPow M hchi (m + 1) (length_oneVec he)
  rw [theta, evalR_addScaled hM s _ _ _ (h1.trans h2.symm),
    evalR_mulX hM hM0 hchi hroot (length_oneVec he),
    evalR_mulXPow hM hM0 hchi hroot (m + 1) (length_oneVec he), evalR_oneVec]
  ring

/-- The linear combination `∑ sᵢ θ ^ i` of the powers computed by `powers`. -/
theorem evalR_linComb_powers {th : List ℕ} (hth : th.length = e) :
    ∀ (n : ℕ) (ss cur acc : List ℕ), ss.length = n + 1 → cur.length = e → acc.length = e →
      evalR s (linComb M ss (powers M chiR th n cur) acc) =
        evalR s acc + evalR s cur * evalL (evalR s th) ss
  | 0, [s₀], cur, acc, _, hcur, hacc => by
    simp only [powers, linComb, evalL_cons, evalL_nil, mul_zero, add_zero]
    rw [evalR_addScaled hM s _ _ _ (hacc.trans hcur.symm)]
    ring
  | 0, [], _, _, h, _, _ => by simp at h
  | 0, _ :: _ :: _, _, _, h, _, _ => by simp at h
  | n + 1, [], _, _, h, _, _ => by simp at h
  | n + 1, s₀ :: ss, cur, acc, hss, hcur, hacc => by
    have hss' : ss.length = n + 1 := by simpa using hss
    have h1 : (addScaled M s₀ acc cur).length = e := by
      rw [length_addScaled M _ _ _ (hacc.trans hcur.symm), hacc]
    have h2 : (mul M chiR cur th).length = e := length_mul M hchi hth
    simp only [powers, linComb, evalL_cons]
    rw [evalR_linComb_powers hth n ss _ _ hss' h2 h1,
      evalR_addScaled hM s _ _ _ (hacc.trans hcur.symm), evalR_mul hM hM0 hchi hroot hth]
    ring

/-- A successful `evalIsZero` on the powers of `θ` means that `χ'(θ) = 0`. -/
theorem evalIsZero_powers (he : 0 < e) {th chi' : List ℕ} (hth : th.length = e)
    (hchi' : chi'.length = e)
    (h : evalIsZero M chi' (powers M chiR th e (oneVec e)) = true) :
    evalR s th ^ e + evalL (evalR s th) chi' = 0 := by
  have h0 := evalR_eq_zero_of_all s _ h
  rw [evalR_linComb_powers hM hM0 hchi hroot hth e (chi' ++ [1]) (oneVec e) _ (by simp [hchi'])
    (length_oneVec he) (by simp [hchi']), evalR_replicate_zero, evalR_oneVec, evalL_append,
    hchi'] at h0
  simpa [add_comm] using h0

end Ring

/-! ### The polynomial of a child, and of `δ π` -/

/-- The polynomial returned by `child` has length `e` and vanishes at `s + γ s ^ (m + 1)`. -/
theorem child_spec (hM0 : 0 < M) {p c e : ℕ} (he : 0 < e) {chi chi' : List ℕ}
    (hlen : chi.length = e) {s : S} (hroot : s ^ e + evalL s chi = 0) {m gamma : ℕ}
    (h : child p c M e chi m gamma = some chi') :
    chi'.length = e ∧
      (s + gamma * s ^ (m + 1)) ^ e + evalL (s + gamma * s ^ (m + 1)) chi' = 0 := by
  unfold child at h
  by_cases hg : gamma = 0
  · subst hg
    obtain rfl : chi = chi' := by simpa using h
    exact ⟨hlen, by simpa using hroot⟩
  · simp only [hg, ↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hok, rfl⟩ := h
    have hchiR : chi.reverse.length = e := by simpa using hlen
    have hroot' : s ^ e + evalR s chi.reverse = 0 := by rwa [evalR_reverse]
    refine ⟨hok.1, ?_⟩
    have := evalIsZero_powers hM hM0 hchiR hroot' he (length_theta M hchiR he m gamma)
      hok.1 hok.2
    rwa [evalR_theta hM hM0 hchiR hroot' he] at this

/-- `scalePoly` multiplies the value at `δ s` by the right power of `δ`. -/
theorem evalL_scalePoly (s : S) (e delta : ℕ) : ∀ (i : ℕ) (phi : List ℕ), i + phi.length = e →
    evalL (delta * s) (scalePoly M e delta i phi) = (delta : S) ^ (e - i) * evalL s phi
  | _, [], _ => by simp [scalePoly]
  | i, a :: as, h => by
    have h' : i + 1 + as.length = e := by simp at h; omega
    have hpow : e - i = (e - (i + 1)) + 1 := by simp at h; omega
    simp only [scalePoly, evalL_cons, cast_mod hM, Nat.cast_mul, Nat.cast_pow,
      evalL_scalePoly s e delta (i + 1) as h']
    rw [hpow, pow_succ]
    ring

/-- The polynomial `δ ^ e φ(X / δ)` vanishes at `δ s` if `φ` vanishes at `s`. -/
theorem scalePoly_root {e : ℕ} {phi : List ℕ} (hlen : phi.length = e) {s : S}
    (hroot : s ^ e + evalL s phi = 0) (delta : ℕ) :
    (delta * s) ^ e + evalL (delta * s) (scalePoly M e delta 0 phi) = 0 := by
  rw [evalL_scalePoly hM s e delta 0 phi (by simpa using hlen), Nat.sub_zero, mul_pow, ← mul_add,
    hroot, mul_zero]

end Mod

end Enumeration
