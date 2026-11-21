import Enumeration.Irreducible
import Mathlib.Data.Nat.Digits.Defs

/-!
# Packed numbers implement the residue field

The checker's `packedRes p nuR` writes the element `∑ aᵢ tⁱ` of `𝔽_p[t] / (ν)` as the natural
number `∑ aᵢ Bⁱ`, with `B = packBase p f` above `2 f p ^ 2`. This file proves that it meets the
specification `ResImpl.Sound`, so that the tests which use the residue field may run on it.

A valid packed number is `Nat.ofDigits B l` for a list `l` of `f` digits below `p`. Every
operation first forms a number whose digits stay below `B`, so that no carry occurs, and then
reduces the digits modulo `p` (`packNorm`):

* `ofDigits_zipWith`: the digits of `a + c b`;
* `convL`, `ofDigits_convL`, `convL_le`: the digits of a product, and their size;
* `packReduce_ofDigits`: removing the digits of `t ^ (f + n - 1), …, t ^ f` by `t ^ f = -ν`;
* `packNorm_ofDigits`, `unpackList_ofDigits`, `packList_eq`: the passages between numbers and
  lists;
* `packedRes_sound`: the specification; `irreducible_of_irredOK_packed`: Rabin's test on packed
  numbers.
-/

namespace Enumeration

open Nat (ofDigits)

/-! ### Digits in a semiring -/

section Digits

variable {α : Type*} [CommSemiring α] (b : α)

theorem ofDigits_nil' : ofDigits b [] = 0 := rfl

theorem ofDigits_cons' (a : ℕ) (l : List ℕ) : ofDigits b (a :: l) = a + b * ofDigits b l := rfl

theorem ofDigits_replicate_zero' (k : ℕ) : ofDigits b (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, ofDigits_cons', ih, Nat.cast_zero, mul_zero, add_zero]

theorem ofDigits_append' (l m : List ℕ) :
    ofDigits b (l ++ m) = ofDigits b l + b ^ l.length * ofDigits b m := by
  induction l with
  | nil => rw [List.nil_append, ofDigits_nil', List.length_nil, pow_zero, one_mul, zero_add]
  | cons a l ih =>
    rw [List.cons_append, ofDigits_cons', ih, ofDigits_cons', List.length_cons, pow_succ']
    ring

/-- The digits of `x + c y`. -/
theorem ofDigits_zipWith (c : ℕ) : ∀ l m : List ℕ, l.length = m.length →
    ofDigits b (List.zipWith (fun x y => x + c * y) l m) = ofDigits b l + c * ofDigits b m
  | [], [], _ => by rw [List.zipWith_nil_left, ofDigits_nil', mul_zero, add_zero]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l, y :: m, h => by
    rw [List.zipWith_cons_cons, ofDigits_cons', ofDigits_zipWith c l m (by simpa using h),
      ofDigits_cons', ofDigits_cons']
    push_cast
    ring

theorem ofDigits_zipWith_nat (B c : ℕ) (l m : List ℕ) (h : l.length = m.length) :
    ofDigits B (List.zipWith (fun x y => x + c * y) l m) = ofDigits B l + c * ofDigits B m := by
  rw [ofDigits_zipWith B c l m h, Nat.cast_id]

/-- The coefficients of the product of two polynomials given by their coefficients, lowest
first. -/
def convL : List ℕ → List ℕ → List ℕ
  | [], m => List.replicate (m.length - 1) 0
  | a :: l, m =>
    List.zipWith (fun x y => x + a * y) (0 :: convL l m) (m ++ List.replicate l.length 0)

theorem length_convL : ∀ (l : List ℕ) {m : List ℕ}, 0 < m.length →
    (convL l m).length = l.length + m.length - 1
  | [], m, _ => by simp [convL]
  | a :: l, m, hm => by
    rw [convL, List.length_zipWith, List.length_cons, length_convL l hm, List.length_append,
      List.length_replicate, List.length_cons]
    omega

theorem ofDigits_convL : ∀ (l : List ℕ) {m : List ℕ}, 0 < m.length →
    ofDigits b (convL l m) = ofDigits b l * ofDigits b m
  | [], m, _ => by rw [convL, ofDigits_replicate_zero', ofDigits_nil', zero_mul]
  | a :: l, m, hm => by
    have hlen : (0 :: convL l m).length = (m ++ List.replicate l.length 0).length := by
      rw [List.length_cons, length_convL l hm, List.length_append, List.length_replicate]
      omega
    rw [convL, ofDigits_zipWith b a _ _ hlen, ofDigits_cons', ofDigits_convL l hm,
      ofDigits_append', ofDigits_replicate_zero', ofDigits_cons']
    push_cast
    ring

end Digits

/-- A property of the entries of `zipWith`. -/
theorem forall_mem_zipWith {g : ℕ → ℕ → ℕ} {P Q R : ℕ → Prop}
    (h : ∀ x y, P x → Q y → R (g x y)) : ∀ l m : List ℕ, (∀ x ∈ l, P x) → (∀ y ∈ m, Q y) →
      ∀ z ∈ List.zipWith g l m, R z
  | [], _, _, _, z, hz => by simp at hz
  | _ :: _, [], _, _, z, hz => by simp at hz
  | x :: l, y :: m, hl, hm, z, hz => by
    rw [List.zipWith_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h x y (hl x List.mem_cons_self) (hm y List.mem_cons_self)
    · exact forall_mem_zipWith h l m (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (fun y hy => hm y (List.mem_cons_of_mem _ hy)) z hz

/-- The coefficients of a product of polynomials with coefficients at most `M`. -/
theorem convL_le {M : ℕ} : ∀ l m : List ℕ, (∀ x ∈ l, x ≤ M) → (∀ y ∈ m, y ≤ M) →
    ∀ z ∈ convL l m, z ≤ l.length * (M * M)
  | [], m, _, _, z, hz => by
    rw [convL] at hz
    rw [List.eq_of_mem_replicate hz]
    exact Nat.zero_le _
  | a :: l, m, hl, hm, z, hz => by
    rw [convL] at hz
    rw [List.length_cons]
    refine forall_mem_zipWith (P := fun x => x ≤ l.length * (M * M)) (Q := fun y => y ≤ M)
      (R := fun z => z ≤ (l.length + 1) * (M * M)) (fun x y hx hy => ?_) _ _ ?_ ?_ z hz
    · calc x + a * y ≤ l.length * (M * M) + M * M :=
          Nat.add_le_add hx (Nat.mul_le_mul (hl a List.mem_cons_self) hy)
        _ = (l.length + 1) * (M * M) := by ring
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.zero_le _
      · exact convL_le l m (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hm x hx
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hm y hy
      · rw [List.eq_of_mem_replicate hy]
        exact Nat.zero_le _

/-! ### Numbers and lists -/

section Packed

variable {p B : ℕ}

theorem ofDigits_cons_mod {a : ℕ} (ha : a < B) (l : List ℕ) : ofDigits B (a :: l) % B = a := by
  rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem ofDigits_cons_div {a : ℕ} (ha : a < B) (l : List ℕ) :
    ofDigits B (a :: l) / B = ofDigits B l := by
  rw [Nat.ofDigits_cons, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha,
    zero_add]

/-- `packNorm` reduces the digits modulo `p`. -/
theorem packNorm_ofDigits : ∀ l : List ℕ, (∀ x ∈ l, x < B) →
    packNorm p B l.length (ofDigits B l) = ofDigits B (l.map (· % p))
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    rw [List.length_cons, packNorm, ofDigits_cons_mod ha, ofDigits_cons_div ha,
      packNorm_ofDigits l (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.map_cons,
      Nat.ofDigits_cons]

/-- `unpackList` returns the digits, highest first. -/
theorem unpackList_ofDigits : ∀ l acc : List ℕ, (∀ x ∈ l, x < B) →
    unpackList B l.length (ofDigits B l) acc = l.reverse ++ acc
  | [], acc, _ => rfl
  | a :: l, acc, h => by
    have ha := h a List.mem_cons_self
    rw [List.length_cons, unpackList, ofDigits_cons_mod ha, ofDigits_cons_div ha,
      unpackList_ofDigits l _ (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.reverse_cons,
      List.append_assoc, List.singleton_append]

/-- `packList` is the number with the given digits, highest first, reduced modulo `p`. -/
theorem packList_eq : ∀ (l : List ℕ) (acc : ℕ),
    packList p B l acc = ofDigits B (l.map (· % p)).reverse + B ^ l.length * acc
  | [], acc => by simp [packList]
  | a :: l, acc => by
    rw [packList, packList_eq l, List.map_cons, List.reverse_cons, Nat.ofDigits_append,
      Nat.ofDigits_singleton, List.length_reverse, List.length_map, List.length_cons, pow_succ]
    ring

/-- Reducing the digits modulo `p` does not change the value where `p = 0`. -/
theorem ofDigits_map_mod {S : Type*} [CommRing S] (hpS : (p : S) = 0) (s : S) :
    ∀ l : List ℕ, ofDigits s (l.map (· % p)) = ofDigits s l
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, ofDigits_cons', ofDigits_cons', ofDigits_map_mod hpS s l, cast_mod hpS]

/-- The value of `-ν`, with the coefficients `p - a`. -/
theorem evalR_map_sub_mod {S : Type*} [CommRing S] (hpS : (p : S) = 0) (hp : 0 < p) (s : S) :
    ∀ l : List ℕ, evalR (fun n : ℕ => (n : S)) s (l.map fun a => p - a % p) =
      -evalR (fun n : ℕ => (n : S)) s l
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, evalR_cons, evalR_cons, evalR_map_sub_mod hpS hp s l, List.length_map,
      cast_sub_mod hpS hp]
    ring

theorem ofDigits_eq_evalL {S : Type*} [CommRing S] (s : S) :
    ∀ l : List ℕ, ofDigits s l = evalL (fun n : ℕ => (n : S)) s l
  | [] => rfl
  | a :: l => by rw [ofDigits_cons', evalL_cons, ofDigits_eq_evalL s l]

/-- **The reduction modulo `ν`.** Let `N` list the `f` digits of `-ν`. A number with `f + n`
digits, small enough for `n` steps without carry, is reduced by `packReduce` to a number with
`f` digits and the same value wherever `p = 0` and `s ^ f` is the value of `N`. -/
theorem packReduce_ofDigits {f : ℕ} {N : List ℕ} (hp : 0 < p) (hNlen : N.length = f)
    (hN : ∀ y ∈ N, y < p) : ∀ (n : ℕ) (l : List ℕ), l.length = f + n →
      (∀ x ∈ l, x + n * (p * p) < B) →
      ∃ l' : List ℕ, l'.length = f ∧ (∀ x ∈ l', x < B) ∧
        packReduce p f B (ofDigits B N) n (ofDigits B l) = ofDigits B l' ∧
        ∀ (S : Type) [CommRing S] (s : S), (p : S) = 0 → s ^ f = ofDigits s N →
          ofDigits s l' = ofDigits s l
  | 0, l, hlen, hl =>
    ⟨l, by simpa using hlen, fun x hx => by simpa using hl x hx, rfl, fun _ _ _ _ _ => rfl⟩
  | n + 1, l, hlen, hl => by
    obtain ⟨l₀, c, rfl⟩ : ∃ l₀ c, l = l₀ ++ [c] := by
      rcases List.eq_nil_or_concat' l with rfl | h
      · simp at hlen
      · exact h
    have hlen₀ : l₀.length = f + n := by
      rw [List.length_append, List.length_singleton] at hlen
      omega
    have hpp : 0 < p * p := Nat.mul_pos hp hp
    have hsucc : (n + 1) * (p * p) = n * (p * p) + p * p := Nat.succ_mul _ _
    have hB1 : 1 < B := by
      have := hl c (by simp)
      omega
    have hl₀ : ∀ x ∈ l₀, x + (n + 1) * (p * p) < B := fun x hx =>
      hl x (List.mem_append_left _ hx)
    have hlt : ofDigits B l₀ < B ^ (f + n) := by
      rw [← hlen₀]
      exact Nat.ofDigits_lt_base_pow_length hB1 fun x hx => by
        have := hl₀ x hx
        omega
    have hz : ofDigits B (l₀ ++ [c]) = ofDigits B l₀ + B ^ (f + n) * c := by
      rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen₀]
    have hd : ofDigits B (l₀ ++ [c]) / B ^ (f + n) = c := by
      rw [hz, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.zero_lt_of_lt hB1)),
        Nat.div_eq_of_lt hlt, zero_add]
    -- the digits below `t ^ n`, and the `f` digits from `t ^ n` on
    obtain ⟨l₁, l₂, rfl, hlen₁, hlen₂⟩ : ∃ l₁ l₂, l₀ = l₁ ++ l₂ ∧ l₁.length = n ∧
        l₂.length = f :=
      ⟨l₀.take n, l₀.drop n, (List.take_append_drop n l₀).symm, by simp [hlen₀],
        by simp [hlen₀]⟩
    have hZlen : l₂.length = N.length := hlen₂.trans hNlen.symm
    have hstep : ofDigits B (l₁ ++ l₂ ++ [c]) - c * B ^ (f + n) +
        c % p * ofDigits B N * B ^ n =
          ofDigits B (l₁ ++ List.zipWith (fun x y => x + c % p * y) l₂ N) := by
      rw [hz, mul_comm c, Nat.add_sub_cancel, Nat.ofDigits_append, Nat.ofDigits_append, hlen₁,
        ofDigits_zipWith_nat B (c % p) l₂ N hZlen]
      ring
    obtain ⟨l', hl'len, hl'B, hnum, hsem⟩ := packReduce_ofDigits hp hNlen hN n
      (l₁ ++ List.zipWith (fun x y => x + c % p * y) l₂ N)
      (by rw [List.length_append, List.length_zipWith, hlen₁, hlen₂, hNlen]; omega)
      (by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · have := hl₀ x (List.mem_append_left _ hx)
          omega
        · refine forall_mem_zipWith (P := fun x => x + (n + 1) * (p * p) < B)
            (Q := fun y => y < p) (R := fun z => z + n * (p * p) < B) (fun x y hx hy => ?_)
            l₂ N (fun x hx => hl₀ x (List.mem_append_right _ hx)) hN x hx
          have hcy : c % p * y ≤ p * p := Nat.mul_le_mul (Nat.mod_lt c hp).le hy.le
          omega)
    refine ⟨l', hl'len, hl'B, ?_, fun S _ s hpS hsN => ?_⟩
    · simp only [packReduce]
      rw [hd, hstep, hnum]
    · rw [hsem S s hpS hsN, ofDigits_append', ofDigits_zipWith s (c % p) l₂ N hZlen,
        ofDigits_append' s (l₁ ++ l₂), ofDigits_append' s l₁ l₂, ofDigits_cons', ofDigits_nil',
        List.length_append, hlen₁, hlen₂, cast_mod hpS, ← hsN, pow_add]
      ring

end Packed

/-! ### The specification -/

/-- **Packed numbers meet the specification of the residue field.** -/
theorem packedRes_sound {p : ℕ} {nuR : List ℕ} (hp : 1 < p) (hf : 0 < nuR.length) :
    (packedRes p nuR).Sound p nuR := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  obtain ⟨f, hfdef⟩ : ∃ f, f = nuR.length := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = packBase p nuR.length := ⟨_, rfl⟩
  have hf0 : 0 < f := hfdef ▸ hf
  have hB : 2 * f * p * p < B := by
    rw [hBdef, hfdef]
    exact Nat.lt_log2_self
  have hfpp : p * p ≤ f * (p * p) := Nat.le_mul_of_pos_left _ hf0
  have hpp : p ≤ p * p := Nat.le_mul_self p
  have h2 : 2 * f * p * p = 2 * (f * (p * p)) := by ring
  have hpB : p < B := by omega
  -- the digits of `-ν`
  obtain ⟨N, hNdef⟩ : ∃ N, N = ((nuR.map fun a => p - a % p).map (· % p)).reverse := ⟨_, rfl⟩
  have hNlen : N.length = f := by simp [hNdef, hfdef]
  have hN : ∀ y ∈ N, y < p := fun y hy => by
    rw [hNdef, List.mem_reverse, List.mem_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact Nat.mod_lt _ hp0
  have hneg : packList p B (nuR.map fun a => p - a % p) 0 = ofDigits B N := by
    rw [packList_eq, mul_zero, add_zero, hNdef]
  -- the operations, unfolded
  have hops : (packedRes p nuR).ops =
      { zero := 0
        one := 1
        add := fun a b => packNorm p B f (a + b)
        sub := fun a b => packNorm p B f (a + (p - 1) * b)
        mul := fun a b => packNorm p B f (packReduce p f B (ofDigits B N) (f - 1) (a * b))
        nsmul := fun n a => packNorm p B f (n % p * a)
        isZero := fun a => a == 0 } := by
    rw [← hneg, hBdef, hfdef]
    rfl
  have hof : ∀ l, (packedRes p nuR).ofList l = ofDigits B (l.map (· % p)).reverse := fun l => by
    have : (packedRes p nuR).ofList l = packList p B l 0 := by
      rw [hBdef]
      rfl
    rw [this, packList_eq, mul_zero, add_zero]
  have hto : ∀ l : List ℕ, l.length = f → (∀ x ∈ l, x < B) →
      (packedRes p nuR).toList (ofDigits B l) = l.reverse := fun l hl hlB => by
    have : (packedRes p nuR).toList (ofDigits B l) = unpackList B l.length (ofDigits B l) [] := by
      rw [hBdef, hl, hfdef]
      rfl
    rw [this, unpackList_ofDigits l [] hlB, List.append_nil]
  -- a number with `f` digits below `B`, normalized
  have hnorm : ∀ L : List ℕ, L.length = f → (∀ x ∈ L, x < B) →
      packNorm p B f (ofDigits B L) = ofDigits B (L.map (· % p)) := fun L hL hLB => by
    rw [← hL, packNorm_ofDigits L hLB]
  have hmodlt : ∀ L : List ℕ, ∀ x ∈ L.map (· % p), x < p := fun L x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact Nat.mod_lt _ hp0
  -- the digits of `a + c b`
  have hlin : ∀ (c : ℕ) (la lb : List ℕ), c < p → la.length = f → lb.length = f →
      (∀ x ∈ la, x < p) → (∀ y ∈ lb, y < p) →
      (List.zipWith (fun x y => x + c * y) la lb).length = f ∧
        ∀ z ∈ List.zipWith (fun x y => x + c * y) la lb, z < B := by
    intro c la lb hc hla hlb hxa hxb
    refine ⟨by rw [List.length_zipWith, hla, hlb, Nat.min_self], ?_⟩
    refine forall_mem_zipWith (P := fun x => x < p) (Q := fun y => y < p) (fun x y hx hy => ?_)
      la lb hxa hxb
    have hcy : c * y ≤ p * p := Nat.mul_le_mul hc.le hy.le
    omega
  have hzeros : ∀ x ∈ List.replicate f 0, x < p := fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    exact hp0
  have honelen : (1 :: List.replicate (f - 1) 0).length = f := by
    rw [List.length_cons, List.length_replicate]
    omega
  have honelt : ∀ x ∈ 1 :: List.replicate (f - 1) 0, x < p := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hp
    · rw [List.eq_of_mem_replicate hx]
      exact hp0
  refine ⟨fun z => ∃ l : List ℕ, l.length = f ∧ (∀ x ∈ l, x < p) ∧ z = ofDigits B l,
    fun l hl => ⟨_, by simp [hl, hfdef], fun x hx => hmodlt l x (List.mem_reverse.1 hx), hof l⟩,
    ?_, ?_⟩
  · rintro x ⟨l, hl, hlp, rfl⟩
    rw [hto l hl fun x hx => (hlp x hx).trans hpB]
    exact ⟨by rw [List.length_reverse, hl, hfdef], fun a ha => hlp a (List.mem_reverse.1 ha)⟩
  · intro S _ s hpS hroot
    -- the value of a valid number
    have hι : ∀ l : List ℕ, l.length = f → (∀ x ∈ l, x < p) →
        evalR (fun n : ℕ => (n : S)) s ((packedRes p nuR).toList (ofDigits B l)) =
          ofDigits s l := fun l hl hlp => by
      rw [hto l hl fun x hx => (hlp x hx).trans hpB, evalR_reverse, ofDigits_eq_evalL]
    -- `s ^ f` is the value of the digits of `-ν`
    have hsN : s ^ f = ofDigits s N := by
      rw [ofDigits_eq_evalL, hNdef, ← evalR_reverse, List.reverse_reverse, evalR_map_mod hpS,
        evalR_map_sub_mod hpS hp0, hfdef]
      exact eq_neg_of_add_eq_zero_left hroot
    -- a normalized number: valid, with the value of its digits before the reduction
    have hres : ∀ L : List ℕ, L.length = f → (∀ x ∈ L, x < B) →
        (∃ l : List ℕ, l.length = f ∧ (∀ x ∈ l, x < p) ∧
          packNorm p B f (ofDigits B L) = ofDigits B l) ∧
        evalR (fun n : ℕ => (n : S)) s ((packedRes p nuR).toList (packNorm p B f (ofDigits B L))) =
          ofDigits s L := fun L hL hLB => by
      rw [hnorm L hL hLB]
      exact ⟨⟨_, by rw [List.length_map, hL], hmodlt L, rfl⟩, by
        rw [hι _ (by rw [List.length_map, hL]) (hmodlt L), ofDigits_map_mod hpS]⟩
    -- the product
    have hmul : ∀ la lb : List ℕ, la.length = f → lb.length = f → (∀ x ∈ la, x < p) →
        (∀ y ∈ lb, y < p) → ∃ L : List ℕ, L.length = f ∧ (∀ x ∈ L, x < B) ∧
          packReduce p f B (ofDigits B N) (f - 1) (ofDigits B la * ofDigits B lb) =
            ofDigits B L ∧ ofDigits s L = ofDigits s la * ofDigits s lb := by
      intro la lb hla hlb hxa hxb
      have hlb0 : 0 < lb.length := hlb ▸ hf0
      obtain ⟨L, hLlen, hLB, hnum, hsem⟩ := packReduce_ofDigits (B := B) hp0 hNlen hN (f - 1)
        (convL la lb) (by rw [length_convL la hlb0, hla, hlb]; omega) (fun x hx => by
          have h1 := convL_le (M := p) la lb (fun x hx => (hxa x hx).le)
            (fun y hy => (hxb y hy).le) x hx
          rw [hla] at h1
          have h3 : (f - 1) * (p * p) ≤ f * (p * p) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          omega)
      refine ⟨L, hLlen, hLB, ?_, ?_⟩
      · rw [← ofDigits_convL B la hlb0, hnum]
      · rw [hsem S s hpS hsN, ofDigits_convL s la hlb0]
    refine ⟨?_, fun l hl => ?_⟩
    · rw [hops]
      refine
        { ok_zero := ⟨List.replicate f 0, List.length_replicate, hzeros,
            Nat.ofDigits_replicate_zero.symm⟩
          ok_one := ⟨1 :: List.replicate (f - 1) 0, honelen, honelt, ?_⟩
          ok_add := ?_
          ok_sub := ?_
          ok_mul := ?_
          ok_nsmul := ?_
          map_zero := ?_
          map_one := ?_
          map_add := ?_
          map_sub := ?_
          map_mul := ?_
          map_nsmul := ?_
          eq_zero := ?_ }
      · rw [Nat.ofDigits_cons, Nat.ofDigits_replicate_zero, mul_zero, add_zero]
      · rintro a b ⟨la, hla, hxa, rfl⟩ ⟨lb, hlb, hxb, rfl⟩
        obtain ⟨hlen, hlt⟩ := hlin 1 la lb hp hla hlb hxa hxb
        have h := (hres _ hlen hlt).1
        rwa [ofDigits_zipWith_nat B 1 la lb (hla.trans hlb.symm), one_mul] at h
      · rintro a b ⟨la, hla, hxa, rfl⟩ ⟨lb, hlb, hxb, rfl⟩
        obtain ⟨hlen, hlt⟩ := hlin (p - 1) la lb (Nat.sub_lt hp0 one_pos) hla hlb hxa hxb
        have h := (hres _ hlen hlt).1
        rwa [ofDigits_zipWith_nat B (p - 1) la lb (hla.trans hlb.symm)] at h
      · rintro a b ⟨la, hla, hxa, rfl⟩ ⟨lb, hlb, hxb, rfl⟩
        obtain ⟨L, hLlen, hLB, hnum, -⟩ := hmul la lb hla hlb hxa hxb
        have h := (hres L hLlen hLB).1
        rwa [← hnum] at h
      · rintro n a ⟨la, hla, hxa, rfl⟩
        obtain ⟨hlen, hlt⟩ := hlin (n % p) (List.replicate f 0) la (Nat.mod_lt n hp0)
          List.length_replicate hla hzeros hxa
        have h := (hres _ hlen hlt).1
        rwa [ofDigits_zipWith_nat B (n % p) _ la (List.length_replicate.trans hla.symm),
          Nat.ofDigits_replicate_zero, zero_add] at h
      · have h := hι (List.replicate f 0) List.length_replicate hzeros
        rwa [Nat.ofDigits_replicate_zero, ofDigits_replicate_zero'] at h
      · have h := hι (1 :: List.replicate (f - 1) 0) honelen honelt
        rwa [Nat.ofDigits_cons, Nat.ofDigits_replicate_zero, mul_zero, add_zero, ofDigits_cons',
          ofDigits_replicate_zero', mul_zero, add_zero, Nat.cast_one] at h
      · rintro a b ⟨la, hla, hxa, rfl⟩ ⟨lb, hlb, hxb, rfl⟩
        obtain ⟨hlen, hlt⟩ := hlin 1 la lb hp hla hlb hxa hxb
        have h := (hres _ hlen hlt).2
        rw [ofDigits_zipWith_nat B 1 la lb (hla.trans hlb.symm), one_mul,
          ofDigits_zipWith s 1 la lb (hla.trans hlb.symm), Nat.cast_one, one_mul] at h
        rw [hι la hla hxa, hι lb hlb hxb]
        exact h
      · rintro a b ⟨la, hla, hxa, rfl⟩ ⟨lb, hlb, hxb, rfl⟩
        obtain ⟨hlen, hlt⟩ := hlin (p - 1) la lb (Nat.sub_lt hp0 one_pos) hla hlb hxa hxb
        have h := (hres _ hlen hlt).2
        rw [ofDigits_zipWith_nat B (p - 1) la lb (hla.trans hlb.symm),
          ofDigits_zipWith s (p - 1) la lb (hla.trans hlb.symm), Nat.cast_sub hp.le, hpS,
          Nat.cast_one] at h
        rw [hι la hla hxa, hι lb hlb hxb, h]
        ring
      · rintro a b ⟨la, hla, hxa, rfl⟩ ⟨lb, hlb, hxb, rfl⟩
        obtain ⟨L, hLlen, hLB, hnum, hsem⟩ := hmul la lb hla hlb hxa hxb
        have h := (hres L hLlen hLB).2
        rw [← hnum] at h
        rw [hι la hla hxa, hι lb hlb hxb, ← hsem]
        exact h
      · rintro n a ⟨la, hla, hxa, rfl⟩
        obtain ⟨hlen, hlt⟩ := hlin (n % p) (List.replicate f 0) la (Nat.mod_lt n hp0)
          List.length_replicate hla hzeros hxa
        have h := (hres _ hlen hlt).2
        rw [ofDigits_zipWith_nat B (n % p) _ la (List.length_replicate.trans hla.symm),
          Nat.ofDigits_replicate_zero, zero_add,
          ofDigits_zipWith s (n % p) _ la (List.length_replicate.trans hla.symm),
          ofDigits_replicate_zero', zero_add, cast_mod hpS] at h
        rw [hι la hla hxa]
        exact h
      · rintro a ⟨la, hla, hxa, rfl⟩ hz
        have h0 : ofDigits B la = 0 := by simpa using hz
        have h := hι (List.replicate f 0) List.length_replicate hzeros
        rw [Nat.ofDigits_replicate_zero, ofDigits_replicate_zero'] at h
        rw [h0]
        exact h
    · rw [hof l, hι _ (by simp [hl, hfdef]) (fun x hx => hmodlt l x (List.mem_reverse.1 hx)),
        ofDigits_eq_evalL, ← evalR_reverse, List.reverse_reverse, evalR_map_mod hpS]

/-- Rabin's test on packed numbers. -/
theorem irreducible_of_irredOK_packed {p : ℕ} [Fact p.Prime] {nuR : List ℕ}
    {invs : List (ℕ × List ℕ)} (h : irredOK (packedRes p nuR) p nuR invs = true) :
    Irreducible (nuBar p nuR) := by
  refine irreducible_of_irredOK (packedRes_sound (Fact.out : p.Prime).one_lt ?_) h
  simp only [irredOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

end Enumeration
